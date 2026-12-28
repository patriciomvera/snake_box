import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d63346588b)) (.fork (leaf 0xc21642b849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x72064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc157b2f4)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1111d3)) (.fork (leaf 0xd219c31827) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdedb624c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x122894)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc758e3)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1101f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf617c2d853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc8589310)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe3dc037e)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0x1021842f821) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1662ac51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd7da8248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb8569236)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa34c62855)) (.fork (leaf 0xde19c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121812)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61bc3686b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233448851)) (.fork (leaf 0xe619c31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1df)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x87)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f23c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0xe21b42682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb255d2b8)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeb5cf252)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742d855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xca58d240)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16228448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233464851)) (.fork (leaf 0x10218428821) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x11e23445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12c828)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21642a819) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14227c4e89b)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe2dbe24e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c66851)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd5da4346)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb6565234)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xce595242)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b23542c855)) (.fork (leaf 0x10f1a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbf57723a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12d8aa)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x79072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1151d3)) (.fork (leaf 0xde1a433847) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d857) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x138840))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea5cd252)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf616c2984b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x120890)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224446889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021842c851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x10a16f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb956b236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a3144684d)) (.fork (leaf 0xf21642a849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c4f897)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12789e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1be17c2d84f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5563234)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0xba16c2681d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf5de4258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1b21e42c857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba35469855)) (.fork (leaf 0xde19c31847) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe17c2d857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb355f2bc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0xc21742d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba354668c5)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234466851)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c436869) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf617c2e85b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x10aa13) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x15629c51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x141852))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x124818)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b806)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023fc778df)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b8a6)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742a81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1111e9)) (.fork (leaf 0x1021f43d875) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xee1a433863) (leaf 0x134838))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1161a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1121ef)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12681c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x6704e)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf7de825a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21642b819) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x73066)) (.fork (leaf 0x17a2844e81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639471863)) (.fork (leaf 0xea1cc2a835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1141d3)) (.fork (leaf 0xee1bc34867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43a86d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb0d5a2b2)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d84b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213425845) (leaf 0x120810)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac578ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1021842e859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe15c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf15db256)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1b21842c855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17e2dc4f897)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb4d62234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1742d84d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xba1540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba14426845) (leaf 0x121892)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61b435863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1a233c668cb)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1121df)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf55e3258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xf21642b819) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f2fc)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235469855)) (.fork (leaf 0xee1bc33863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1131a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe05b924c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3783f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb2d5e2ba)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12a824)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0xc21742d84d) (leaf 0x130830))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c69857)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12c8a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc758723e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722d41c835)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6d66234)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12b826)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101e9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xced96242)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe7dc838e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1b235c2c857)) (.fork (leaf 0x1111a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdd5b324a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6604c)) (.fork (leaf 0x17a2744d81d) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf75e725a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xc217c2d84f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb1d5c2b6)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeadce252)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be344678cb)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021842c821) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c43786d) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb9d6c236)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c470881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1b21642a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14620c11803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee35c5b897)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a233c66891)) (.fork (leaf 0xbe15c2781f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ba1742d84d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcdd94242)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x10e1a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x19626c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11d88a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5702e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12d82a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21642b819) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c31827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2d44e895)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba24c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x20220430841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3446788f)) (.fork (leaf 0xba16c2a84d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xcbd9031e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394668c5)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234466851)) (.fork (leaf 0xd619c31823) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf45e1258)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61742d84b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4d897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2dc578a7)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20230440841)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x124898)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb7d68236)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de33c6388f)) (.fork (leaf 0xba1542681d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4e821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122814)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728e3)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1298a2)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xd219c31847) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12689c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x6a054)) (.fork (leaf 0x17a2844e88d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf85e925a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27344ef43e38c522a6431543e1937228421eec71f0e3a09021ecc1b504810f263508952878321ec12043bf936626dc50843bd8736109a1ddc7db134a24821dcc2b50a4d0ede156828286030c1c180823e8117022c2e889fe876b281438989ab13210e960f9828287472964141438987fa0fe412e438793e6021c14480ca870b22e445d8264870718644f9436b8b8e172c1b589fe81eb03cc07a825c870327e41268a4d04910dfe21a89f286fb0e9c1d2823e86f727cc21f836d80fa031a1b5c9f3087e022c063436986e20ddc12e43679cfa3a32178c2f119bd0d961788cdc86c70bc466d436185e233621aec2f119ad0aee15d8bf486a70aec5f9435185762fc21a7c2bb17dd0d0615d8bec85930b245f3433f85922f9219ec2c917c50ce61648be0866f0b245ef42cb85962f2219ac2cb178d0cce1658bc486630b2c5e1432185962f0218fc00b17710bae1758b66863b0bac5b2431b85d62d8a18ac2eb16c105be0b78b46859b0b3459b430b859a2cd2169c2d316510b0e1698b26857f2c6415f82c316150c1615f8b0685fb27c434442fb93e2177a02bc9ef00ad0be63ef8a0085ef26ac2e6872c807b27cc01e80c685eb0ebc11f42f38c8e192450840e981d227d2178ccd300023352177c9f501ca009407542ed9212242c120405193f60d14028834c85b32cfc5a0808d8b9e02344ff40a58bba02944fc42cb977a0a3c5df42c997b62f740a0c68713f2050450142c59796291c5e642c197ee05a45fc42bb97d20a7c5f542b997522e9c5be8a4116fd002e5b5800b058e0bac5d182b916ae2d9c5bb800b05d605bc5d182b9174a2e2c5c68b7d16fe2dcc5b282ed16a90ae65ca8b93169a28f45a7400b85de0bc41758b69058e2d6c16c8b4b059a2cf416582bb05820b1416482b900163a2c7448acc8017002c56d42b985722ba2164c2c915e50b161628b0085830b0458842bb85762c82165c2cb165d0bc65b58b7a85df0bac163816f171e2e445be8b7f16d62ddc5b38b5905db2d1c59f8a3516810afe15f8af5050a2bda15fc2bf15f10bae5ae829d16bd0b1e0b782d9169105be17582ed058e0b0c15f8b1b163a2c545848b0b160a2be40b78af685db0b4c59542eb859a2ce216cc2d905a60b2c59642d9859a2cea169cb2300062c92166cb31051a2cca165c2bb058e2c7a15dc2c105762c3a160c2c505822bfa162c2c9058a2bc2164c2c905963a247438aca8597002c56c42c985722b9a163c2bb05862c3215dc2c105762bf2160c2c505822bba162c2c5058e3a1c7428ac8858f002c56b42c585722b92161c2bb057e2bea15dc2c105762bb2160c2c105863a147418ac68587002c56a42c185722b8a15fc2bb15d60afc1608e811cfe2b0a160c00b15a10afe15c8ade85770aec15f8e831d022b1215fc00b15a50aee57082b993de2b72005c9eb159d00260048a8700150ade0048a8500150ad60048a8300150a8e0048a8100150a860048a7d0015001e0048a5f001500160028a21000d0a7e0028a1f000d0a760028a1d000d000e0028a1b000d00060008a1900050a3e0008a1700050a360008a1500050a160008a13000509964f889ed141909764f789eb141509064f689f1141108fe4f589ef140d08f64ed800a847727540054239938e002a111c9c5001508864c2800a843f1fd4003421d8fe6001a109c7f1000d08363f7800684171fb400342098fd6001a103c7e9000d08063e4800283c31f1c00141df8f8a000a0eec7bf0015076e34c800683b31a5c00341d78d2a001a0eac691000d07263468006838f198400141c58cbe000a0e1c65d0005070632d8002837f196400141bd8bce001a0ddc5e5000d06e62f18006836f16f400141b58b76000a0d3c5b9000506962db8002832b16d400141938b66000a0c8c5b10005063e2d68006831b16a400341878b4a001a0c2c5a1000d060e2bb8002830315d400141778ae6000a0bac571000505ce2b7800282e315ac001416f8ad2000a0b6c0070ace00120b5c0070aca00120b2c0070ac600120b0c0070ac200120afc0070abe00120abc0070aba00120aac0030ab600020a9c0030ab200020a8c0030aae00020a7c0030aaa00020a6c0030aa600020a5c0030aa200020a4c54b0011051e2a38008828b151400441438a86002209fc541001104de29e8008825b149400441258a46002208fc51f0011047628e8008823713bc004411989da002208bc4eb001104462748008821f139c00440ff88d20022078c4670011038e230800881bf117c00440dd85fa0012069c2fb0009033e17c8004818b0bd400240c385e60012060c2ef000902fe176800481730bac00240b78596000205ac2c5000102ce15d800881630adc00440af82aa0012056c151000902ae0a680048153052c00240a782920012048c147000901e60a2800480e3047c000406f81720012036c0b7000901ae05a800480d302cc002406781620012032c0af0009018e056800480c302ac002405f8152001202ec0a70009016e036800480ab01ac002405380d20012028c067000901160328004804f0184002402580ba0012011c05b000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x149a261c2530252135c26144fb806e13ea307c28d013e01ca244c28d09710fd64fc813109110a8615088c511f5002600483f48c0b0a342104429885227d2300c289074917e637d81e717522e9c322863f0ac6041c4f945e987de299c1f84543851a02741d081fb0a85179e02f806d07d917961f98a3b07d90e0e4f9861315220e0a2f1c19b148a06722efc7bd001225d447589de81770a7405d4495892a280a003c0070f810f3e1e789fe8bbb00043e645d192462802065c0cb13e5173e30889f28b970a742f445c7913227fa167c001059d0bee05182fa8b8b226c4ff45bf854223ea090c28f02410f361e689fe87a30f444ff43d387a627fa1ebc3d713fd11ae150846a87ab0f544ff45bd851a01ca063c0c713e5032606489f2819b03344f94345868a27ea2ddc28500510d0e1a189fa85ff001417f44f1892e280a24fc49f1405127624e8a0285470a8c27845b9851e1992123c24713f1092612489f8848b09144fc42bd800e0af2125c24b13f10d361a689fa86970d2c4fd4347868e27ea2dbc925140116d64938a008b6724a450045b1903627ea2d7c81f13f516b64c98a048b57265c50245a9931e28122d3c91f140116964cc8a048b47265450245a193222812073c0e713e9039607289f48b3b18bc4fa459b8c6627d22c3c62913e9129e31889f4894318ac4fa43338c5a27d218dc4a1094e283a169c33306362ec45d98ba9174e0ae42c3831b17620ae45d38ba9176618fc5ca8b9917062dac169458793e603ec5c98b9917062dac169431b8636161c2cd831b16d60b4c5c28b6d062a152416c830b0586155c1828b03144e2c122cdc31b16fe2e0c5b582d28b0f2df45c18b6b05a5161661586f918590eee1dd8a0081d703ac4fa458380aa09722bdc94f156a251a2abc557162d0c7618e8e528af30c74728431b86362e7a16cc2d9168515262a48b508aef27ec01b805b068d15d6186831112e6251a2b9c9f901420acc1214571903a27ea2b7c1fb0ad9136626c84cf141d0de66a383791a9115b614683a70a8515ae63e875d18fd15a66cb88bd1b31159e63e876318fd1596177825c818727ec1a280c3068d158e37f81ef04ca001412e456199720aac65b455f9916323463e8c7f18e22974634455d9a8e21646a4455b8e9227e21a4c34913f50dfe1a68a25069100f61bf803c8ab32574298449992e612dc4a343fb93f202841fbc51504850c7e4fc825104950ac635286ab04810aae15582b113f21eec4fa42cb82560a4c0cc42c98d721aec12042c78932280a162c2850af503be35a86af048101c603880b7047d03a64fa80e9147603ba15dc95b120613ca0b7c3fb07ee283a005c2c50ab20aec16482cd17b20b2c0058b6b02de2dcc18f82b9170d002e18f82b9058e2e2c5d0800b177515661608c02858b30546098559058a30122acc2cd17aa0cfc1a9833585823002166c3350ab20c6c5d082cd058e2e322accbb706362e745c98b95176a2ea45218ba686370b345c48b6b05a70afc5b742cd857e05bc5ba42bf863615642ad82cd05a6155c15f455b85b22d122acc54916a5155e589859f162915566628007198d154e67f80051a01154668685511a1a0c44687455193f61ff4687454f8a9e27d46e4845b1b8d153e6e388ed1b9115362a68a011c4e25a4712454d93f638942668e26863b280472784e91c990ade73682b71cdd0bae73a80091ced0b1e0b78b7905d615241638b5682df0c742a682d902dd15362a48b5485b32cfc16c89f301122d022a5ccf314060ba46784243848627e2139cc7d04e631fa2a4cb4d01462d3a2a3cba71752194c32782648a8b35046aa8d571a8e352469d8a711a61150e03f80728a8327fc1ce82d107ad14fe132829d04b914f650289a70e16265a297c85b0a5d14c64a78ab7129114be42f82648a5723f4294c95d12990836500821d041a248a293c8790b8616fa292c5eb0bda0902291c7f912b625321cbc39710b227ea290ce0b094a38320c7c6ed0392063c132451f9402249455889268a3b07c450741c98dd20724376451987320e3c12e45138f6e1a14374450d93f600dc1cc83468a1727e428a84ff0a0b27e424385018132097227fc9f9026a122217ec6e90dda05040e482fc89f707bc0cb44f7940a263c55c899685eb0eac17a424d849a27e2279c94915462542277c4e9140103061f480c107dd13b647f8901048113ae3fc843513f513a64d485051409139e4fa862d0372138631c826483eb07d40fb823e89bf185c4f944d7946e08d2262c1290396067a261c253025208da260c50704ae08ca25ec13b048512e60fb8072896f200c4028240895327fc44d8ab1113906e64fa862d037218a2251c369068d126e44b89fe89272484500448984a6092a243c2430492024423ec25504b911ce04380c688e32324466826488df127c525849888db0b7c20483ea88d3195432b8a1080f301e412e44679862311a232cc7d04b231fa231ca8d0c6503b607689f488c3227c4ff445f8322070412043e1936a0f8222cce39054638ea052cd9707fe3662051c0a3014a27d222acd6b1afd11466e982a11ba9111e4b989528873396421c443d8ea227e220bc4171cc510e620b8e60885b1f74500442991da16641f144218bd616fa20dc94d1582252a20bce5d056a397a1f1c3e313e9104e391872104810f0643e83c087eb)) (q (ReplayFast.packedGroup 6 0x1d966928d3a8ec7382c49b8e0c8ec330ac0e98c2c8ccf365c2078d98893b0bb433342c794060b1c532849c8ebf37bc700475b98561bfc616475998a6316a3aacc7d0ed631fa238cd9708e236623a9c10904b91d464b78008837711840dd849a83af280447e87db12b6075a189c319062608fa3a7c203040a08fa3a6c1f903f608fa3a5cc2b0df630b23a4cce1085a338a221cdbb088636f22d6c5a3158216b239bc7550e6d1cf639e8a02821b00cc12e408b81161734063410797522e9c083810d04b91d0e2dc82408e7b0b9423746678482199c2dc47378eb6284239acd8f1b4501d603a85bc8d87338416b8ce2809b0134361473385622522397c75904c90abe1578a0e8e570a9c4fa45af98b631c22b8c571155a16ba0ebc49303ae16ca393c59b152a0cca392c9f50c6e17542ce471993ea0ab407546f98f2a1be22b9c9f90a2a04f42b9471793ea0a9c072470f90c6218450842f98dce0fa216bc2f905ae27fa386c96b12aa2542384c9fb098e00e41a2470385d222cc1f446f98d3a1e32111c22314211bce06186a3033518d62e986370c691ac62c082c4826327e412981310d911ab635886ad04811b9e05180a10b0d1b863e787e50bb9082642288490412063a23ac90d140a11d450146df93f2091c236825304b91b5e0938139024112261d784888da71acc4b989468da327e412a8099048d084e2da821309251b3e4d385a0811b02344f946cd839e00dc2f146cb946e0f52364c9f9049628fc12644e98a0613a42d0447393e60a4c23946c585a20b3a361c02d02ba16ea360c2e5059d1afe4f9829300f6031a35ec1cb039e0e22353c197149e0662351c1cb039e0972237c46f1405122604f807b091113a62748a008d331aa42ac469785261a5609381988d2728144d288fd0b41110e22188d913fd1a46482890704811a3e482868d8fce1772345cda31b4a02946c5862b9ada35da314cded1bfd0d866f18dbf06c118966cd8dac8c4735cc6c646219ae6361a30dcd4d1ac518666908d368aab348469e45518aaa154230bcc83192d18566418c9c8c270d0463645c198ae31b22b1cc5718e50cde19b8c4685830b0461145619812308a2a9c2c1183915366048c1c8a970d743158d9c86bb0d743148d8886bb0d743128d7486bb0ce43118d6486730c2c2b08d4e86170c2c2a98d388617152c185833906ba33a22a5c54b1a450c2e2a6830b0c4232ba2a6c53f0c36326229fc45d0c32321222ec3410c2e31ba1a0c3410c2a31621a0c3370c26312219bc301068230ca180c2c1066e307a160c3210582302a014c00f001a0a140258301005101ce146807d040a01ca22cc39910ba21941c7853e88431bec0f3856286cf21f42e0828d0e2a1764210433f92fe1a2a08ac45d0229016622e8058857f0afc19f42d9857e2e6416c854d175d0c8615f832106ce2e6a18ec459063918be22c862e8aaf155c31746899c12385a343ce071c2d19f67048e148cf7381c70a46799bd237e233bcde91bed19d66db83648ce336546d4466b9b2636a2332cd951b4d198e6c98da68cc335ac6c0465f9a86356232ecd451ab1196e6a18d5a8cb335146ad465786a234b2178cca305e1195665282f08ca731ec647465198f2323a324cc7b1921191e6278c628c673144632400b801630fa1a9c00b18790cfe5cc8320857f0cfc15f8b70867f2db45c242b79cca0ada19ace651cd10b361668c26860b0b34612400b859a002c61442d3860a3032166c633066a0d4c19f82d3059a2f5a319c305182118c61828c0e856f399c15b44179cb6105a18ece4b063918be724831c8af3391c2bc462d9c8a15e222cce2308b1155e71084588a9f38742ab45499c3615221b2cdc506c90d8e6e1836288a33704228854f1b9911462288dd88c573614314cd710c4b3584311cd4b0ac334d42a9c54b1a3d0d466778350869f33b41a7433d99d60cf22a8cce70671152e1ae85510aa633942a58cf48aa7154c68145518aa23442178ccb505e10cc66598330862b32c418a4555995a0c2a1aec62106ba15546558561197515562aa8cc88c43325430dcc810c3331ac30bcc550c2b3114309cc2f0683306c19bc2c1180d0c865d682d8858315341608341066e2f3c5d5832085830b045fd454d972e0d9e5b68b8085872c1416142eb96060b0a15bc36705d60adc73942eb85d639ea1b3c3670a9a0adc738454d85d639e222cc4591c6e1534716445988b239022abc5571c6a1534715455788b238fa2a4c5491c661534714454988b238f21b2c3650a9e37421b2c4511bb90d8e1b1854f1b9d0d8e2288dda86c30d842a78dca86c311446eb435186a20d842a58cfc86c3154c68543518aa234621a7c34f06a2152c67d43518aa634221a7c5511a2d0cf619e834f0a9633e21a7c5531a0d0cf62a88d1486730ce419e854b19ed0cf62a98d048673154468942f185e20ce42b08cc286731554668433186ca0cc42b08cc086631554667431586c60c542b08cbe862b1554666430b86c20c2c2b08cbc861715546654305860a0d441698bd306790c161608bfe85b30b641a7833906622f4216cc2c117f90b0e18a854905b20c2c16183050aad12e6483866f0e2616e2251cdbd086e36ea22dc8ed08b627d20bdc17b13f605f405684a2890f121c4fc409b851a026c25c4611851a01ec0394527851a026c03944d7851a) (q (ReplayFast.packedGroup 6 0x1b5e0ac86d6870f27cc21883868d632004358437f86fe27ea3f9c85d0a32219433a477f9c16383429088588ae31fcc4ff4205840a0ebc307449791ce1dfa069c57113f502fe50180bf01a6125a2b0c6310ac1226644c89f88b631f6c4ad85b0918326ec2d148bf8e22168245ec9a5140922de3d5871b0df10d8e6d98362876b281448583b4915f166437448ab848203bc3428707113d22a647e89a50b492296342889e914721d4502489f8cde16e2358c5930d61201e2c98806913b1e2c3f3820891371bdc3774899854e0e023fec7fd140115f62be82c481db27d40758a2b01d9225e27684f28887110c33b48959a3a3492449c393072e283a446c301066e119c3b08c16911701740308232902b367c228c8151b5e1142443c8711aa12216034806f04650196032806b0465220e00f801713f20a9c24340fd803e00745d48ba7020e03f44f987df13e91f5e6f58def1c0a1a242ab84170f8a10e431687d70a9d22063d689f4872f351c1cb8d488bbb13b43ea85dc872735246a3839310ff15744fd48719a8e29c46a446258c4a0d82437c7f90f222542436c1a11452067a327c42f13fd03ee07d864f13e521ae4fa82a701d521a60b18167047d033606689f290cf03bc4a347fd8ce62574249431186221ff44fd4863819e09723dec9f918ce15ac3dccc71190d1db64f98b7f0f7100263de800888fb094c23e456798fa31fc2b3876d1421157e646855f18ce31c2430c1f30981217e28383d28d3f16ec11f457f8b2e1a7c2bf82c490b70b643aa826490b312ac50744bd93f2145425e477398fa1dcc63f48578516066a42ac9fb069229841a341ed83d207b45074853813a16f22bbc0c30aee0972428c8131be517364d285cc909b29841e945cf895a280a2d3c12b0b4d10b617485e485af0b5c21689fa8b9b27fc21f808707a502363c985cd0b9d0226044808c90931efc001825c9087000c204825c908300e40cc437f818a033c1bf483f93f2092c51c8246907b049c149822e906f07a40f6816e905b0aac3d5882d13f11ebe50082410d221eba416c0a1048520ae1e983d700fe0b4411f43d9810a0f4a0c1c18304020f62412cd311aa2354c411c55d1a3a1862410c0c700ca0322365cc2b185a079c0f7825c88af115c2a0c0a107d10e761ce82d10d961502270c63709c1207e0cc80a9033520764fa83331526129a40dc9fb05aa0d3207cc599066503de07b80f9141d1b161ce82e50d89037606e825c903300c40b381988f730ae419087b917251e7629a8692879b27fc1e68a73079d19d614f82648b1329bc1de454993fe1e742e34443888619d21b0c58908860d82161c2c30a91114622184508c630bac31845518946154219ec4a3067914fe175803b0a7e32721a7c4a3069d195e2518656860b0bac18242d385d60b4a160c03b05d60b02166c2eb05990c2e17584a300760c2a309c2eb0076184a22ec2eb007611721aec03b09460bac1ae433980760bac25183391ac5154e01d82eb0aa5205e01d82eb0a7e325a19bc2eb00760cda180c2eb00760c02190c2eb00760c8215cc2eb00760ae21a0c2eb00760d0463946478016191a319c00b0c65155e1618556863b0b0c18e462f858618ba2a7c2c30a9d19e62c486788cef162433b436388860d8a1b2c4431b720d9240ac5891bc9204e2c48de68be317c42f98240901f17c42f982ec827704ec090480d854e1802405c23f05ea0b941f448098f261fd2022c199008a067a403c5ed0d6a0b12358c5ed0d6a1ac23fdc6b709311fde2328c8a8eeb25544ac8a108ee71dd43b982648feb1ec4359878c85d30ba450140cd819a288c06547f38b8e2ab42e247f190ee21e412047ef8806031412e47ed9a8e11646a447eb85561edc124440b98fa09c463f44038806102c507403593f60ddc01a834a8fd30c24187823e8fcb281438d89bb0b511f8e38d89f88fc3273c36947df975218fc5d342bf93fe35bc05282be8fbb27e428a813d04891f5e7098dfd1c010dd670587bf1c190dce1b98375141d1f4e043808909351f460408255046d1f3e4f98039087e11ca3e6c3791a76346c69243bd88620ef23e5c4170c5a10e43e247c98a7614d427b43a3874614ec27b47c78ff225323a4c4af14051b0e4ad895086a7049c11b400b85d60d4c0058761182d002e182800a8b13377c23a8de085d72f2c0958bcc858738c44b9403b8d860b0c01d89f30b120baa361c9fb05d600fc16144a38d861d244fd44439b7a36ec22084a3088627ea220c44113e51f1673582b68097059c02547c38b0a30123d0c1670f411f060da81a50b0d1efe49b893504c9176e05185db07d91eee16f83f90bc91ee65d480fb174d1ebe3e984928f470b9c22583f28097012c3d0c02d0b7516b650289bb0b591e7e4dd851707e518ee31d863d14211e7654884608f3727d4132858f09cd08264b9859901de08223cac9f50c6e174c2ce402b805601042dd46058bae18123a8c9b90ea11e464b48a008f1725cc2cc8844893b0904077867f09390b8e17182ce88831e2c470844113f51e2e46e89fe8f0700c42dd464393ea176c1f14075812601d2320c6430c82284203ec07d0a4d1dfe4db87508e9f0c3c184874e8ee30e641a142d998fa1d9c63f42bf9aee362c6cf42b9857e0ae416c476f81061a8a3b5c10905791da618783090e9900ee175803b0585) (ReplayFast.packedGroup 6 0x1f54346422391ca088a4c1c66704ba24366cb84091b311e6e23387c305d51e563ca879a911b05843cd48439b2e3664333884308e1170e2e1860489371f6c24d484f881e097237dc20b0f89169637d86ff04c9146e3ea868e8a23146c28885a48e1327d43d8870884db31f41368c7e8b172a542cd457d8b160b242be82408ddb12dc4274185830a0634376484f8b3223a40dc889c9027166428947c590962a34427475d90ba09921abc9fb006216ec1ab83488a9702946b644a38c5a10e207ec98301f90d863ae87c485d7260c5b5888c807724345b5898310260d84251803b05d6152c6d647d78eba1f5a30dc90d0c3514fe5b589830a7d1986486866088ab243422a42c196d60b02309cb6b1306184a22ecb6b130611721aec90d13062dac409835c8aa72dac2a9481796d6260c40b433796d6260c19b430196d60c0215ccb6b0571119e4c184668683260c5b583408c8f260c323400b9306002c6278c64882f1d7420b44398eba10e24e4c90d1acd271e4c18c4c938b260c62549c3921a35a24e0c09300ee16f2223c6b312b6273c47e87f9088d26fe4fa87ad137b13842cec4630b3926be474859510891cbe3ab872e805300c401447cb80620122392c8e90f151c264fa85ef11d21c943cd433993f610d4384430b930624345b5830b0c36261419c462f8eba18bc3e549ad88ca319a3dfc929053a1efa4d4c12b0ba22af42d349a39912314c2e0499f932e24aa4cec12b0b6926663c8819a9083256c4fd879112ba21024cbc9a5010e27fa4cac66f047909a61348a0e932716644b986ec8c2b185418a499182821ba24c7ca05134e22fa4c4ca690685261e4ad88fd1291245e2d18abf122d1f8e036805510c504be0568236824304bc09181208a1f143c28a87e31409261669888708ebb280c72a85171cad18ce4c18c4d0c65157e63b855e858f050428b82c684e3028c04b859a84c71d7413189f884db09c4136825c930731040ff8c428fef27e46348c750fed260601b837710a925fe22789f492fb14ec29a85a492f721447014971898625c24bcc61912eb185c2a84073813e0e84039497188fa0974042823687e30fc451f83f281fb2dac36580fd1119098663e826118fd25be629846518b61ee24b6ca6f084d193e1d888750c9e109a3b6cb6b13ea2e4c3ef8300849b11f4126432196d60c843b6496b98ba31c4492469b81421a6a4b4c8c31a7d259e3ff88010481259611f809f07d1258e500895b0b650c8619082b90fbe2e52464c6b90b71009e09584928047009c0118348886710ac21946758812232433a45418a2a150222bc2e70a2a115a4b0c3fd012e17a228ccd470a3235224afc315190e326a3f9cd470fe635224abc3e914e60faa1d2c287074924fe49f85a8929b0afc22847bb87121eec1f7809704b92516153894383e60a0a341c6830df61baa18ac8130629154640985508663204c198465590261952178c81305e10c2e409830a8673204c19c493f954e169249ec99d0c7524ee4ff825d07120b541ea4203897a080c4fc493989de169249bc51501320fb233ac67504b91e463c884cd13f51dbe21f89fe809301242dd43d787ae0f4c16a876e83df00cc0f7885690d727d4050886a89731a1425c486792e6219a031c3f300c60fa2499c50f0a2e16aa498c5ef0f261e32497c15502a2166447349019202227a3e2cd771b2219c4221867b0aae105c3e284390c5a153c7088e0310a20d8c6d1868b125b15a46c147599916157c2b58758925713bc4d3822e9253173c3a4825c9137164444d49278b321ec40e448659a8e21946a4492588ca321a24fc749093d21262c88865108d1bde2c886f70dd9127e2e7884884930204068409193f20a9c12480910485029e053849e924719e42a649218bb2161a46dc9ff1172236a34dc2a7048519b60a681510d3619b4342890491070254441425784ae0944507491f93f2094c09a883e92331c4c38a8240896325dc258894e922f0ec42d4464d8142113c1f442a18c9a0a82409cca9052a329a166c813059a245461042cd859a30e248acc2b185a295460b490d9abe0ec46ae49058d221d0a481c4ef134a0f4a325c6450c96099247dc1a7038e0902274c4e911f323f450045f793e60a24410436d93e60db411f45b59402174455785b48beb17d42fb824091ef07440e68a0e91eb097423e808511e70194442888b017523c64a88aa1128d0bbe4fa844f05dd23be6028561186a30dc3b08c170a9917162e28571086f10dc4fd48ed8252079c0cf48e781de1ba2471c7ad0bde1672470c9cf05921eb42f7878c91bf367c6d085691b0618821e4c97307912376043822e91b71f642a4457f896e15fa219c433141d17763f885dc91ab27cc2e4863709bd190e4fa88e90c85234e11a8a37046d233e4ff83d5146e0f5a399c9a51195194e4ae87328c93194c3248c7d18fe31d46348a5d18cd08f650089a70925088e11e8222919728142d08aa90b4919e65c98b6b057119de4ff816f141e141c1e8456593ea0bd422780c10ac90d961b28678867b0d9433b4315862a0cf2182c3051871204e1668c3a8cf3204c33c4351902637d21a7c34f09460d4469748c5869e34aa461c34f1a5122ae27688aa8bbb054c2ee48098bde2022004c9710011173627785cc8f3b14ec3ce485988960c0c21347038a2e1c0a347c87b0d1d)))) (q (q (ReplayFast.packedGroup 6 0x8c35b8a0302c6059c17a803102b6390c0f985151a3a324c60282d3059a18cc4e38b7d064223bc4e28c610c920bc432b86930e6623f463487f7128e15d464f8dab100620143608331123221a4461896f051a027c3078c9b0ff615bc03b8315038a35b469285451a82270c32c86611af6044402c864c822331a460b81f30a2a119464989771c3227d449787eb04a205146fe843313920d8202cc4910d35015e3c888f9129d00c60118977147614d4501848d08f6382c6fe8a011a3a324c60282d3059a271c5be832111de2714630816302ce0bd428a864d172627cc4fa87df05d631742af8c9f0662230c35b8475128e2014401815b140a36ac60b8e4308ca18cc32482f10cae27ec70c86930e6624646348c5312de170464d8617062a154469285550a8a35044e186590cc200c44e48deb0a0100c644389ea804727cc1438a3b12ee25144fa8dab192611944fd853514060f6c500873318d207cc1418149054a16641558439004600c41af835b05c500c660b8d1d16fa0c8447789c5172630143ef82eb12d6326c18a8d251a6234ec4f589c91b060b4c16689c718c231742af8c9f0662230c2a289c31afa363c34583630c66192417886571a821964330867102760bd429682991c86145470c8deb088621443eb84510a9628246cf8d8b1aee35b40188dfd0a0100c670585210efe12140b7844507e5008e4fd8977061e0d5c01885bb0692008c02b811100b213942714439940a23f434989f50b3227cc3c88951129e200c40286af11f609040ca859b0c6e18e41ba8dfd13f90f6e1438a3b12ee25144fa81f305060a942cc8dab055614d472184651406386423a847b1c1637f44fe83db08ea27ec0078011061e0d5c01885bb08ee008c51e847887b70f6c3998a0087b737f423d8e0b091e34746498c0505a60b344e38b7d064223bc4e28c61050e25145c989f313ea1f7c1758c5d0abe327c19888c303e60a0c1528c170532052428a84650c66192417886571b0631a4368896b19360c5469285451a82270c32c8661099e049c6f580450a0227242198a75073635b46bd8d8f0ce2110c33d8557082e0cd415b84390c5a153c7088e0310a20d8c6d18d9707b63662267cd1d1926301416982cd0c66271c5be832111de2714630864905e2195c1438945172627cc4fa87df05d631742af8c9f0662230c634896b19360c546928d410cb215144e186610a2a07cc24786d11bfa11ec7058283054a305c14c814908ca0bd421989c91bd614021edc3db0dbd10ce4fd8a3f1a3a27ec60284cf06b221c41ad87a305c235442198555080e27da51fcd311a7627aa51ec05900ad27f668e8c93180a0b4c16689c716fa0c8447789c518c22e4c4f989f50fbe0bac62e855f193e0cc446185991c862814319864905e2195c3c88951129e28046f58803100a1abc349873301de149448c8c69032a161c629896f106a209c2e08c9b1a62352430b83151a7e19742a88d251aaa15544e1866113f928ee4fc85350e66280251cc44b041128de3f486c0946b2df44f98c0508ce0bac3a5854685c7145409d82e294670dc440d4a31854e0a0a517c29908051cce50288fd0e650d866f58d831b1e19c42218a011aee1a2c6c583631bd60d844288e0b1c1a1d8c3eb84af145b210c40a413b824e04ea4b2c3631b3e214422887d685c70b9c17a82e312c928ae2108c2c945302641274a27862222fa512cd511391288e50289ab0e2a1682510c03910ad287e1888791117d28763f488be87170e2c12b430793f60c1c1ab4a1b9b2e36644c1840d080a07b2193c09d07d1091652b8244833b351c3f68325064e072c0ce4231846229141194a19824e27c250bc46718b92856060847c94271ec44574a0d88ce170216dc39b07120b6a505c9a3190e119c20586ca8ceb365c6cc86670ce915e62bc843892f325e430d4a09980a365c6cc8667121a233436589df0c2e154430c87f30c3527ae60289eb1aa119d64668674940f0e6c21349eb9a8e3524412838f10ba27a44f549fd992636ac70c853b0f3a140448c89c918a620942e08974822f35444e48d76821f043c08b819e8937269424d49638fb6258a4fbc6cb13d727ac2a843a3850607fc1d149f1850e056c43649ef8996283a4f6c12906d127ae4ef861693d330ac61686cb053a16924d1cc5d18ce1ef463889a28a03360c6be862e85b70fcc1f782db0a01266e4d2899a93cf326c18a49e580ee16f206ec3f300c603724f1c09f0c1e030403b825c93c327ec01b83770691277e5be89f313ea2e4c3ef86128c5f363c338868b08860d8c1a6c67b10a2380c708854f0c5d0b861a689fa859f0b84167434d869a28a41a549dd813a03924edc91108c1248670587bf1c1920b615587ab105a27e452b80a10489237e10f84608a9735e46c588df0a96367a148c29103350b162fa82410b2a0b123a9c1030ea500be01785ba8ddb27d4376859911d224824ecc6190c3522fe4fd84350689227650289ab117d098e63e826318fd12864fa8599153223a425085eb113912862ea84a08c0b0f74302435d80760d746c185690c4904c6098850493af1a6c4fc479b8e3a16e634285b88aff052c2bf4513982e1e6a104c45b13ea03bc2cc87b70852144c2e984b70411275617789d38182121a4e8c1e10f15273635786851201272e22d844f0f291e6e2a9879a8d1b) (ReplayFast.packedGroup 6 0x28942aa84990e0e0f6c19a40598aea253c6d589f900b212646b683db12fe1e1a30bc87910ee03bc29d857a896337ac5008023140a21d46c18dab10ee0ec443c8ab91c86324c4bb89f9135227ec68e85390a7603bc47e80770a6221c42ba89331bfa1b044e18d1d192627ec2ba84b10a62360c6d58977089e1e1c6b6805914ca185c193823f051e12624e1c9f514721edc3c38d6d0cda016660282d3182e30845be83210a9a252c4fc8c67059a318463a875905c6230c0058649082e386469884991a7e1c1c1ed85b90cb2016419a891308aa279c69386190aaa38342a286390c5d26a65008023140a21dc43c84bb01de23f44ad853b0a61250e4a1823e8fcf1f9c392405998a6319c4fc894b0b5e01624b6c2f510a5008e01185351409203e35989cf0fc21e4c40788f8804727e4011896d1376280447e897c85b327ec63389f91a7628941c782d90fd925be4a8841b0d6a0bb24b6c9a51401008e25d802291ff113c4b642ff85be0bfa19ac9f5172a03f215bc335056d07b620481ec8f7b0a944434743918a34fa234c6ad0e8503f663389f918a6305c6028b7d064215344f980fc82032ea42348ba681fb03f42e08100867327ec18683388b1b028422789d2871f34744fd8a250c72351c6a4838f0c3116063de89e6830b27d40c2858c811b27cc46b8581011904064ba82d9081625bc5d48ba70a8e0404002826c8d1b23fc346483b8572153221ccd5512c9016621c8a0b190e119c00280588cdb200c25b883b0cd9268e01c8435018d205e28180870465190e4ba85548c530a6418f45798e0a24c2202ca250c72219430c877312e90c764fa85990f6e190a0f6c40f080a07b2161cdf11c02384c2a7831d066a0adc2bc82c31c1e37ac314462f92d618ba3ebcc5318b6158c21c46899b22368a30dcc2b03d630b2280cc5308ba25d44d6881689db01dc280880509d90e466f5863912d6363c6d1836310a2380c3eb868908a2155c6cf83351b160adc6bc84a30c36153c6a488651c220e64490438b84ae0e441c54095803e025424340df93f610ac21380df05c10d564fd830306aa260620e82e084d331f463f827304d125be6028975102e1d54492ca2b185519b634288e6893f382c24f8e0c8b4b30ac2d28c2c8afb35dc492414b8be6052c2be43d793fe10fc1eb460582a6052c30245dd829e05542ee465582aa1c74336434f8caa0d3a178c2f1069d195e32a8656882f0bc432b4335882e0cd2330c9c30cc125ae4e18d7c92cb270c6bd4305860a271a166c2cd138d0cc66508330929730dc4e245178a2e280a361c6c313e5069e0d389f4893b246424e449b893627fa4a1c9dd13e921ce3fc8a268d1b21cc346457f829a15fa497c98113f5245e48b8a0491c7238c4fa439d873a27fa383c7071399152e4d48a008543234415044b18f2212c209bc13713450afe2a582be91f725ac4d14181830223ea30bc167060d00a60b380288aa3185c2a846338592259c4a5452780f6149a083cba9174e18cc08347cb861e1f2a04dc07f013524a60ac86968ee300dc3b8408f811e279240bc8170aa124966d18d8b12c91f2e0ae87ca91f31eac382878c8a7f321c30a4137826e25aa1c5c38b08f90c5629f8314811b02344f948ef9402256c3ed8492910f0a1c4a1487193f615d402b813a8b1717542e544e193ea13842c584e690c7119c2b146178c26119430b484f921e276a413c27b04fe090a412c8ef138918e66a989c8826f18e4643411f826e047c507446d88da213a3c3c39b0ebb10bc21346fb896e219a26ccc2b185a1b2c0f58401080e136236fc7e90f05179616f85e48d87138429284de8413175c10446bf91fa0eea1edc7b707b51a6e4fa87b7085116362c6859a8cf32ea40808ba68ce323f436141ed83da0972326c53b0a6a16844d58a048c7315ac634449189221542319c0050c9518b60d0812b0925183e5be89f3180a27d45c987df05d516ee22784268b0f24944fc4501929e287c03b4291839a0a42267c3511c050e3e42e838f0aa227a4248ca0d0c2d03f65be8c05146a119c00280fc891f1d2c3f644799a8e3524432875c88ef27244388824857b34ec51240238a76280401182bd12ee23f436187f888c70a9c1d242bd8a6a2812133c267057910e64d18465190d10ce4e7897711fa1b0c3fc43db8d0a24ba193c44f064d0d866cb8d99080a1034507421d843a1bea025c31900950d7e3dd8d6c86b724241ee85c305d90d6617680ef0af5071e4fd89f3007210d40e3813a85c7327c19840238a7628041718535004625dc349878700ed0d5e70589291c190b8e50080230a6a281434987230e4212da0e3c6bf0fd1069e3ca84e108c504ee4fd8039117d008e4fd8977004600e409d8a27034e1adc03b8a00834f14d409d89fb004600e434b8a010e6627e42448a1c8293016c431413b80460a1c6498d1d1406301416982cd138e18cc4bb8e190f22280429a8a051c861a4c399805711fa07fc4fc8c690d6e071c4a88465101a12dc18884eb0ca227d433c8a23034e06546d582e105e223bc629828306b2195c4e28c5f055634c43fb896f193e326c2cc8331062a161c4618d2508b6209c69f85451a760ef46a48659138635b46a884551af627246fe8360822330d44e2407792962af44a340598eb6216a018c4ed01de253a011ca0112ee27ec51d8535140a)) (q (ReplayFast.packedGroup 6 0x21dc43c82c9139e2ae438d893309a214b429989cf140214e447e86990e3621e443b82c90a621e444ad89fb0906073c0e881cb090a21d455c89330f5a0ec401e84450856037421382df05ca0c3c351840307de024c02f806100ba08fc066857904ea09fc0938236807b273c500853911fa1a6438d887910ee0b24298879109060744242831b069a23dc3518403056a04740928a0111fa273c43b8879059214e429887ad04ea09fc11a8275140223f438d87c910f2273c43b82c90a721a64298879112b627ec241895912aa21d455c89330f5a0ec40c4854b05ae1f6401e89b9053a1eb4164871b029a05dc132858f05e6037c2f789cb04e20fba01ec7f1096e0b142fa85930f1a134c138805d0bfe00f2269c5e9083a108c1a24235846a21042bc89f289a313444e7871b11fa14e443b8879059214c434c87910906273c29c88fd10ea0ec438d887710f20b24298895912aa12143d681d10f9209d4299852d136a26e424684030c7623842f7878f07c212ec47285e9089e0ccc2cc44d189e20b7c29886990f221a8c24144bb8bde18ec3d682710146025c5468440894b112c1738062891b27cc4ad884113f6062421a88208917258c50044858a621a643c881cd090709d40cf812b0b72126223dc9f313f600e441086f281cf27d404b85e900da039a1a0c4030bd10c5606e846e826f0c843188c21022231741a081370629119e172854088bb25744a4444193ea18ec471443b839e00cc316442d889a111447b43c38876110203fc07f0b790ece1d983c3085a0fbc22d8844886714b42998a0e862b0c843188c210222153423387d718a6117418a89ad0c29102e50289a508150fde4fc813d07ed106e3d886f888171a442d04399882616821c8c9f30526268a1b7c4550cc50b7616e837106dd0abe14d82ae838f11f40e3825c85670acc4fc4373940a1c6c460435f9402257447e849286ab0414085825c869b12ac2528a0e867304ac35f426f9152281212dc25b06e5011e12e8369008e0dba135c26f04d609720e3c08111e506fe62d81b78f72279a0d9c561022216120d6c537139e2812089c1bf0fe1037e4fd89f3038e00e4494402393f2008c4bb80df022606dc29a8a05139e0ce41008879035a27ec38d8a01096e23f40d985b9025627c219cca0510f2080416443079a62197c32d8d471a92219469f885d1186216c167cc8706610b1e18882b906422e4c5be844f09d6109a0d6ca0512ee0b1c1648ab5035a253a163c4d5140509a651b823e836f14d44bb80df140a273c25d811310f221dc16480771401044e29a8112835b273c484890b0c6505de34086691209045643c88e0811b27cc2f9808c819300e421a80c8822725dc06f8a05139e27e43998a0081bf14d40118a0309aa045450282cf1c86281414380231406135470c84dd1a62136c268811502b6324c3b08c6713f2301416982cd001636ac29d852d00ae280426286cd028a23f44d2873300ee34740bb83b110ea21dc188880516fa360c06f83dd0642260c13489331bfa15843288111082e318463a875905c6230c69f8659022627e45028a010e6621dc1ee81b68227314c62d8c71190e279c69281130a8a25d433085c1035a0b1c30742cf93f61fe420d895b14010b1e227835e83d7355433041158a6a281408a887710f203ba0d6cdeb0cc6110c5008d250a8a34ec1aa8965144a363c6a38d4910ca368c1cc836312420d32089cdab1bd6360c68e8d250a8a198433184431a76280430c81130722382c1ab84850906018c211898082ef0a1c0ad8a21027606b43b48282828b1fe433841218f22124a089cd270a8a34ec33081130c5d04564fc8a010a761cca07dc5010c2603ea089ca25104618e2087c55d1a3903ee2b5897481d322440134023940614d401140598eaa102c492402393f201644bb8023140a21e443b86ad067203a42698303139e015c1408433060e278407d84d313f21c6c3d589cf10f221dc3568977021e11d44a3866c821f134c13f8281139e299443c88770d5a0ec44bb82cf140221d42258877076221e455c88fd00ee24cc3e48327047e0a3c09087f101ba05dc16388e681f727d426c40e98672008c502805913f2051443c88770d5a21d438d83b10f5625dc25d828104f609d429d805709b227d42be844f08ea1234245847b0aea1264438806301be1a1446488e70de204ac2cf810f09f621b407484e303d6108407d84e5022a044a2bec44f0d5a25dc02b871b0afa23f4500457d8d5a1eac2ba84990d820a3c34288c911ce04ac2cf88191285136643c88770d5a0f6c24c88fd140110ce02c84d30866280223dc97708ea29fc3e38ab50fc10ce64fd8a0500b2111c50041b790f21fc434888a480b314d40118059036e27e450288770e3a26344c584bb01de126202cc53500b227cc4bb8023140a21e443b847b13f60ce401c80ef0a7613b450044b1886a216223dca010046281443b88790a7214ec07787f9130d016629a805886ab37ac4b28d8f0cd6110c2be4059992625dc0118c0505a6305c6108c6713f20b340058a051c8621d443c83b110ee36ac6c18a011bd612c423a848d14fe122c23d8dfd1c32382c077861713f63474296853b10e215d45be83210a9a252c6308c750c921d6420b82e3118601641aa87a306f21e1c031865d1ada136422a846711f6279c69285450c5e) (q (ReplayFast.packedGroup 6 0x1a3231ec13305c507664ad88fd0a7614e43fc84f281ef27fc04380d101ea03dc20a885e83ab07640ea86ee894f18f447284a68d23269450040858712021412e45138a26170225ac3110f2212d4279465d932a280232cc6590cba261469f40f981f227d22a6c3210a99161e2c389e6817302e406283f28d1b308408843d98e721cec3744151829a05440aa872107b11a064d2892b13fe049c1be4461810e08cc40b8938811327fc23080df011113e628b83b109f2245a0f3c6a7032e079c4c9461385320aa450743ef98ea322a15ec95b0c2501be698855d05790186030806f07dd169e2d38a008cff24742dc467192e622ba20ec39b083919b60ab815f111919a638d85aa8cb713bc4cb83ce891728044d2848a8b6f12f4405450f8a1e24ca2d3c12b0b4e2afc2db463387360eb41d889ff140a273c39945e18d9209544fc433f867e1782309c3490f22184c4fd462f806e073c0cd40ab815602b40cf4617910627e230ac9cf1409184e4c485d48c1f273c4c345c98042007409486a313e1162e2e4858a8bff073c4f8457b8ef61df42bd45f58f222574366458f86e2163a2eac79106920d122e2c967081916fe39389f48b270b5417045298a52281216dc44b05b504fe4ff8389027d00fe01f86d50331162e31b88bb0b1505962e481648a8b0974351803310ad043614984c5021a215a0e8c1d10335101669d8a25080a3522131c2630a89163e16a834a8afb10d406843f7854a0fda2bcc53b10ee21e429c82b112ba23f429845458ad61dcc4fc800304c20972294c8fd0a5114de22787868a5f0e7c2d0440b940a21dc2054529934e0c6224bc2ed1409004e009849689eb13bc27a85aa84272804339895d042502262e385490112031a122c4410fd9090e1228242880b2894202885d1a8d149e144874d0505140650288fd0a7913ee4dd84e489e3200c34644e590ea23f44cd44e382ee097226fc15502a204ac4828a0089b717bc4bf842689b328143f8889c89a727e400f801703e6142a268c1f305121f42263c2e7049912ee2e282d7068905964ff815702ca0e1443a85c681cb167c2cc872b01c90f4615a83d0860b0c1461582cd05a630145298c2c822b1c6c08a439583ee278a134c2f504d108d61648234866f0e544fd4137866e04da24bc00d12d9125641c866c8297053c0a5441983ee10621f2c71107c9106e2f7841a819303244f9448d934627ca242c7ad0af1015e2638056863328142d58abb0b41013618c804c890707dc29341b383662092042c085027d11a600d80170d951106010801d0d95093628a83ea83eb27e40fa824c886f1a84294442b80721a5a1fcc9ff05aa0fe4467441f89de269c4cb883c883b0e241f84419813e15b21fdc57313220fea206c8fd04e10bbe4fa80a105dd102647e898e880713bc1e7438b871627fa1f4c9a112790e661cc8a0487cb273c40443d98cfe19a4234418f93ea0f8c2ea818e87af1ecc24b43d1850e24bc47a439593fe0b5440d80cf819e233a1c6c34914010e2e16883ce86ff27fc283841907b10dce40289ae86830d04502434992b600e44fd424d849a27e21a0c373157e1f92193c8fd14010c564e787f4858b021411842b583e60a1c261427192b613ca053c0a7092904de09b89e680f33684228405b80b601e2129c25304aa0e2c1c6839504b9019e0428067046107b614988dc83b710340f641d18d7a0f5a0e5c09d0b7906a650181cb039e1a8c16f831480d31c4412086910cde11a202ec06900ba0fba0bbc06d00be0fba09fc9ff109a0f42033c9ff00de2134033413398b61fdc63b875880cf01bc03383d081bf236421b40cd85ea150201eca0310ea273c38d8a0111fa2ae4499803d13ea113c29c887710f20b241d885310d32256c3c889fb019a14c44ad89fb0d32072c24c85b9025627c2066c0cd00360b7c06e84f102821264464812b035227c2066c0cd10ea27d422783b1012e17a40368718819b1b3412e403d940223f429c887710f20b244e783b10e36280c01e8141026604e406682df05ca14c434c895512b625643c889fb01be1f2413a827f027e26d44dc845b089e107421183e508f617bc31d881d0b3e1e0c4f2823e827f256c4fd87910e3621dc43c82c911fa0ec443a87c904ea14cc29689b5137204fc4ac895503a212340e684bb068104fe0cf819b025600fc4648234819b2804501803d0266273c38d88fd157224cc29c82711402280c01e8139027a05044e7871b11fa2ae4499887710f20b243d68539000a14c434c895512b625643c889fb019a116c227841d08461d4406180390f9227cc4da85ef0c761e5440e859502ee1fc2066c9fb000a1eb4500887710f20b241d888750e360fcc1f480c5019e028c21e855b027e0c4420f87e906860c9c01c803f13e60b142f780cd137d04fe4dc89b5019e10040628407081227ec38d887710f20ec455c842706fe0d241e1813f13e600fc47085ef0f1e18ec29988d509be0f8447b888f13e223942df854b03b614ba138c8fd10ee21e416489cf076221d4298869912aa256c4ac879113f609c438d887710f20b243d688fd0762116c227841d08461d443e48275136a11ec22088e10bde1e3c31d85d30bb620741f0859511a2231c2df87f102ee14ba138c06301bd08d625b82c481bf0974351803704ea066a066c14d02ed00f650088fd0a72) (ReplayFast.packedGroup 6 0x1f7c2a946818ec20442330c44b06061e1a32dc761141919660ad87bc8bcb1a8c2f284078d46100420388f68ca327fc4d885c68c8f16c43fb463d871224dc12e463998ce283231ac9f918d21194130cc71059d06de68e89fb087218743f68d3b088209846928a17036d0ae615c81111296245441d46318af630844a586ad180a20ea0f2c64703c909262b185b10c921354124461f8ac616c432487f704910b062bd82c08c3b355c4b246199aae25aa306cd570cc1182e6aa896a8c0f231432c4605918a35022fdc8c30cb117564618d408663322419845c39912279a182c30518bd17061828c6080170c1400542cd859a317a2d8c2cd18c1158e166800a85d70bac2b145ad85d617022b0c2eb18b90c8619085608a8b0c8431842b985721582042c08513fd137e0ad8544822b21dc08a41d983b22812253c14d09bd0c5e25389f481ef0c5c07b438d83fa0e322d2c9f9014222622cec95b0ba900fe095803e8b13269432d4559946627ea205c1530815052e0a6814a8813102450245238b3a27d227ec93f1409126e1d78852852b21e414a40e18556028c070859a82a3241c0a844838c7e034223dc7f10c9910264e7840883cb19240f243618ff21f82193c3270026347429c87f90a7609c4500432791fa2802124c2e305e1079631e82f0835b25cc2914013864e301416982cd04920c9c60282d3059a079420b86571926004c19381e5082e06b432b401398a6317c099882505720c845ca8b7f002617bc29a8a050e360c52124c49b082e195c1b087f71926301416982cd18c2209415c8321172a2dfc1f2824886c3314c62f83ee835b324c1458281140206b43828c0505a60b3421a85350a7228144d388fd0a0216841d88361089e06cc369436197260ae44128c6109aa1d1422389730d66015c2ba89f50e7e0f9423d867083cb0c9c60282d3059a002c24181e50c92209462f82b918a62e4c2ac836102ce058c27e455985722e541908b7f0e0a06b440443278a7614d450285390d422804193855880930c3c024457b857218c22b5c9cf11fa1a6227ec489089e0bd421a87e9084d0fbe4fc8c6908ca0fba26ac9f918ce15ac1f744c18106034224dcc6913f2002c23286508907002c630864886c3324c20b81e5054e18020f2cc6713f2002c32886490ad6314c62f41e39436078c0f28360874f06cc43341ed861e07b2163c28b091907b6218830900720db204dc3a7013503d64cb841f058e08fa00ac1ed052604a412e80f5002911de30f861d1089105618887f90a6e27ea208c9ff07360fe21fdc44b0b110f3e6158c2d08d2248437f439188ee28921c6c1ff03e616b44fc40ed93ea025c0bb80ec8717289431c89850c310b1e3b7838a855b27cc03d8390852b1c7c2e142498a6a281211dc415082223da110c45b084d077604384c083b326ec1ee85a8823f1bdc54f889a81d727d422780ea81e30f3c1ea80f1023d06ce188842682f71d9c12c89f882f325dc26a807681ef0c44181827113f5036e0bd819681b312dc3f3407d8b6227ea00ac03301a1004e00985351409004e00981b3002a14e415c8b93089e0c845be860b00fa21e44ff83bd0622280447e87e080fb0ec403e82ed0fc20b1a00ac01511fa280200ac015051a06cc1908b7d0a7205e415c8b93089e14ec1de8311052a13cc21880871402256c1a489fb01a20c2418780db10d2149a00ac1b306422df43058013076214e40bc80d905722e4c227852d0a6614ec1de8311086201f4169829505da13cc0ec8001002a305c6108111185630b422081f1071a03da0ecc2ed089e14ec1de831110cd05e60d9832116fa182c009853913fe036643c8877076201f417682c70a76219a03ec807058d0056156815b0492149a009c53901b214d40ee853b002a06cc15c8b9306422df41698295076e305c61081111856004c218807d13f2021c50088fd1196267c0bc81890506036c06840138a6a14ec1908b7d05722e4c14a89ff03b2004c434894513f21ccc500407d854e01f40b3828280fb0a9c141816310d20df403e41d980f621a44a289f90e66280206cc1dd002a06cc1908b7d0c0e0ae45c982950ef61de411d85350a7628043ce88fd13fe16842188087044200b40ec80d113f603642ba87a0847727e4302823b13f61ac4176857b12e508ee29d8a010f3a23f44ff85750a6d088620f823f0d02120a0eec4fd03fe14ec00a81b306422df42fd860705722e4c16981f30e9a27e4142860505da16842d4823b0b3225cc1248c1707b6308425b824102222544616822103ba0f8450088e50dc218d42d242498f9627ec0ec8a00802b1b044fd8015049206cc1908b7d0c0e1ac41fd860503e627e21fdc53b00020d644b94015802a00440d982b917260c845be83fb0d8227ec0d9832116fa1834303849b14010fee218837d11fd092636089fb03660ae45c9832116fa18343038249089e162424d8a0084931b044fd800103660ae45c9832116fa181c12487770ef61df41fd4249800206cc15c8b9306422df4303829504921b3436089fb12b62802366ca0111fa14ec29843fb94061ac42cc897306b218144fc82a707f50ede0ad83b684931adc077894504911b060d9832116fa10d418486c103660ae42278b928d830eac21346bf91fa14c235ec73313fd092630289f881e703cc12446358f6e18d2356cc170b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cca367c32f065a18bc40f893b07fb27fc04183fd07a91a2e3a186488cfb02fc21c858108f21b3a1e6c2b10a61086e4ff808704360f3203ac74d047e0bd403a4373878222b41b9466f940a26ac258853b0d75192e25a8342801326dc00440cb8c96032a2b9c6630ae519ae20582b6800f1e9c00342f385e6099212fce190a9d07d612f81f48c9b0d5c085877e8abb182c2ae809e8c9307ac382855d8aba22522b9c4430c1d0cf63328689067a15ca2b1c67b0ac5158623385608c3b362c0b6811682231d8408846199aee164a307c7350ae517ce698865f021e17ea2c9c4a31b16110c24285738cf60d8c2b1c46712f6158615b8e110aaf153c205435186a219f2297c3511c091416428867c89b336446d244a39b1e19aa242cd8f1b4911ee2b186488017002c32444679c86155a205ce43094503d627789a501e907de00686de809f0c0c027407f83ee01fa175c36105d50dee0a7840a829720140a5436d8c3a02fa1b0c3210ac10b061b08a0082230b040884361807e14d4228433b88aa1992131c4ad126a1d2413142f78106041406842b386061d7212dc9fb085e164a121c43f127500fe29c803e847302344ff42358efe040c24f4229856615ca0fac25b06d105e66c1817883db28944a641798d16027c6c741739b0619ac3318d8f014a35b43b7409f8c16027c30c403f807e14d4502415d8d6625cc03b4159886a16ea05fcd310e86165a046c3ad07621a4a034c77113f5010e11087c0807f00fc4fd87f9139e1acc4c38a00807f00fc2b58a00807f010c01f808d1406273c3598069017e121415284d280d3023403483e4817f10bc4f9803905162082034ca030a2a27cc1458069149e1a8c50082d5139e183c35f8791017d01a64f9828b00d21afc500406993e600e41bd842f0f22066c0ae815906da1fa42ce8a008087280447e89f5007e273c20a86d2807f00fc2b58a00807f27fc0468a030a2a04f40348711139e280447e875502e61e4c359860f0d7e27ec3c8895512b207b443b8879054a010c2f7815b126212140bc87a50f6a090c0518317142208e417b82870cde00fa0f6c535081105ce4f98a0113fe05cc43c887705921afc1a4828b0f221a9c30789fb0452123201fc03f0469010e3c989cf054a0ec438888fd0eaa145409e89f50a0a028422787cb0086030423381790be61b8c3a281f482f302843c6873f104d05ce5008535081104e635988f8822b0ea4297408d811a15ac500408d811a23f4500408d811a04e41f2408d811a27fc4fc813913ea1054407408d82721e4c4fc808d022a1c44326408d82f205cc4fd808d13f626ac4e78a0111de19bc29a84d882e727d422789f9139e1c444d586bb140624cc07682751402056c22789cf13f226ac35d8711126614d444e8173007a008c16b833b01721a8c3164179939e27e44d586bb02f2056c4fa844f140610d429a8173140105e64fd8a010f4504e609c88fd140104e623d813913f60d8209cc7cf13fd02fe4f98039087e280c379831103da0d0c0bc8139017d11ee23d8a008d770eb41d888ca88f71c4447e847b139e23f44f9828b02b612343d685310452210223dc9fb0c1e1ae435d847a8f5b23f438886b90d7611ea316c9990c591e8e3fc89cf08191e566938d3b072105ce47e89cf113a21dc43c81b3007a0b240bc406980d205cc1f246f9800a26f2372c39b089e1eea0e8c9ff00720742354c2df083905ce4e786e50d5205cc50046e593e6273c50088fd0d6614c43c8895b069227ec4f9828b0d4e08a4246436d93e610d4168836c82e7257447e853080d327d43ca8711139e1acc0348a0111fa14c44ad89fb02e627d447e844f139e0ef42ba417393e61b943c9878d02e610540da86f880d31e544ff887710f2280403447a192ee21ba3cac535081228020bdcc7f02f631f223cc021003e14620b6c15702be11e20b5c16b02da11e23bcc01700321462371c71110ee21e43f882c9113d165e21c810f0edd01a6371859700d1114650287110ef10afe15f84508d7f273c35f4783905220bc03b477d85a216720bac441020d05ce0ba81730f190a8e1a682a28ef7218c39d438b871635da340cc210d011de64e785288ea331a43a889f88c1f1fe43074773944a1862131c7ed04c518763a1861c8edf34941d04751942e1d423b3ca1710c51d662aa838a84c3316c1304717880e0fca282c9f5089e028438b43a18c0a0e821fac51707ea141204ac9f9002e0252259c47509661e4429842458b5a25d468e89fb13b2091418546ff982e18c42a986fe8eab14d427b426384c625e2248c9f918d21194248461d88721f3430e41bf88ca06fa3a8cc710e7711944af473998a61b52395c5691b06362a393c4d518a604ca2eacd250ba91c6669385548d9f1b2c50b458f8b1e27ea163c2c713e50b763678a04811f07ec047404f89ba013c22982dc8bf3285c6168c2b13ea2e4c2fc86fe857f360c15f4341940a0f041a045198a3221fa382c1eb013e1832356c3210d5a3012162c255058918c660b8630874310e430e809f930a34ea03fc09f074201fa37fca170f86158237cc2ed0fc11bde4fd805710a911ce4f9843108e515ce4fc80a10ae6295c3ee4321864204444a589150a991b864fa80c701a217bc31f85228dab218c4af85c30d9b119431c46c18af615145c98b7d05260eda34cc9f51726) (ReplayFast.packedGroup 6 0x253c02b8959116a22cc3c383e3108e0f9c15587a90a1a121c387825a808b05cc0bc807f06c60d940a38423061212d43f48869024e01143548970828f27e403f89fb0f0e37ac22289f903e60a1c6d58dfd028e15cc14c831f1c160a0c24086c510d1053e68e8d31182e053a18dc8fd12e60f6c14a8733096e21dc43342ff919627e201dc03b0a6a281201dc03b140227fc4f985390d66273c223815d13f60c44401842f063614e4500803b05fe27fa18dc9f50f6219c40a0839b084e082421489f90146209c28a8a0285ff273c20a815c85b31cd41b183650c4218946c5881505610b0e3ef830a858334c468e8d251a7627e42328c6918a60e3a158cdf10a5e37f40e882c2849326e42ef4245941a1f0c2d6421386360ee201dc03b0a6a28120a7c30b0e960912037cd311a7601bc1c740ab8d2a08fa049c019003a0d5a028c539043500ee1098d6f16fa151462982cd0326324c0f2813305c617cc22a8a0113fe34c462d8c1713e636ac2178287049227d45c985990fbe154c14880bf0a7614e470c897311fa051410b8d1d180a34940288311084a1da42ba84b50e1a13cc35b86af12b20a0c15582c11b0605cc05284110e6a0d8c1b280ab0252049c6f587e90ade028c04983e30a321b2c47588e500fe347460b855313f2319c16c8d771b1620546f7852f0ace074401d8dfd058502ae05589fe80a32df4629819318b6324c500821304922e4c4f989f50fbe305c2a982910a7214ec4b981451a3a23f470c85330a5a14d46b78545059a04cc17180bf050e27fc2178dab03ca17cc22a80511a622df4629819318b6324c500821304922e4c4f989f50fbe305c2a982910a7214ec4b981451a3a349469d8e190a6614b429a8d6f0a8a0b3409982e3017e27fc2178dab03ca17cc22a831d13f231a4232838f1aee02943c384190cca1a2422283df06c60e741b288691bd6221c14c814680a3360c0b980a508220e6c3c38735044211141b1836500a238644fa869b0412175c0a78803112e1e2c6fe81e11196243c158405193f207cc20c82ff0d6e21a402b82d100a10bfe44382991bd6051a160c4a10dd90aee29783510ac10ac66f58e0d0ae505fe35b86af110e0aac3764051868a01440bf429180b2069c3bd87c305d5092614389ff085e14e44b988fd0a76085c2a1839b0a6e1da418484b50fd221a409380ab91a601140cc80ab07120cac467417f82fe25c210dc5350a7623f44dd821b0d5e1ad41e0897d0b52076438f88030d1e246c44b421b91fa25cc03b8531100a200c0ec83dd078219fc18c421792ba1a844a7420993ea25cc104869a842728044fd853912e614ec0a241d19bfa1a1a0dac5470b5906a634e87210e462aac3c484990afe0bb20d3c73b00b3319c63889f912be016436a41938a8a1ab2042cd6f13fe17cc0424147940637f43bf856281a717043fb40638582018c0ad87bc810b02fc22a857280c7018c29a8a0513f2021429d8a0111fa1ccc43c866f13f61f6c4ad865d0fe2259c29c89fb130e25440b880d31061032e70082b71c26155a042c53b13fe018c29a8a05010a27ec3fc8a0111fa0fec13840858cc227fa031ca010a6a281403189f90a761ccc43c870b06f623f429c87070df5018e29a8a05140214ec29c81931ade0b0464980cb180a0b4c29a8a0513f21c2c500806313fe14ec294843111fa0b741d885bb17260ae412485b109aa0b8c2f984550a5a0ef422281470a7238646f58dab1bfa280c698828b02b600e40428535140a280429d85390ff21032042cd1d12d2069c6b789ff087211e43bc85c9010e021428c80d10a0e040c44941a78ae61dfc14d81cd0506085c436419393f61fe420640cb8a6a27e429d80cb0af22802065c53b00c614d450289f90e1627fc2188a01134e23f416e85010ce625741af821303be14e4065895d0ce623f44d3870b0a720ef429b853108b61b1c15881b503261cb43e787310cda1cba065c531019627ea031c53b062214d450289f90e1612fc0318a0111fa1ccc1bd887910cd069641d86e51725018e29d8a01035212fc188821b1b56108c16085330a5a27e429a853b1402140428b8a05035211d438582dd076214a44d38deb13fe12fc70c8dfd14060a2c0ad8039061e018c50089a708ea0c4438582130ce611743fe86c703be194c14681b5034a064c038872d076e11cc3ab8731034d018e19181d11a3a0a447058e0d08fe1d24256806309be12d210dc9fb0575032e500895b058214d450289a713fe1c2c14582130ce61ff435586a50d8e0b5c3d781b5034a064c396808704361d5c39883b7034e148c06589f4835314d4502853b140206a44fd84bf062210320d4c9ff087e14d4502803913f21c2c29d8a010a52140428b88fd05ba0ec46f584bf1c3237f450182c10516056c296853308460c3c1848dab0352280447e89a706221ff422e81df05620a343f481f90dad06a617f89ff087e056c197832d14420ff40d442ff9a3a0c8c1488769010e149c36b80d1053601d432641d193fe10fc01c828b02b60cbc194832d0d9e28840e886a707fa0f1c09586a30b6a173c17f4323980a056c15c84b5172628844b085e4852330141698535140a0c9c6b789ff1a620b0464985b109aa0b8c2f9896908aa15cc21c8d4707260e5c19283230522021c33b45739b0602942b9443b85ae10ea2bcca050af2)) (q (ReplayFast.packedGroup 6 0x2e5415c8c5b18e227d45be817b12be170c002826d0cf216b20bdc2b918b62df44f98c7112be170c0bd81b4835315a46fe81a88373078c30741a99b560de4305833d1aee19846b6418f8ab207cc1e8418d859a11ea0c3c06504b9061663481f318a627cc50680e7124a169412c858a82ff1adc359846282c313cc40081d8813f027c2b9862b0b25052e0a58622829f0ec443a845681cf2df407389f282972df44f989f517260b0a0a3cb7d0d3227ca08fc9cf0352106a01dc03b0a6a281207ec7f902b9011648f804481d711e40b589e881cf27d45c987df0a25030669882e312d2165c21c895f02f61fb203cc9f905561ec44fa844f01422752028c2cf0d9a0cc2022c6170a3100ee028803b13e625cc35989cf008a16440a580c10f561c6c37486850fe2039c4f980510076030403c8a0081cf27d42f7835b030a1d043aa40c1818223f450040c193e60144022814b0b22000c0ab86b312e600ec50089a501d607fc3918721082612dc3f884f10faa177450182e9018227d42f787b1030a039c17e40eb807628044fc8045000605840af8051139e1acc4b989f30eaa145c075803b00a2273c3aa851713f21acc4b980fd00a21ddc02880450076273c3aa85170d6616444b9882d02821bbc0c681870f0a0e0a07ec1f300dd03ae4fa87090bde1ec4509866d030a0504046845b014607cc50a824681cf0cfc17d40c193f21454050844f123e09344ab846d0a91011602889cf0d6625cc01d89f3008a1c6c50088fd0eaa26d44dc807913ea16642f78a13052a0f6c3fa8741096e1e3c18b877512a501e64e7871b09f618cc47e8755137226d4501844713f61eac3598973089e0a1c02b853904f60a0429a879d0d7e01dc2b5831b00f221e425b86e90de2129c2cf87831066067c07386fd08420a843ba40798fc2200c38d89cf0d661a143a084990be2135a022ca0100a2273c35988fd008a1c8c39085390931011650088fd13e600ec02889cf0d6601e44fa85ef0fea1d543cb85390d7e255402289f50f6217bc2cc83d7018216fa022c9f3007601444b986b300f227d42cc87b11402111c4fd89cf0bde1fd447e87550a2e34c44fc8c69124e11c42328c5316fa064c62d8c710fbe2e4c289853f0a8a0b3409986350e8611ec1a785f30c9234746fe85391bd61e3c3cb86bf12aa01144fa8e0d06ea088c0dc40459c3207cc6928d3b1b56360c0b984430a6a19ec23382b70816153c708897b06c61cd40bc80bf144a35b415a8044818326cc31d407f93f207cc314407980a2273c359803b140223f403f80510f020144500803b139e23f44d289f9140614d403c407f80fe1c8c3908539093101fe4e786b311fa27e44b987550a2e07cc03740798eaa145c3d882ab063216841d8844f014220b4060813505de138c075406f93f2113c05089d70282039437440518a76014202cc9730d42047a028ca0100de01444f9803b0a7228040378079140214e46d5803b134a23f403789f31b06305c5be8973042e30142a68287028a27ec70c854518a60b340c98c9303ca04cc17185f3001235b422a8d3118b614d4465831b140621dc43c8b9501de14c424c80571bfa0a3c342871d0f36129c6f589131032383403f80fd00b21e5405f861880f327d429a831a80df00ec50089a5001227cc4fc853912e623f40a382ab054e27d42cc806f10ea236c27888e907c6176407788e7031e126442381c511621392037c539007627cc4fc8147054e27d46d580091ada2df42a28c53059a064c0998c9305c6119462d8c6918e2257c05f8c17140225cc47e8217180a15340a28d1d1a4a01bc6bb87df1726053c4fd8e1903ca17cc22a8d311b0605cc311862100f213641b1836505b20ac46cb8d990cce243446687f30d960d720a3c0091ada314c60b8b7d140214e44b988fd042e30142a68c9313f21194634819318b631c44af81451a3a34940378d770076269470c8545059a04cc17180bf03ca17cc22a89f3110e1adc2988dab028e15a443a8deb0a6a25f46fe833d1c1a24444538548828f280429c89f9110e36ac4b9814511fa058c0b381f30076280c28a84ff001235b46298c1716fa085c602854d19261194634819318b631c44af8d1d1a4a01bc6bb8e190a8a0b3409982e3017e34c43a181e50be611544f98d8302f205cc26982f506c614646f5853500fe1f7c0a38763079e210c12741479b06362c68e854518a60b340c9813305c627e42328c5b18d231c44af81f303ca17cc22a8d31182e051c0a7817f172611a42c6424f8922276416c41c991fa085a03fc9f5054e07cc28a844f10d601fc05082f502ee030423e824f026a15920bfc54d18a627e4634849108ca07cc18589d9172611e43bc82a70a15051e6c181730c42110c03c8def057501fe4fa82a705dd00260048a02808b166423c87790fda146423e81c901321faa004cdab0a72280447e803b12e638645be854518a60b340c98c9303ca04cc17185f31a62316c60b89f3001214e450088fd007626944b985350a760a1c20a80770d6e1abc35a89450fe20bfa004c9f517261f7c2a9853b0a6a14b42998145042e27ec68e8969050e0a443248d25063627e416081f3056a14542ae80450a7228044b9853b028a27cc4fa88fd13f600ec29a831b13f207cc2178599134a21d4278831911d225f400489b300fe06040bf407f8aea) (q (ReplayFast.packedGroup 6 0x181429d88fd12e60aec10b8dab1a3a017201fc9f313ea281429d8539000e0a9414a873310ee03bc01bc7b711fa25cc2cc803709321c7434283db094e1bd40e989f0801327cc4fa87df000e14e4502853b00d2002447e8973042e324c60282a1057634745be8b93010a151432382e30c3e17cc0f68d251a6231a401f89f313ea001c29c853b001219644fc403f982e00fc6f589f313ea1f7c00385390012281447e8973042e30141508b7d172602142a2864705c605cc692896918d236ac70c8dfd14060a940bc809f01960f3c15f89df012100fe69d803f080902467058e0d0ec6098a042c111032501a61528a050a76324c4f989f50fbe14e447e800716fa15144b982bb042e36ac3308d1d180a35b419082cf0b62157c23d82e30cae17ec22a800913f231a41508d250ede05cc302805d96fa151460283210b6211ec167855f0cae324c17185fb08aa0a941bc85330a5a14ec4f989f50fbe2e4c29c8e19000e37f432c8c171bd6360c221805d144a15542a88c2b079e06e202ec2d90126027a004ca05052a1c2c38384b7001100fe51280eb13bd00de4b986a10caa12dc2954009940a23f41bd8866800f14ec01f80070076280400489ff1406281415285430a7225cc47e8217089e10bc1cd84110b9207644b0825d06120102003c03f001227fc50182a513e614e4003879314021acc5028409006e057425c81830271001e50182a5140a27fc004803f0a72001c500803793f2028415382030a2a25cc47e8145089e10bc4ab81d9082a039417484b50e9e1fa44258091040a1b941d98068800f2804649800913fe0a9422781d906120ac401f853912e628140a28d1d16fa151447e8217180a0c842d8847b082e14044da89b913fe0a9421780090e16269c08a844f03661c344f984f312b204046d58e1909aa0b8c02e89ff0012281429c803f089e280c38589a711fa04544b082a51a6236ac4b982171266051468e81d906120c3c25a8b7d180a0c842ba86b70a8a16c426a82e312d235bc23d84170be6115401b801906ae10bc0d984f312b21c3428089b5137227cc3db863b000e0a7c152830f061227fc00485391c3200fc6b78dfd013a08fc091808516fa151460283210b62135417182a50cfa10e42a6819d182d02166f58572800f1c0c3c588e50c4e1cdc1f0843d0f321b64003405d972a0d842c08deb010900de4ff8a030dca00dc028c543050e02aa01fc9ff0cc20a92004ca050012273c01f89f5001227fc5018a05012e2df42a289f3140a00244fa85ef116e301419085b1059e157c23d8b930fbe0c0401f8a0313fe017401d876118a60bac028834f02b6280415285c91bd614e470c80fd0d6610bc6d58d1d0d7e104404285f504da097429f822318ce091204bc9f90b321ec44f985ef054a14e41f286b312e610bc500808f00ee1b9c188839b0441023e4fc803b03e60fda02ec9f313ea1c6c404403f93fe19841524009940214ec5c989f313ea1f7c5be803f0dfe00246348c7113f2281447e8545032616c42af847b19260b8c1a78c17028e27fc0528d6f1b0614e470c805d13fe1984152405d9a6217cc4b9814508aa085c6d58d1d0cc630144b4858702d634941618d3b019625343ca8a2501d61542004c03f13fe281402e80090cc20a9202ec53b140a14044da89b913fe269c38588fd022a0b744fa87b716fa151401f81930b622e4c4f987df0dfe157c23d8c9305c60d3c60b80a51ade360c1528dab0cc234c42f9859912e61154331805d06220c3420684370e1a254470c8d1d180a25644b482b30586032c4a6808f0e8e1d141f186eb11ca284437e8c2b026e37ac042408f93e627d43ef8b93054a2df463385811a4a1e5469d80fb144a1104247405d854a198421789f513e6076411082090402274201fc53b140214e470c8b7d0a8a27cc4fa87df172604442d8847b192627fc50282a5007e30143b08301059e157c171834f1b5619844b981451a3a023c6498b7d0a8a27cc4fa87df172604442d88c05059e157c171847b069e0a9464986590b020172047c73900bb37ac042403f940a23f410b897280470a9401f8a01045218cc227827f0a7209d4140856b0d7e17242fa87cb0046025c047805d00c20d4c4054023850208a412e82df01721504011803c8083056c2ff8127047e01040fb42d99b0605e46bb809f0196362c3b18a2c83db34c4345413f93fe0e6c09f408593fe02946c18d6f0bf611543318d311bfa280c692876f010a34ec1618e0b1c1a1d8c06584af0fda07b209cc9cf0271027e6c1809e859f2df419089f30eda17e2161cd83014a1cd2160c83708390aee29d85390ff210320e8ca05057616a2065c36306ca37ac6f7852f03a2119c6fe80ca85772afc2d1416192b6281447e840d0ffe0582126c2df049905ae21c876f08f205ac4f487508567151419085b106c2157c171876f087203ac09b42a198d22df45c9836105410ac61538887013621a2152c535140a280429c89fb0a7610343fc42a198e2161a148c0a50d110a3e013822e8263005c4fc801f0da2292409841c593f211946348c53060216b432181c484b320144334227844e085414140ed93ea113c076424f93f21454368424786fa0aca0d0c28702b60682111c51503e60a9409e8255145107662178a06838b314c512839108f21b2c24841b59b161de408b417b98a6) (ReplayFast.packedGroup 6 0x546031897307b614ec29a8a0504921edc385859913fe0e6c4fd8039051610d429c89a711fa072416e80430d6e05ec188830f096a13cc38681991442256409580cb0d06066429a8a050a7623f429e89b513fe0e6c21a82650e5e05442e9836b0b960ffc215822b105505ee2cc82210a6e1f0408084b70f15010e2cc8973073601dc2ba8499082a010a0bcc9731402072447e859913f600e4145843500ae01dc2ba885510e6088416b82d110d2207c0cc8a210a9615dc0ea829d08b20994105884682eb000c0ab8357046a13020b9c9fb02e619844ff41738a7214d429d8a0102cb281447e85290e261c5406c8498820307843e080ee813f102c080809e82bf20842bb41518c820bca091c11f02be048a0a7c0531275052e10f8088828f229c6c1413d85ae06ea09cc28b069a1efc14c825103d21daa09bc1410ce1048e6c18d6d13fe1cd424281b50ce9047e6b6876f0eca35b44ff8735090a18742384115972618c2088c6890e561362037c553172627d4506817500dd023669887430119043e4768388820337ac3af400b860a002a07dc7670e7618e42e140ed88f21de413640e789860972004c00913fd023e39a80e6811b34c4046808f021e1d92075c1f50495039e2218363013902460488a04812b1c641c5407980f224b404a409d92f6141404b809d0cd5039604c840f098d036635780d901dd001e29a8006819b045c087838a8197087410685d1040e1f1205cc3af03f62702055c6310af61a0204fce1304bd0276708825e8137349c30240979c32119a04ac60d0945024e22a84a2811f07ac331408d8c1a198a042c1eb0cc901e63068664807f15c401f406f8cb6144a02ec00f03ed013e29d84f4808f0b8c0f285f280770d0c25a82e080131f543284007940a00244e78006804730ac616861b0a39001e5028007004627fc43a8a010d26002447e87230e421acc29c84988047013c00485390d660a945028023140223f42ba8007140615ac0d6815d12e61afc401880500ae104c18c84ef134a247401d85b9068100ee4fc809b054a10bc5008287056a07cc0c7803b027a056c2fa852d0a6623d4023825b09f2094c41f404f940214e4004800713e627d43d885ef0d66281447e815d07ae1afc2cc88e9100620144aa833308260fa418c4047885e172414381f311ea14b429982d5066e233c3f4823b143100a625b83c88047002400384511401002629d8023005200ec0048a051402001c43a87330cb227e2014c2a5001228140118a01134a001c43a8a030e6623f41c689f90a22011c15380950a72013c602865902fe00a46498b7d0a8a314c16680091402001c50288750e660fbc171818d069e31a41908c5b18e2305c2a681a70c0e35b422a89f31c3209bc4d989b711fa280c0d685311a3a25544ac8d250202181402e89a51c1a127c488816480bb01740e28759172a27e42328c93030a25d202ec2a51bd606a2014c46302c600a42298246809f25743508530808f324c0118c53001228040038a0510ea1ccc4fc846518d2196460b80e712ea14e40238c05009e1984152404f800e15a45be854518a60b345008a0510ea1ccc1f782e313f211946348b9313e627d43ef808518b631c44af8d270c0a06341a786070e0a35b41d08e190d2637f46f5804f1a3a1d646bb8dab0d1219944fc846518d22804629833d01960f3c0a58814809f23f44d28875054a27cc46b840d03ae23bc3ed86b110221ffc0e0845f114222e43614047940a280429c88fd12ba1a8429840238046280201fc4bb0b8d008e0038a05001221d41da869311fa1c5425b85390a36219a004ca01001200fc153802313fe0a941d2865902ce058c01d8453048d00fe4fc8007140a14e410d403792ba0f32011ca05000e14e4294870b13f21c4c38a88fd001205fc24c4009854a27fc004800713e60c744fc86590cc200ea004ca0513ea27cc003836713fe0a94500866112e6281429488fd0e2612dc1b98725116613f2003ca01140600240038539006e28144d288fd139e1f8440288030732201443c89cf1006104c0468973134a23f428786b3004609fc01f807900dd00fe40188050f5622ac24a803a806f14ec502853912e6002447e8007134a280c152821700ba324c502853912e6051468e8b7d0a8a23f410b8c05064216c423d84171b5600242278007134a38646fe8a03054a0de41738303005219846b6803f0e661aec43b814f18ce1c9c01b887901de0b8c29884990bf61c7438385b908aa24cc0bd8deb122612946928e0d0c0a027c5128555066a013c26e85c9008d017602e87330d7600dc43c887701de14b429984990e3a1c1c2dc8933007604ac07685e513e101764fc80a100ba023a048c879144501a635780ef096e177202ec9f9054e028428a844f08c607cc0b385a50b6e089424d4037940a1ccc43b82a513e60a540778036807f113c4fc80a1054e080c066400993e627d4502853900120f945018007134a23f44e7850f0f6217bc35982a50fc225cc2cc811f050e2014401805708260e6404685ab10f21fc401b815113f207cc140827b007e023c01d80a30c5e1be41fa403f85ce112c41a82f88013324c5be8545172627cc4fa87df010a16c40048c5302660b8c0f28c5b007e31a463889f908ca257c30382a5140a14e432c803b0cc235b422a8d8301ce25d469383a10946)))) (q (q (ReplayFast.packedGroup 6 0x116c227842313ea04d404080db000e00e44fd87f9140209c206dc82101a218fc2f382e50d3e167c40e85eb01b61a6c0d88803096e1d040d080ef094d04d60ad80070d4604343c88531026a00e44fd87f909e504d6003815b0d4604343c889f5051206845008129044e0974063802b0e9a25cc35a869b0002175c018411f884e0c443b489fb14021032087cdfd0203007c00d8deb06ae0272072c8fd140100be500853912e614ec0e48539000e039421a8973051214d45548123096200bc0008309084e16ec10489f5091a0f6c09a402f9552048c08f88fd01ca001c434802f02b212d421587e8805f047c43485391376001c0728aa9024612c401c843512e60a2429a8a030a2e27d42cc87b707b604d416380d102021d343b48285005e109c1108091004a082434d89ff02a6200c0518741112e036c1f686eb0f22043a080c97313ea0f6c3db8599023e21a40728007007223f421a8539051214d45548101024e1a5c20f8841096a168427982210f8212da080c539000e039425882c713ea000c14484350072034431f897307b61edc2cc811f10d223f429a8aa90fd208fc34f842704420a1401282090d3603e4048815310061d0423b89ff0822126444b86eb020213a4033825d0f2223b209ac8fd010e265c4ff85a106f6024443c825882470e6c11c411f81ca001c01c88fd0a7210d44b982890a6a2aa414680b903f601ec1d785bd055a03ac06880a313ea18fc34d87b707b6148c21387fb0a4a12d440f885706f6053a075c1fb00f60ebc0e540e58a7614e44fd87f9081a280206dc2e905ce1e2a056c0ad0459034e14e81050469029644086e081231fc4349408f85261e441a486a68117273c349403d8a76280401e873281070324410858280ff283c47b84c90bc501a64fd834706d204a440f80db046d018e04382970a1208ca02cc36d130a10e2004c2c3001101461b7808e803b14ec15b40098eca360c0914003800614d450285390a7625cc0a28a00800714d429d89fb086a000c00e804300121ccc500404387622162004c0510d6a27e400e828b13f610d40018039011614d450289ab140614ec50088fd04de0b7428a89190faa112c00488a70cc20222004c18d0012039429a8a05140223f435081ff13f60c0c50185330a5a010c3c887290479010e02189fa80a3000c29d8535076a281429c8a0111fa0142021c34713f20da409a881f04f203aa00ec9fb086a000c29a8a050a7214ec4b9801d008614d403189730a7214ec1ed80691401010e4fa844f00860ec443c8877036603bc03b8a00808714d429d873314010076021801d13ea113c00189fb086a14d450285390a7628046f588fd00b202441d88877074d01a6502870b0e6623f41bd887901de0142021c01d13ea0a2c29a85390a76010c50040518122126200ec051180a27e40318973051627ec21a8003007214d450289ab064e347450185330a5a14e429d8c17140237ac47e8165012201641d8887701de219c02b8575093220140d981590e26240424e844517260504318883b01a601a400e8c93050209fc13d85e30bc2020a00ecd6d1b56360c50189f90a2a34c46fe82e30bf625a40b5809308860074421873506c6027403f877e8107207c2bb401d8032007422083570ea2027408f836280d3280447e897300e6060c0bc405980c614d450285391b56360c001853b11fa024450189f90a2a014460289731a620a2c4fd84350072022c4d583271a3a37f4299852d182e0ed416e84090ff6126425b81ff192601a4077896f05060ba43ea879105320a9c316881f1726078c318883b01a60b8c2fd896900b20e6c041842305820fc2041c9fb007210d409d8577078a24da02ccd6d0ca20dbc0b581db08861cd41b1809d0efe11141f883eb084a02642bb405192e614d450285390a7607245004003940227fc00189f5082a27ec01c89730a6a281429c853b11fa072403b84f30a6e1adc3c8830f06120142021ca0508a223f429481ff0e161c4c38a89f90ff628c2001c9ff13f619844ff8173014a360c4fd8039051635bc29a8a05064e280c299852d0a7214ec0318c171a6225cc0a8800302da197c1b781750e161edc02c83db14020e6c21a8535140a14e429d89a711fa0b7449980430d6e05ec21184b5103e0e241f982df04ba020c0c241758eb605b400189731a6227ec01c828b1ade27fc21a8d1d1bfa280c50289f9140237ac47e81c91b56301422182d30d1a034c0c186b319260b8c4b4843905860d8c04e835705ee05d20a8c18f02a228020c7c06312e634c44ff8173073602946c18d6f0a6a28144fd83271a3a37f450185390a76305c4fc80730a2a28046f589a7039236ac60282d302f21acc649818f053e1d2c3b1868d01a60b8c2fd896906de110c04e8363058610e40b587790349063e031853b0a7214d450289ff073627e40398a01134e05e435b8973039223f44fd80390516063c25a87e9024e06620c7c0630a7614e429a8a0513fe05cc1cd89f900e6280c50089a702f21acc6498973039230146d58deb18d234c40528d831ade27ec1938d1d1bfa14cc2968c170a6e1e1c5c984450c6220ec06982e30bf625a41b781b708860b0c1b1809d1c1604e4706418d8cc227ea0c2c17701a1060e0398003073627ec01c828b086a015c2ba8855018622fc110884905a20ba4434881f0c79) (q (ReplayFast.packedGroup 6 0x14e42e288fd13f6232c21f82d5080500ee01d82c504aa13442848189012e10c4068403b800e280429c803a813f14d45024097800e280c082805f0c260e0201dc9ff11fa10c401d840d0ff100ee36589ff088230ac4fd803905aa233c0a4803a8123280403e800100ce01bc0038003050e27fc12a88fd08c1019e03e8a0113f2019c27788fd1195019e4fc8a0100fa00040e8871d0e3e01bc00389ff012227fc0038003140201f403389fb0a720582048c6cb0a72171447e89fb119610fc16a858880df07fc0f9806f03a101f65008539000e14d450288fd10fa21ec077807d13f606b2046c9ff0a0e08cc09683d280fb27fc21883a9010e0a1c30d8c2d185607c401c857501a2193c299852d01c603c401182d506fe1b2a038ca0503fe07cc27b806f800227e2034c3b107361af2031c9ff0a060e7c1e940518ede014421c4061972601ba028c0ed0a7d01361448483018d0126705849f02ae04e2023c003010e10c4144885501a201540c3403d807a281200ec9f908ca31a4629857b059a0fbc00e40418266011a01ec0010cd100be054812e805b02a4056402b8f22256c4ae834900d1008621c8050803b0ae41304011899e1a1c04b809f0039000629d80010a7228044ae88fd0a621a82000ca01155226ec017853b024623f40088a0300020b7c00f800702b6145c015802d059600f421a83f90d2223bc06185330a5a008201ec5390a7623f44fd87f904e100b629c853b11fa001c01c89fb0ff209c2015c539005e14ec47e8011000e056c51089fb0ff209c2008c001000e2aa429a85390a761e440088a0111fa00ac298843507f20dec399887901dd00ae4fd87f90a7214ec47e82708043108c38b401182462802000c021155226ec29a8539005e14ec0038dfd1406145c000802b13fe35b401e801102462802008c791009a00b4008800f050a00346d5800318a6301416982cd02b60a246c18061034201c45008deb025227ec68e88fd012210d402087e90092132c298898304ba14cc2138b930d720a740408223088a0ae464980d118ce04cc2d78047018208d4028403d805627fc0038001005a008429a802f02b60a242f182cb140223f44d288ef13f601740d581af007a0a0a030c1cf0d46062c0408237045e09ac0308143085900ae0318007140223f4000802f0a76056c00b81cf0056043425a40638042001c0018a0111fa0a24000802d010e10c406889bb073600bc29c853b02b6145c06d812904ba01ac082817702060194031844d0a0e01fc05740018042001c55485350a7200bc29d815b00060a245018a0111fa000414680b900f61a8c08687910a6201f4046811904ba00cc053812b016a280447e828906f62694477851f059227ec255852d050610d4157810b01a102d64ff843101a2042408584330a0e0494118407d800e000c62989bb000212246338c0501d62e4c15c85af05a60b340998539005e280447e8aa91b0614d429d80b90d46056c08687910a62048c1468deb1b5637f4705807d016e006405380b5000e10c43c8807b155214d429c802f0a76048c47e82890066029c0688109021602bc26584c90a6610cc0b7850712060f4c07485a0816b04ac4ff8d6d06f6269439988ef0592009c4fd8d1d192622240098307018202d205bc0010172097409480da816b3664028407d91fa001c25889fb0ff209c2000c02f0a762804003815b00fa02fc00b81cf014e043409384b3047e02dc05a8007005e029c47e8021155214d429c853b01ca049c11f80010f2200cc09188fd051210d407a84c90b42009c29980dd010e27fc43c80ee81cb27ec3fc8270817f2aa44dd85390a76145c500812311fa001c1448a0301b604a4093825d047e020417285e7017d0376068810900aa03c43ed834a81b7280447e8539005e14ec003802101b617244fd87f904e1036e001828904ba020411b806b017f02bc01c857c815f27ec3fc8270814f00cc0e781a0811b280447e81290b9212bc05789fb0916234c4ff407d955214e4017853b0a2e0084500812311fa056c003828914061b5c11f82e50e7a01f400382890b92131405387a113f501f603e8017039e04343c8808d01ea10ec134408d940223f429c853b13f61fe4138407d940626ec1728aa90a7628040918021000e000c144851704ba0374222844d011a145c50189bb05ca2aa4017853b1402048c2f388fd0a5a01f2046c88511160fb203ec11d02b6001c14488f700fa0a6c133407d823a13bc00382891406283c1a681191442067c4ce89fa804314d429c853b000e00841e18435086213ac4ff89fb140223f44ad898700fa1ccc1dd8171022501c62f181a114021e4419c4021955214ec01081231401008613f8c930a5a14cc00381fb1376360c29a8539005e14ec0ad8a030a2e039406d801b0042007c16f8071000e023401c89fb0ff22804138408d888a113c225801f000e000c0f98c671b560a246298a03011a31f4139820f11ee0682046c11f180a0b4c1668b93057204cc17180470b5e243450182df0042006c4af808d021e0b4c1668b93057204cc17185af12be27d405f8d6d0712176c34d410f8e6a0d8c1b2810e823f031c10c8211042a06840e688f7080e084a038c42701ba1e7c237840700e200b42f184b481b7039413f8277000e07ec0fc8aa9137614e4017853b02b60a245018517023e) (ReplayFast.packedGroup 6 0x8e003829313f6031429a853b0002280403180bf007a232c2d5807d010a0a0c25b80c5000e14d429d806313fe27ec43381df0512021c21880b9004625740144023804600e406880530c59008e1448003010e0e6c218803901a218b4058802f007e062c11b80df0046281201fc289010e000c0178039073610ac0238309061e15d403a80ef00ce00fa06bc7e307a9013e26489ee805b03640948535018a001c14989ff010e27ec07189f9000200b45008007052604a429a80c500c62104350853b0a6100b64368a01005e00b403181ff009d032635980c8818b14d406240cf800e27ec21f82d50b3a0322062c16302ce14ec35b800713fe27ec21f837d1402018c2ba80c7084e09f40678007010e27ec01c843f01d20b1c14980d700be028c06c89730d3603144fc805501cd033e308823f05a2167429840c793f627fc16a80cf04b502a63f4877c805703640438017006a00ac16b83cb051d01ee03d80c680e307f4038403b815200ec5024069875a01a2075c1c9140903a614480d081bb0ea406e40e580062182071c0030569016e42a805b069502ce04382890862034405980470aea1fa435086b70855011e1448087000600bc21880d110aa030c07f811b008e141c21940df80d624ea06ec2d71122233a06dc00318a60b3418286c1182d000e001800681b3000c00340cb80462812010c021140900060008a048117022c50240c98d7e2812062c6f7140903062b58a04817f03d450240bd8b4e281205cc5c51409013e0278a04816f0c5450240b5881a2812057c35f140902b60a28a048153265c50240a78b9a281204fc7f11409025e3f08a04812b0f74502409192122812047c8791409021638e8a0480fb1c7c50240778e462812037cab91409019e43b8a0480c723f450240618e42281202dc2d70241015e2098a0480a3034431f80c6807f090c4ff403192ba023a011c52d0a6614ec29c80070512000c29a8ab910f221dc077802310ee21e429c853b006205342e28a00806314ec1ac8972804727ec21a8973004625cc29d880500ee2802011c2ed00e2253c01085750f2227e4268802312e60724500402380720d1c0618199032e094c13c805b0d91008600083dd0b55007e03d849a800b14ec0038a0100fa008c01880df000a0ec40d9844b0121001603e87f90a72008c29a803101be01f41888a0511fa110461589fb007200fc01185350e6627e403e8a0511fa26940018941000a007c26889e90fb2009a002c9150006314c18280230a6a14e439983ef0d66324c1718d1d13f21194634817f172602ac2d7895f0baa27ec00985fb0e9611044fa8107050e1adc6f58a0511fa01c42968533050630b436d86dd007201f40188dab01be0c441e7875b08e230ac0f885190d9610842bb80050316015c0108051000a27d42fe80bd09ce1384070823708b6095c5018401049901465bf847300c235b44ba8051012a0214344844306c637f408040218072037c14380c901a217f404384e11ada360c6fe8020807f018c4fd8039004614d439989f90062037c03e8311140a23f403889a500060a1c22084691856007c04085f709a227a40e380d10c12062c3ec806f0276087c1e5803e80c715dc266853080af191431b80c8806301f429c8535140a23f401189a5000630b4615806712e60514401880513f602443998693073227e403184cd02fa062c02b8031101a134436e86db030206540c889f50842166c0de86450c6e0e1c25440638a6a14e40338091140a25cc0a289fb007201f427583110186018a048c7610a7214d45028973028a27ec01c807d09d6201440183110046186c6168c2b03e21d2c2208469076221e443a87f1036603bc22d844f089a14b4276805713ea1fbc2bb83471026166422c89f9108e280c174893680cf01f403383b1096227ec3fc406780fa14d40118a0511fa2694001874b0eb611042348c2d18561ccc349826f13f2145c03387ff0fb6256c400802709a210840dd82db11de0e1422f88a080cf008c29a807d0622281447e89a513f600e421a806313f630b4615801f06e2019c210813d05c1018e01185350e6627e403e8311140a23f403889a500060a1c220846918561b2c4f481c709a204ac0c58063079604ea03ec535004614e450288fd00e226940018287088211a4615840d09e627ec2668349086a01f415e80f70086024429a8a050a7210344fd843511fa13cc4ac8349099a008c03889a500060a1c6168c2b0dfa1c042208469057a03dc02182d7018615dc0af873304de27a404088d113f2145c06883bf05b6052c037409185ae030c2bb87330fa627a44fc80d1038e01bc1e5821f109d01f6502840d13f610d447e84f30692161426689a5088211a44b980770d6e1ad4357842b05961fc4399826f13f2145c0bf89f5019627a406184250fd2108c14680d9072901be0358065046e13bc2a5406394021f6446f85d08077240c0628588804714e401d800700de280c01189ff000e021c2348441071201bc0318a05140210343fc402393f600e423489ff08820e240438287073604fc068893b0a12141c02f81050bd21134011406f93fe10c4003403b93fe0e6c01d406793f6163c16a83710c9500ee04f8535140201f44ff8007010e000c1438c2d185607c4037806703ba00ec500807d13fe001c043800103a21c7c38e80910d96))) (q (ReplayFast.packedGroup 6 0x2e545c9803d0b3205fc1ec4009940214ec0138007091214e41448009010e03940f9804d0016013400880070862256c4fd8163015221a2008c1690a61002e3008533053225cc03f808d13f600e401181d9088a013c05985e2801314e429d800b000e36ac0098003004e005c6fe8973182e35b44ff81f301b60a240028c9300323014169868d008204cc171836d002a280401f804d011a27ec68e80390eca37ac2218011004e004c001801712e635b400c8c9303e6036c0028c17180a0b4c346813305c60db44ff8a01011a34743b28a030a2a00bc0048059022e016c0338491008a248a008c36300f200447058e0d0ec61d2442187ed102a045c3118d8b13b2360c02d806700d612440a3883b01122e4c488817f0a6100664b9807f1401005e32c80268007000c62940139a62002e29c8007004e00a4500804d0a7603dc00b89fb086a004c1bb8037001a00fc01a82d7092604ac06c8c5300160a2400f807b0d6e1acc0328945192604540074017940201bc40087ff000e009c014800d01b2314c0058a01007e013460b8289003e008435b86b3128a324c028400b9402007c551853b011a36ac01380070052007c359800305121adc4a28b931402003401f86b50d5e018c02681f30a7601943508c05003a324c629801308d2305c41d84910136002c1788607006603dc2968a030a6637f43bc801b0032005c6f589fb1a3a10d41bb8719006a00ac01b82d71ada02242d98025093e01244668030803f001c500804d0026007c500804d0359007e4fd843506060ddc01b853b0a61004e0098a01009a256c29d853909e61fe2009c007002627ec21a8a010a7614e4006804d0d66010c3ce805d00761262009cc93000e009c4fd843503e6280442c853b0a5a14cc1d580691406004c00380270a420d5c0698255010202642698a2f0175004e0098b9301420a9c00f804b000d007e25e801e8027001c6d58d1d13f6004c0018029182e314c182853b140214e421a885900d20fbc17185fb1bfa112c18181d91ada0de40028deb0156003c2ea80250e3212444b9883b00fe3012014c027000e196429c8489140201f401380070cb200a43c8895d12b60d2449489fb062610d40164051972602ac0074037806e001a013c9f90a7200340138001140214ec0354025801a1dcc0128117088600bc1b18078808f05540a980850931007e003874d003e08fa013c02713fe014c02f80550a722804026853b008e2014433404793f201840104027800e10c404380930a72003402a807b008e014c1d889f9058e009c29c800d14020134029805f062214ec4334027884e16ec104802713e9011e095809113f5009e29c800d00f604ac02a889100da001c0238539004e27e2023c539001a01ec095805300aa22440438431051227e4000812702b60b1c01c8a0101220144026853b00e2124c010862d074613342f68595039a011c070856f0fd1024e00384310a72003402a807b008604ac4fd8091940201344774027804e280202cc0cd0136016401740278a6a009a047c535012d023629a80ac811714d430a40858a6a024203fc53501d501f629a80c880f714d406540218a6a0082000c5350001004629a801080f314d404e40778a6a030203ac535016d01ce29a839880df14d405a406d8a6a02ba035c53504dd019e29a873280cb14d446540638a6a027a02bc53500ad018629a849680bf14d4047405d8a6a01da02dc5351145015629a806e80a714d4033404d8a6a018a01fc535117900f629a85aa807714d403040378f220d241a3403188920d54235402f82220a444ff402d92b6001c01c8791006227b41a340299402001c01489fb00720a4c21a80f313ea14d40138063001a22f430a8a030a1e00b430a806100ee12dc0ae402d81160dec04782c900e204c412787b1026d00a629a87f90c2a02d2013c00d0c2a018c45e803c804b1dcc03c4015812624b419d400f93f231a40df400d8a6a14ec0068a010ff202d2006c9ff0736001c06c829313fe27ec21f8087001e023406285350a7600345008063005a00e4012800713fe27ec00780c50a6a28040168039000e021c4fd843f01d2030429d80630d6603242ba80cf0f221d4c00a4025850603a405882a912e603ac01180c706aa013c00a402393f6001c25a85e300e602ca00ac0470bc5003e0f9800d800e27ec4ff8087087e00e4074800d0a6a27e40038a0100c600b406281ff13f628044ff8087087e00e40fd81f90ed2031c0078001004a097429d806d014e16aa007c69f05a2035c170400d8a6a27e400080d9000e27ec5008063005a031414989ff010e10fc01c853b011a0054006800f00521fa402e80c7004a0d543a9825d00d6019403688d308c213bc06e812b004e016c05787910866046c0cd4015800e0a4c4ff808713f610fc01c80d113f2008c062800701b214d429d89f913f62804031829313fe021c21f80390ada028c02f801501b227fc003856d00be028c4fd8039087e0a4c03d828d010e023406285350a762804031802d055602c406a89f5009a14b429985230bda00bc401841112760d5402a8053009e10cc1a181a30bc60b5c4ae88f1017a25dc1518a02805f017c05189f90002018c00380390482008404a80370076156c1aa825d0386013c03f81ef13250056141803d09de00ec00a80a48053001c149803901a1) (q (ReplayFast.packedGroup 3 0x44005822101f2180c003401180ea0002002c01b0012007400a801313f60c4400b88050f2200641a380c300060ec400789f50016007c09480050022079a00fc0050105007629c8001140201f2009c0130a72011a004c53900120004047401b8a72004c50080fd0001006600383491401000e00480130005005e2758006802b1acc000401381160002008c5391402000403b400f82b2001a001c00300e60002006c0570001002e3d880008013013450040058526001a001ca01007e14e400640018a7228040018027001a00240028c93007e01340008659004d000660b89730a7601fc60282d30d1a03ec007883b0002) (ReplayFast.packedGroup 1 0x50036002400a801313f60c4400b8805000600341d8800f000e136c000400793ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84004008000000080000000000008000010088000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84004008000000080000000000008000010088000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84004008000000080000000000008000010088000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 87, 91, 100, 123, 175, 207, 218, 230, 235] 0x84004008000000080000000000008000010088000000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
