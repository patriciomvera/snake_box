import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2944a835)) (.fork (leaf 0xba16c2a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x16224446889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f636c6985b)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c456891) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc29833) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc56891) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x10f18d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2e45b837)) (.fork (leaf 0xba1542681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16625c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c718c7)) (.fork (leaf 0x10e195) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1111a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xc21742a84d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2444688b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108177) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c48821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc217c2d84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744680d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce39471863)) (.fork (leaf 0x16228448889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1181f5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2dc53837)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x72064)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xfa1742a81d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a2544681d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842c851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x117195) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x102169) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e434859) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11218f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb155b2b4)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2e45b897)) (.fork (leaf 0xc21742681d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea394718c5)) (.fork (leaf 0x12e25449883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462895)) (.fork (leaf 0xf21d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842f859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c63867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1be36c6b8d3)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233464851)) (.fork (leaf 0xea1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x133836))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2c45788f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47c881)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3986b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c428831) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1161ef)) (.fork (leaf 0x1422744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842e851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x10f195) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12681c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11018f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744d895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da394568a5)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722d44c839)) (.fork (leaf 0x1c61cc35863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45288d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2744680d) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10815f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b45588d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x107169) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xee1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11518f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394718a5)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744a81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19426845)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d432835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842f851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c53867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x10e18d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f478881)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6a1fdc8c714b2287a1fac92b125e0a421f9c3a5074609ea1f6c37b07020a6a1f5cfb71f8d0c0e1818e1487d30c0c70943d5860638421e5c3031c1d0f061818e0c85870b0c69643bd858634aa1dac2c31a510ece1618d2687630b0c69242d985b2347a1d7c2d91a390eb616c8d1a87570b6468c43a185b2345a16ec2dd1a010e7616e8cfe87370b7467e439985ba33ea1cbc2dd19f10e560058cf087230be464c438d85f2325a1b5c2f919290da617c8c9286cb0b6c63b42e185c2319a1b0c2e118c90b8e1718c5885fb0b8c62b42c998920bf41648c3a86bf0bf461b434b962618b21a4cb170bdd0d0e58b85ec86572c4c2ee42ef962a0bba0b5cb1102d50ca618784ce86472c7427b8501164e0c6638e879886272c944628a5914410c264628a5911e10c1e08e8b1a860b389c46d8e28860738240008e0a8603074458e42fb810e01f20dec1bd0edd0bce3b68bb10ed50b7e6378c7101290b7667a82ad19ed0b666898d15030b1ca458e81850e5a2c9a163cd0316e23412161cd210562348a160c679164104266708cdf19662da465a40fd999203f4665400b8016336c6648ccb057e002c17b82f919b604246448c991956002c17c82db19b6042466e8cc1198632cc65a8ca7192e0c0464342bf993a2d9c64f41099996332463f8b611901002e181810905f2326c17b8c8d05e631f41708c6d05860b0416382d905ba0afc0058fc51f862ff2005c00b18150afe15f8c1885bb0b7461142d985b230c2163c2c718810b061608c5085870b7c62f410985f20bdc16d82e105c632bc6588c9d193e32646448c8b18fe320463c8c6718b2042416482c3187230ec61a8c29031e309a084cc491886311408482fa86070be417b82db198a331c6598cb505fe32ac64c8c8b060331dc6378b5b18e10bfe65a8cb3193a2d9464f42fd85fa30941508c2685fb0b0c61442fb8d6a2c6a17ccc8f055e324217bc2db05e631ea16dc2f705f20b6c16482c3189631346228c39187630d4614818d184d0be61718c5a85ef0b8463442f385e60b8c16f8c5c85e70b8463542e398a6000c62a42e198c20a9463142df85820b6c62742c1858e0b0461f42c785b20b1c61742d985ba0b6461042dd85ba0b7c7e18fc117f50b7e0058c0885bb0afc60b42db85820b2461e42c1858e0b0461642c785b20b1c60f42d985b20b6c7e08fbf17f10b6e0058c0685b30afc60a42c985820b0c61542c1858e0b0460e42c7858e0b247df8fbd17ed0b260058c04858f0afc60942c38582306c16182c71f763ee45f942c780163002161c2bf181d0b0616082c31f7a3eec5fa42c38016300a160cc11057f2c54606400b96222ffa004c009175e002a15ec009175a002a15cc0091756002a15bc0091752002a15ac009173e002a003c0091716002a002c005168e001a158c005168a001a157c0051686001a001c0051682001a000c001167e000a156c001167a000a152c0011676000a150c0011672000a14ecb1716262cca14dcb1516222cc2148cb13162e2cba13dcb11162a2cb213cc00b1616002213bc00b160a002213ac00b16060022139c00b16020022138c00b15fe0022137c00b15fa0022131caf100150986577800a84bf2a64005425d93f6002a12dc8ef000d09664768006849323ac003424591d2001a11dc8e3000d08e64708006846f237c0034235916a000a112c8b10005088e4578002843f22a4005421d9146002a10dc8a1001508363a18006840b1d0400342038e7e001a0ffc73b000d07f639c800683f31cdc00341cf8e6a001a0e6c733000d072e33080068393197c00341c78cba001a0e2c657000d06fe32a80068377194c00341b98ca2001a0dbc64f000d06d630680028367181c00341b18c0a001a0d7c603000d06b63008006835717fc003419d8bfa001a0cdc5fb000d06662fc8006832f170c00141958b82000a0c9c5bf000506462de8002831f16ec001418d8b72000a0c5c0070b6e00120c4c0070b6a00120c3c0070b6600120c1c0070b6200120bfc0070b5e00120bcc0070b5a00120b9c0030b5600020b8c0030b5200020adc0030b4e00020abc0030b4a00020a9c0030b4600020a8c0030b4200020a7c0090b3e002a0a6c0090b3a002a0a5c0090b36002a0a2c0090b2e002a0a1c591001104ee2c680088273162c00441338aea0022098c57100110496289800882231444004410b8a1e002207fc435001103a6217800881cb10b400440e18612001206ec30700090366182800481ab0c0400240cd85fe001205bc2fb000902d617c800481670bdc00240b185820002057c2bf000102b615e800081570ad400440a983360012053c197000902960ca8004813f064c00240938322001203dc18d000901e60c5800480ef0624002407582a20002039c14d000101be05b800480db02d4002406b81660012034c0b10009019e057800480cb02b4002406381560012030c0a90009017e052800480bb01e4000405b80ea000202cc06f0009015e0368004808701ac002404180ce0012017c061000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3b2c2c48ecc8d370c7c192827a8d330324063827a8d2f2c740d2817b06011a5658c85d70a1d1a466b187a51ac91a2e221827a823f047c58d4319963a1e7418c41cd963a10540e687a1053919463288c4686d70dac66944b7896e3e3a33cc4b71f1919d61b58cd485bf0b7c63946198c32320a118c22d16e608c2336ce79070639ea333cdb3108636d2332cecb13263b32330cdb3108e36d232fc2ab13e61b1408d465d93e22c6a32dc353019a0d52100c7b304020a74002829a8cb337bc1558dec8caf37046d98db51711195658c80ed16c603aa329c9d5139e0c3c1a945df86b62d2c1ab45c589f213120ecc1d91639144e155888d111e2c7458d850500a20c02262c4cd172e13121cacb2505aa154c2344393931e262c59b438d963203d45a580f086cb2c9416a854308d10bfe57585de85572c8417f82ab112e2c7217fc89b16350be632486c685ef144c59542dd963a1c9c2d042db82d2168a16cc5eb06e50b1e592843f09b611a2161c2a10b8903f638f883d106103e649a89330521032e73c83931cf5002e163865305860b641708d1105ba0e341b2800b05b60bdc17c8cf119be33cc64e82ff01f2327c64e8ce119be31bc63880cb0d162c6207ccc77191603f464f8c9d19c2337c63f8c8101f21aa458d40fd9932321c64b8cad198203f466b436586ca329c1ca810919790e361ca8109071a330466c800b19e5194e3148d3a858f35346a58653058e34f2329c2e11a1a0ebc1de839d8c5234e2170c39d0ca60dac66c82e1071a330a329ccef06d6334c6648ccb19da33845b58cde86d70b8465f8cbd05fe0b8e1648ca285c30b241b28ca885930dac329865505c20b8c32882c88cab0b7c63a46538c323212328c6530ca22c6c62285eb1885194e58e8c4500aa310a328cc4300a63112327cdfb000e37f2325ce35000a38da31ace43064e3912317cf0113e63bfa2a5c54b164a3d845438f628a973d8426f8f62896f12dc7c5854b1f1112de59284b68c5b3e9c15e8fa887233ebc0048fb0871b0d9465683910c320bdc6444365871a18b416f83648c5b186464346299a5e2c843a78d30860b38a4713830505da2c9a145cdb3051636d230ccc7f0c9a32020eaccdf19c21bdc378829c83a3172c34e4079963a074403c81d48c230a74157829a8c1f17443b7460d8e3a1e5a2a3c547153a14ca305c6211009182633385cb0b89181e5928a2117ca288a0e6cb1d0b4207343ca4329965213dc19445478a8e18162a58b248a5f14bc595460396361a0c300c8930d8d17fe1f6829b008e12322fec04d06d917ee3a78b208bf32c845728ae3166d152e556854b165516ee58d86cb0b7617d636b829c8413081c104827a8bdf13542708b348bdb2ca427281a1098d17763518b188bb72d7411745cd84ce058c11845c388160a6c01c80f68b83116422b827a8b7f0dcc1bb8b5313ee2c6a2dec91d12460a72193c327165116ee58d86cb03721b1a2dcc3ed06a916de50e8b24892b261c24a897c8b6b09a414d45b390e621dc58c84110b63024407645af8de61bd459b45ad94b6295c52a8a59053a1bb42d5c6ef166d16a67a28a5d1e8d169e5e389c6843f087c12e8b368b4b1eb459b45a384562d5c11744df89be2ca22d0c7911639167e59484cd1732131a2cec94b1d45166e30e869c8b331f043de8b368b2f1efc3e28b368b272c7428e84ff09ae0db40e880b500f20a6a2c8c7d70faa1636479829089532c8443984a88b1721244228b368b13268c4ce829c89532c843a38669112612a22becb7503ad15de6b48d7e8aeb36cc1368db48ae7261c5df89808243048458d457196421d1c434456f9652112c27b854e8adb2ca422584f90a9d15964c38bc11309158e38587028aab2ca42628ba109910c8e27f83228a9f1314594453f9eea0adc7bb453d8e160a4224ac1bf092914de7a28f4714d629b414e412382462c6a296c9f108c1047658d8b5f0239149674e8eb28a433c2c15a8f0c8a373e5428d451f973614c2284c43f0a550bd628482f48a3b13fc1b844b389663e7a28dc4b31f39146652b8a55166d145e3ba87830edd138e21d84e28a2714cc5c285288a232934593450d8a1a1b32287cb1910e619a434f450d976e1b3a0fec76903fa1d9a285c4f706e5141e33286128a071c4414e44fb89fe0dca27ac549041614ba274c5490a5d138e5958561092112c656984b089b31d1c443879f0f31135e58e84ff08bd13463cf87a3166d12e67a284991e8d12de7c485551f1512d64cf8b3689673e6415c8f9a89631c9c41644a997c221a2253cb1b112619a436344a1963221cc334869c83b7076c58e42ef85de127e46d8b26893b072414e449b8ece2f543b244919656082c248449584b60a7223fcb1910e611fa248c5450a6112361ba8b9306e105a60b487171649122e2968b2a88ff2c644ec86770d390c46188830b04f511f658e818109f20c02212c31b084911be4be82391305119e0c0848888cb1edc3de842888c7235c4be4461930a2f9c4c1445f83aa2c7222dcb2b17de2a9a227cacd165510d63508b188867112c2b08528886327ac4f78b36885f2b942174429931a10a2217c9d113922cda216c3a7075209ea215cb27158e23545328a488853264414e44278d4a2c62212c31504f5105658e879b17a21e521fdc44b164e10fc22d8b25157e0fea205c1270252) (ReplayFast.packedGroup 6 0x2df4267444188821a2a2d8cb19052616c23b0c2cb05891d7e5958549042214ba3aec54901120f3a27ac4f51655084e10a821304f5115622a845304f5077e0ef81e305351d6e04883ce8eaf0b5427583528e9f00cc0d386ac8e8b19ec30946f189b62ca421c83288dd7136c18784ca87973c6c77b83ca8dcf3b4477146e59d4e3b02370cea71d751b7e73f8e948da30c14734469f9caa39a2327ce551cdd18d632786348cb336e46e646519b72374a325c3b11b4518c66c68da28c5b36346d44397872e35fa100c2011ab518a66a08d5a8c3308046aa43c19a8235521d5c3ab0de23b4a1d5c3610dd63af21b0c3610dce3aa21b0c3610dca3a5a1b0c3610cb23a021b0c3050c9639aa182c30506c20eac1e08e1e860b0c1472b43618c320d843708de48c3317dc36f8dce8bef17cc3688dba8be70ec434f8da487630ec43288d8e87630e5c3168d80872f0c443148d6a862308041d88d5685f70a9400983f305f508061d083971a8500b6007800d05420134188802c83f71eac0fd82008b0f27e42fb454b95da17ca29fcaeb119d0ebe575863085672bac49340a38566028a0b6c58702d90b2616483ae85fb0b2466782fd0c32339a1d0c2c90742152c66844b78a7e12da317c62f096d1d0e7a18f528e833d047a9473f9e863d4239ecf411ea11cee7908f328e733c8479847379dde0fa239acec91dbd1cce7638ede8e633b2476e472f9d8e3b72396ce9d1d691cae74f8eb28e5339d474547199cee3a2a38bce771d191c161da8e608607376418147039bb60c0a380cdb11b891bfe6d78dc48dfb36c46e346fb9b0e3662005c00b1aed0ef60058d74875f333c1d042c9875e0b2465243af994232ea1c8cfa107210e767d08fa4857f0afc6af435f857e3572005c2bf00163582170c35f1a890afe37d839d077a0ebc15f82e11a1d1bee1af8d488df30d7c6a343919f460e42259cf97096512de7c284b68cf33e0433c453f9ebe14fa317cf5d0a7d17667ac85d887d33bf41f443d59df60f52290cef90a4218bc78245218a423c42378ceb90dd73a94373ce930dcb39f432cce670c970c1472943b59c4a0ed21d9ce2307650eb671083ac8c6b38741d54305878218d43258e1b060a38aa325c64b1c7118d631a8e46860737ac18143999bd20e621b4cde706d1193e6f1836087831b841e0864f1bc219646f8464f8c9e37fa370cdcb0dbf36dc368cda10d3f362c328cd7d0c5b359c314cd5307630e5c69f43a199ca0bf21cbc6190c520ec41d08d0719c60e5a314c6291a651866666854b994232da16fcc3505bd0fae61982de87230fac1c8862d1f590e461c88fb487d70fac2a5862d1f55152e1c88fb28a7f14fc7b9854b1ed114fe29f8f7c8bb317647b8854b1ecd176629f8f7a87d30fa43178f0887d3148478a43d587aa18bc78343d58a423c4a1e5c3cb0c5e3c0a1e5c5211e1d0ed61da83cb060a38ca1e5c64b1c810ed631a8e4e87670ecc1da83051c610ed63258e3e876718d472643ad875a0ecc1828e2e8767192c71e43ad8c6a392a1d5c3ab075a0c1471643ad8c9638ea1d5c6351c910c0e18183ab0cb237e21d5c64f1c0d0e661f483990cb237da1ccc64f1c090da61ea83690cb237d21b4c64f1c050d861e583610cb237ca1b0c64f1c010d7e1af83b5057e342c1d6435f8c5234da17ec2fd07660eac1cc8d0885fb18a469a42df86d2186416f836105fa0d7c32844518bb200fc58c444588a22c9c2228a051649183e7b585011ed9169677984131de9108e4fb842316350ab64c7898b0b4a10a20aac2ad034a05ec0aa460d963a1e74306407d854a021403e46098f42183a2edc2a50176027403e45cd84ce058c2ed85cc8b5f0a843044563855a158a2d6ca5514ae16bc2d6459b963219bc2cd4507854a141a184c005061110ce2198b2a898b1314594412196321a7c5dd8426823b047409044d989b22c7205cc2af01711b3e3cd8b1c8a6314c459545298a522caa299c533165512262448b268d9b1e5c58e46cb8f322c72364c001116d0ade15b8a9a8d8f287c59246c594922c9a361ca51164d1af65258b2685730ae457046bb800a23c235cca47164d163e5278b26857b0af42c740f181e22c6234ec69d16311ade34f8b188cc70abc33140a18c9a2c5405042c580020b1215ac2b513f911a62348b248d6b0ab40aa4437856a10da359c2b10e891abe152807c81d703ac58c40f581ea2c62076c0ed163103be0778b1881e703cc58c46ad854200b20ebc1d7163911c62388b2488db11b4592446b88d62c92249c493164d123e2478b268a2b0adc28a41d383a62c72038c00300e113362668b28898f131c59444cb89962ca2264c4c916510aee1568702800f001c15d44cf899e2ca2355ca2116491aa65118b248d4b289459246a394362c9208dc11b1635046608c8b1a8a5714ac59546758d9a2c6a309c2a50c2516563688b1a87371b1c58d436b8d9e2c6a171c869164100260048594857f0e6c15f8ce919d6338466f810906d60afc674810919be338467586dd1996333c65c82e3193a0b0464f436b963204bc58d8cc9199e32e41718c9d0d0a327a15fc67506d6332c66482bf06d6332435286750d460b8c65d8ca106d2186416f836105fa19441af8c33169a30d2352c36b199219d458c8cb519721a8c17142bf996632e415f82e28d4732740608c9e8d43))) (q (q (ReplayFast.packedGroup 6 0x26124f0ced91e9a3bac79e83d5086f2474796440d89aa17bc096840d083610da4efcb8d07a5277627f86ea8947128c52e8b2693b71a24343829093ab04645b1811a93a3014418349b7911e20b24d8c0510a39269e4d38b2491cf108c4f888e7163526b659386c317a21af24b3cb1d12ce26ae58e804909fe0dc402c84d69353232c001829a808b011458e49a78d8e2f2c35245b9861e16e24d2c03901dd2616001829c92f3235c364497780a22c6a4b9cb1d03ae2d440ec496b82ba25a6149822892cf01442c947c188221f024b2c16108d11e0e479878292c72c6401c841101e52586208893692af17ec265494f871e2cd24a5c299045121de43b887301d600e458c410b81fe042c59a4045808a2506151830092771d1c3b6447f9632175c23f43d787a60f5c04482cb04f51a1604783d2818303043428b1a8cfb19f43ef45f58daa17d249bc2d509b60d4a04fc229013e08b2498c2d106b504b6095812d166924b6070829a9257136c5928715150e1d9a493ca87061e1322284cb2b0a861422491cb2509b60e5247bcb2b1246116447b85c092472cac2a485310a66083c1f948f787e61d7a46cc1090742230c66448a186a22e5c1ac47fb8a920f3a3a1cae716410fae3a183eb11411d0e59283eb1e7e1d0c47b87fa8e6f0fac3fd45a58b4a1cda1e5c8d90b4a0f2a290c5a50a411be630786f88c6b20a431a43058c1e20a416f83051cdd0eb641483ac8bef183c16f85f71ba50ece41483b28e0b20a4382435f8c1e0d7a170c60f05c1080616f860f04010afe30782be86c30b7c414860f06c23aea368c2df0c1e20a4368464b8c1e0b7c32545f38c1e0b7c2f9461985be183c30c492185be183c2fb8dcc872f183c16f83968623183c16f83108743183c16f83a08213183c16f81088763183c16f83b11b511bee00586fa8c5f0fac31744b787d612da2ecc3eb0bb11cee46c873a8e73236439c43d58b4a0f521f4c5a51de20fa248fc8d91e39247646c8f1e923719bc339829081eb2c64094803701e916ee58d81830bce16ea487c6090ba21e8448740f181e62d24078491989f205f418049158ede243e5e5876883b7074c5be81da920f2ca427f81a70a9d24066d982891b6923fe1c0803906b123ee3208980827f338436e8cde827b04fc09e85ee91ef3d347a785a91e6e3cea478c5cb11df22043b348ed9e8a232c7a348eb85be183c1888577072e1a446a848e9882610144e3437f86aa0df61be837f1669239e13482670bfe23961f682e706ed03be58c80ef16ae03ca2e3c5e30b8e0b0a471cb2909ca067c26545b1963200f420885b091c319b474347bf8f7e358a46fc66d1d0523764178bdb1059234652e84a5164d0ef643980911631002e30783bd11ba353c46d88d1001523761af800a91b7079c69e48d996523c5c2228f188c1f340c0b48d0487d7183c59442df85be11441f548d185c20afa340c6810bd21e4a467c5bd0919122627b8488919729dc53a829c918733840978cde847708ec2c740df88020fe206dc0df01b60f3a45cc04d117122f65678ad90a6509261248237130d22e601886ac916f104c20089c6831f063c0c6839a916b19d40cd839a91672ee435b48b18db21b6c59b464396361b5431e86748a0f190c28348af89be2c92456c2cf058b0ba416248ab81c20f9c14d423b84761ae2454c4dd098d229e58e879d0e361b3a1c4c3890535026604c882a914b1e7414e48a38c9225f2450cf3f0e861fec7a68f4f09723cd479d489f9ac607d46b242fd9b66212c6da42c98d2235441e041098592042417e489b9d06226672c8e6c912f358c3dd8d64912b3d1453b8f4683cf358c0f38d64855b0ab415a8b36911710a42b9846111aa18fc14e48878e1e1eec3b6487f932218fc4c1487d9e523cea43dc84f0539210658e82dd0e4e210243ccd891b2121a658e871b0d96080c41b485b963a1c6c41a82030d9521666d9884f1b69073e41981cf1059215e175897c90ab261c0df897c90830674365483b907621023dac83d0f69214e6708cdf0282051c14d484985760a42420c841166d211e75788459d863b62415c07f0d5d20a670b82d71c31206627b84ce85d70bac162480f8852260a0d6c767035a1db2400cf2d0fff3cf47a647fd87c20a6a3fdc62f0bb212cc33c839d0a360e423fac7150ec91fbe41f829c8fdb36446d347eb8f861d92345c68b1651127658d8649130611bc24e86748fd320fc32088328b93172416147e7841a07e441a47e5965213742cf47e396361b5431f86748fc3152429547df8c8a184a302cb1913ca175c58c862711021a72269c4f109a6133a2abc7270c922b4c41641b38aae18120d7c1b3035e1ada3eecb250e2a2a1c35447d990de15c23e9c0c3018a09ea3e8c9cd13b614623e0c4e5007a0d4a3dac71f10691ece31e86d50da51d463a9875105211ebe3458b1d0eaa131a3d5c1a104f51e6e58c85ad0ee617440904799964a2cdc28c8a7b0d551e5e2b68b1c8f2b1d343a582908f27173c1614791806216c20e3c1bb038e19d22b1c74b0ac51e2e58c86230daa10d23c3c6831632274c31186d510e610d2122c6a9048a16da3c2ca0114060a423c1c8bf0d911dee43785fb05c51de626d868a8eef18f441f8775906e2f4c419420984f608240aa477394b2296c14e457d963a15f422f4763862e03143a7468b898e) (ReplayFast.packedGroup 6 0x279a576cb2514b21a9256ac41115a90b1e59282d5058d1eae0d187aa95d7274c4b64ae18cb218d24c2c29b0072261256ecb2505aa2b7256fc9c703221a7256ec54308e12b6e16a835a95ab00e41ae4259964a29644d34237846e09644d64ad18a860b5421f847084b7151411742398472096c4d64ac98f9e2c6c66588c306212b164c08bed12fd2b0e27384c88cfb2ca421f85810cf9236627f830f06d905560b0815487431f3c1d088d88f9f32740608c9e8f9b220c73845f98a8610fc2848b870a6509d63e687cf052109ce1f6827f06f909be13a826f04e617e2560c16504550e861d08109027e332a55ec2a505211a0647a868092eb13942644971885225c44ba88b48a2314445f3858e957706940d3842c956f1c443034557913a155a558c3691b7a3742525c5211e510e664e9862712d90da648c83688607246437e8dad060637043828dd50e520e6429288830e5e39c42f58e870e7a3a6c52587368c6b246431a4aaf92320e62381c9190e051b4648c83028b232464368425391ea1642126c253049a0c02556c321100313fc2aa472b9cb239cc47087171d361cac757872f1d8617ac76c873d1482200439b48e19ce62382553cae7165521e66e086570cce21e2552c5530451234625188d1053511162228b28929b139c26d860690d325345f88aa490b721a45e0885a9353358c3e18d648a8323444d44205835a08143b642bd8a820af24a6c951129a1a8a552c951129a16da35ccb270d722fc436247d98f8e2c844468bc70fb1126644e872710710e267a28f4714da1262065ce791cf6032c1c44aa3965220645bd856e95431b3c36580530a020db254fc76f153b2ed43b64a9b90d621d459b4a998f3e1e8c2184a97800a0a724d4c4a313512a5621489dd0c821182546cb25058e136c5424a89845e08ac14c80950d392a1605284708e7717a439d448989122c9a53fc3ed09f509ae13582651669026e04d806094f30ddc5a983728b7b39e42de8e7a94ef1e743594a1f8a0a01441b647399632049c50f42bb8e4a0aea233cb270a0a119a379cb190e722ec43c546ed8dda1bcc29b49199bbe0a646ee42bf92320afc5398d58857f0afc6b84a739ac635946a88b811a9d12667a284991e8d29c63518bf10b6d1ba60d8829c8dc71b8c374829c815708a4055822a94df2e0c1134a658c9227e2203c64911690ff61fc840707fa2cd2233cb270ac2119a52fcb2b07e61f8240cc44b10311f2e0d187ca94bb2c64208803d0ca90bee25682fa8cf719ec33f829094a7014420f836c83cb07940f08b3494a318743094a4f92fa2fa44bf4a4d80ca01a402f80b894973abc7a68ec31e7a3b645208436944b199476a49ab8ba226aa25ac997096901563ce87110ed9014e02a8053163527a6048822893bb10a414e88d5130d26ae0ce891492571dcc48ec71f0d791ce639c8b188e772c7444e82dc8e73188c36a85dc8e0336cc1428db48dfb1c0437e8db31b6a36ac5c48d9c838b1adc0e2869c86ff17bc1bf46c7964a146459b8ab50d8d137e26f8b248b4b169439d43e987d21cea1d6c3e90e710da61b483ac86bf0d7c6b84919857e35ca39dc91d0e750ed648e8f2e87670ecc41483b51cc522e61d98e5e91070ecc72e43d59dda0f520dec45103790a6614c88831631164e4d58592915b005451246c991a61b223eec9dd16511d6e2a9875a8e93139449546818e921a022ddc17f0b751f2e05e88b88f5f069448c443d887a22b23cbc7470bf61e5a3bcc4db0fb91d3e3d78b288dd71bac594474586361d3a33ecb29062e1de217dc00d05f5113618f844c88a7114c4f443578bd20d5a257c93d0cf91266257849883b7076c58e46398f96185c31c86128e131f34384874b057518de3e786370c2e1d12378c6f1165118ae04a8b130c550d2e04a834a919b0b5c58988cc8f7f1efc6b246298df218a230fc7cb0c3d292659585c10a55291e2258b26948b2ca42128a4389b6131a226c44d0589290677583d4947f0fd41488225130d28d6497864508c128b602786ac945713b415e4a29963200cc0794a2588aa0b12511c5d708a20d4a386c70d057528865938a5911aa1af226fc46b08e205a426f8766888f111c224827a8c3f187c4fa42c1883e0fe2060c0c105822c622f5c5a50e71047e2d48b2680ab01542f58b1c80c32c6c08f8b530245017e02f80610459287e58c808b0719247e76a8521923e3b9c290406b8f0a181a034c06900de08b2032c06500d608b250ecb19086a2ec42ee48a58f42229250dc4f9164d28661f1810a942f1f5c3ea8290840b081414e4a159d960f9c7664a0b8042007c6708cdf10a604d458c813f1635282625c8537164d1b263c288bb0d911b9e37383ca8b1b23d42c64a0595d22c82338c6710c361f2c4fa40f181e22c6206cc0d9053527f676588ab1d9927ee6ce86671b4e36f2477c5d711dd236658c8cb511b1200648e88008b6b099c2da440d86fa10323c8cb1908022c64062879093f322d40e7849c93ef24e449e829093eb24f4323861293e736cc6da866110a22cda4f4c3a306170b2c18582c493cf00cc1a946579b86195c6ce8da693c71dcc2c7450d8a1a2c6a161c5cb058516be17e88590539127e58c89d90bae1ada1abc7490b5d0bb6176849e86ab0d5c5c68354930b136c2dc44ad817602f413d4499893212b4593829b14d6)) (q (ReplayFast.packedGroup 6 0x2efe101829c8ea72c7444687530bd20b72424c751109120de5e08836977b068457d4bbb8f0a1e0c1484bb9959a2b642744bb58d320b025d9c7730f0a163a5c5cb110e5a2e2a5d8c21508652ebe46089788e730304341873916352aa63e387ef10090e760d98aa90a550e461ce8390975b1c7436248479ce217ac74388471711190e58d89f10c8527ee41d8acb10651ea64fd8b4e8f4f1e9c3d48b36974b1f845d284e897572e942954ba9861a0b025d1c10907812dd67388b679d0e2c3a59eceb70dc113a61cf84e89677296c24a4b0d8a9202441164b018ab22cea528c04700e118d66c48d910c5a2dd213ecd890be62b84583863484e709cc13e837c8cdf19bc52847039b6636d41458b0083f707ec6b145419e8a15047a342c5874e0b1217dc013002a0bea364c15702e21b221d9c70307651b4636883b28e0b1c0c38244b38da21c121cec4b307391cb6586872c96232c347584b0f961a3aba1afc35f16210afe15f8b10955f375c55744df9ade2c3a206c4e1081911ae23584de965f2d9c5954aad965e2c62138cb3d165509be138826e8bf317e45954977884627c44bb837090d321a4592481990322ca2456caad16511c3600888ac89db280c386440389da100a59fc0bd167d14462888b268fb31f6459041bd82d206f23d7c7af16392e863ea8a030e4a158a0b5c16902d50d2602983488687014c1a140d980de0362223c44716cd2e7e3eb8647111a12c25b4cdd51ba22abc5b44b9b8e4a26da2e4c5e50b912e0604285da90a7338466f8b8110a520a64148f46936f19244db4b998a8a14aa5a5ced91d6e3b0a534c88f1169248604b8b4a8c6b248431a4a63958e0ae22d5cf451e8e29a47a385370dda298c2d54b939d6e3afa5c8c64d08c11aee21487730d760a725c6c18d0b41278675b89e08bef05a411445959636060c2ca43698bee0da25b3c54307e62c2a361ced916cd190e58d8649164e2b4c3218675116a1dcc28886c30e3e23542fa4b8b8e5e3b0c2f58ed914822e2679a8b27164a3c8c2d48b428fff1cf43ff4b878aee18b2599c18716650e6655f83988d77235446386ba908f2c344238a4096273a145894b858cce36f25b7c3ed06b904de670813719bd11ae592847116de11aa5c1c7770f6a0a7232cc6590c692e0600286e28b7716ec14e47c9876a3cf232ccb610cb11c363e4870c96733944732866d1671298653088b096ef39b45b84b7596aa15d46de4b479baa2aba468cf4511a23d1a201c57b08062d1a12dc16704b52dce6b68b0e92630dec49841fb83f635925b8ce83162505260a4867496db02441ec4b6b841e084413d4b6991060da41d545078fae141a389c71f14b61c4c41ec83d0d652d9e5208b4293c31cf476189e096cb08ac5b6822c96c715dc6c94b618aee18c25afce5b1cd92d7675f8b5b9d062c4c75548df91be2c4a5accaff000a16ba5aacd93160927864f0873696a700140ea4b059b3a27ec6d38b0496a33afc48f4b4f9ba20da25a6c5771b26369a5a5c0810d5d2d266598b191636332409f864a86eb0bb41ba4b47852a0af244dc89b16252d16592854502ce13ac223846896871cf421b87ff8ffe1cda465cf4511963d1a5a0c79d0e221daa386c7250e191d1602580bd0e892cfe019802c882f0a5c20b82bc92cb2c942a289648dbf063414845918b2219b436f4b3d8ab62cee29d853096731a7c36f4b3382f210a431f852c86a710141a949d593aa2c6a598cb2b073e17e2421cdb3108636d2535cb2711aa29aa597c5d10dae0482236c46d1649073618c8b1d053a179c0e64a6b94d61b122b9c8d50ae52cb62fa812091f7264447d4a518fae2942591c63b08c10f1e1dc83c716152c5e6a78b171639226e7328e510cda226a528c64714a12c7e14c82e2962f1864348857691bf399472d8e6d11bd141e30e850695db2c944638aec962b17a41484aff9b660a146da45958bea16ec2f38bbf0b292bf638f829c95f7057435a47e196560e7c3f04919855e0a72414ca6314d22cda3e7ca6b05391cae420829c8cf319245698a4e8a3719e428d460f93a624a41e5c66b13e2271a1d5cafd15fe1caa16fcafd0f9e2bec48c83cb10520b7c30783ab1dc50c0e57e8aff06050fae57f83ea91d72bec3e788ea8e6f2bfc39b46df95fa1b7a182cafb0f9e246418245f78f9e2bec2fb472d95fa1cb2292cafd0a4908063e7820086c32bf43e78afb12320d822c8c7cf15f61642325c7cf15f6192a2f9c7cf15f617ca30cc7cf0c3124863e78afb12410e5e3e78afb072d0c463e7831082131f3c084457795f615da1d8cafb0f9e0ec237dcafb0df5002e57d800b1b0e366a259caff0965146e57f851a96272bf474c4b1195f63612587cafb1b052c3657e8e9a96172cac2998b870a552c26593871d14b614423f7c83d0fdd057e0af86b4960f15d46ce48cb91a20abc4654b059b7e36243184b0395f61f3c30c857711b60e5a580c281166919463288368954b058455240d981c202a414d405780da015c06c435189d60d4257fcf9115b23e4a57ece8f127e3a42144cdad0cad0a16144828505352bee6bc87db1af52be659484e50d152bde5958543073e14aa3edcb210fb52bd65958581073e1422236c47116e611b2525ced514952bce01d838106a92bc601d85b895df10dc79e4ad18312060c3b98a6b164a136c56849e78822) (ReplayFast.packedGroup 6 0x10fc27f8b8f099d017602e83ba8437112c58040fb8592236c5b9405d95d20172058cf550bb102b60bb809d83da076a02ec30f00b902064e98b2501f2172c0e2869d0ee625144d3405d80ba332c08486f9057e002c27f89751a7a0b246cb86fd163630141cc8051015a02c42258459078a3b844948eb7068219dc4398b25164e11145738f7f15a6189c1c18381066613240d385fb0b82084410d8d9d0b6a02742db879b15a6108c54a82b107da248404080fb01720f0a3cdc8d905da23ec49586ba8c4f2c9c56989290cee21cc59282d712ee303c2b288fb15c62b943cd89a712a5188e5d0866f052116de2e881210362245210dcdab10f2399433683371ca21c143948dc9168e086a27dc79b0b5a188c50e439980ba332c08484ff015a112c5938b1b016211643a285c100a20f141a08211170225d469e82c91b3a1be415f8d971b5621e400586fd1b922d1c1d98ad3095a3b8475b866d088a2b9c7bf8e65180a1ca410d8977129a13ea10dce651eaa24a4332867710e619b45938f23164a0b5c27f833707020ccc7288aff0992220c7388e870e5a1cbc2f58b8914823b647618b110f6239645a78dbd1b4e36446c48abf0e2a0e6431387c7100a1dec4d385b7131e262c10d889114aa2a0459b43c5976a0f121a0c66d00ba2c6c05680b108b2112c6658ae71efe13fc58c8cb511861d142e082a504222e0475b8a4d1dc219946ce8dc91e46042437c82bf0016399455b89cf1ca23d544ba8d3d059223ac6cb8d9316aa1bf46d58657169e12cc5a38e590e5222e41a04ab79cca3b845938b25174224a43328d9d1e46042437c82bf00163d544ba8d3d059223ac6cb8d9316aa1bf46d58657169e2d1c1d988b90e5239c4743872d0e5e17ac5c48a411db23b0c58887b11cb2394419b858d12ee169a526c405176902b618784ff15ce017458d8051099e0ccc0568211079125c62cc8768906320bc4188bde87572d3c2ce83aa815b13ec0568c00929b0bb40568a4f04f61934250c21100f902be34486871775017657484ff15ce017458c84a1129a25c4057843f06420ea46004971887e13fc3078327171e133a4a6c545087e19a44398ae90a561474447820c91c307f42e5878491132c943888a5b0d5512861878ae900ba13fc57384a090d3192421488d515a62622250c9f112522c644e98b250cd221cc55682d7111e192428384a1089608341e444a1964e2ffc2308ba115a610a423187110522172c250895110d2269c2228c0690ff1c442fa434191c21ec45c5420d828217ec2a741418fb60b8a083cad3164a2e84324888f149e118c176867b14a6033632488b515a62c9443f8106816702cc06683728117022c52641078ee62adc24e405d80ba10fc592844b164e116408380b10fa611142c083210d060b5c27f84050ec617042168211010a1abc5d483f90c9a108c494852d1666263c4478ad3181619d445a8a4f093a303c3b982b10e221c7c19a89a70c0e0fb42888ab914f6050413188b101e5017634189f10c92223c6058929020e160402e41f983f2083441743318c8a25f202ec30f09fe13142fd805c820f24a41878341087e2c942258b27174e111416b84ff166627c444484ff06822e9c4ba8ae515c627c42258b27166610fc59284450d060b5c1528085111e2e843248ad30a5a11bc605846312fa263c3ca829105da303c1b6833506622534324888f032a064409386d30176041c60980f3122a30642fa494d938e171c4a48c149113170415081a7009e1d142648333181e30744f88b250d0628d43228889149e22d44b88773129930765d0864915a6306e2318290929b1c444a64c198f7222c2444c98b15ca2b8c592888910c614642578c1792a2269a60ac773134d302e0298051073525d60cf897486830c3c27f83410bf62ba42a7451d841e084434d434198161a0c4f88ae900bb13fc2678345171e0ccc1a0864909ce153c0cf888f15ce0b5c28e84fb05da02b42b2897d18022b4c56c8211010a2c9c17b8531160201740d98c1317fa25c4083841b084203dc14785ee98270a6443980ec98230a6432a4c0f85da0dca1e4c3c9077614aa606c2991229302e02880530d0627c40934c09939e16344e3441789c2105a164c62916e60b2426f4127911e0be2075c29901d5026e58d81270135301e54384ce97f3099c5fc4c058166033453c4c038bf6153a600c4ff120e2fec2a74bff963219dc4398787155a1dca5fecb25030e062c38882050d452fee0d2827a97f305942d14763809e1d8a5fbc43f099d2fd60f481ef05352fce6de8aae97df212c54b828497372b4c5cd4bed91062dd25f4c85105712f9e36e80f697b70e845ed4be580d20a6a2e9c5d30d6d14062808b2897c72c6465a8ac897c33a1c3964b4999662c6458d8cc9169204fc5eecae10cce09f2325c27d0c96199c5704bdb8c522dca39dc73b16392dde464891684772c745938727108220b441a81bb047507ee42c890103f516f606582af0b791f9e32489828f6339943368b76863b10a43d88392858b0c74162423b8b1e08ec3f3829c97b31eb428c44dd89ba059c2a9847297ab16bc5e9c00315fd2f3e32689d497931c0c5704bc58ca2199a436c7ab098d21863a888610b3516560bf859485fb0bf40ea443590da10d211ec0bf058108ce11e8232978722e473841c9839214325e0c2150bb5)))) (q (q (ReplayFast.packedGroup 6 0x856027892915ce2cac035844b164e10fc5928445175e115c57484ff139e23242d38977067e0e0c26489170732173c55e420d80a21972035c30f15d213fc03584db099d045615186968013157c210800882030b8415f800b02120b246cb86fd09663c8c3328eb71dc236246c88dad0cae2d1c44187190a4a1cbc2f58b8914823b647618e6516e901ae1878ae9120e01ac5738b2b09fe153c0d283f280d70c3c571810115ca083458c8bc7042a2c944e984fb09fe2ba4601854f033e16dc5c5811516362b9c17b8ad9009e274c0288b25125213fc337806b084626ec1b682ed171e28045d7406b964a24a454a85a70e2207f40c8806a841b2b9c57481151636040427f854f034a241c2678051178e017415b842312ee0db41768b2b05ee2b6419c85490122297c1ec820d13260aac16242b795d22b9c02e8b2b05ee2b6427f854f034a241c1a982eb056d0d4e5b58a5e858b2f3c562410180ba2ba45738115163621cc58c84ff16560bdc56c8299099e04044bb80910589040658c84ff0a9e069402882b705da0bac60084ad06da0214250810107190d3e1a6834f0ca90b1619c833d0ca90ade49489871326104410fc54916d90856187805d164e11345738ae909fe241c2a781a516562dac52f4115964a24a45738bc715d2017427f89f1061e300c5c589070a9e08540cf8b271666087c17b8ad9058a0d4c5748ae7165604543ed852b0a9104565e38ae909fe0c3c10a8b27164a300c08a8bf107ee21744358ae9125227c4187890709fe2e2c5738b2b178e2b94571805d0c9219e42968c0b05d628e46078a31131e262c1c98c0116d626dc1c182b717021ee42cc849c87ef0b8c4474115978e2ba427f830f18060fdc57484ff125227c41878215164e2e2c5738b2b178e017442e811487ef0b8c4474353963221cc556850311c2277208ac4ff0a9e06944838649019a19e460582ed05d60db46008b6b095a045403e421f96560e745b5821e858b0a9432288571801087e1758678842b013c57484ff125227c41878b8b18062b9c5958bc71546223c32482f715b211bc4be821515d22b9c18782f715b22c9402e844d13e224a45738b2b15d213fc6018b8b0a9e1c3460089f90c92014405d897d09420bb408a836c842b2c6455b88730c1e172c1718225142d041e14c894480ff1e843b5404f809e2b9c595404f86422ba427f8ae315ca2f1c4e189b9138201fc222844b087e11645938b25020e2aec1fb842d124e0a8402786ad175e11443b18b1910e613ec2cd853d0c0d041e03f843f164a112c5938445138226e44de89c3178e2b94571832115d213fc10a807f087e2c942258b2708b2115c4e089bd178e2b94571832115d2017427f810709ce2f2c4938a8314f6067c2fd8353149a11440a4410780fe116422b832115d229344e0807f088a112c593843f137a0c8427f8b1b020d085658c887309f625d416284e7124e2a0c53d85fb16322c9c592887309f60c8402e84ff175e087c5b48b27042a2b4c48e421f963221cc59285b7164e13ec58d86f3043e0ffa162c43f164a1114303871109fe0c8421f8b2512ea112c5938445175e041c58d8b690429087e58c887314460d6c287891507061b6445886bb07262acc56382030571085658c88730cde2b4c5d487950b6e27720a4cb1b111e192433a852d131e262c10f813d95361dba03fc32115d22b9c5e389bd138213fc5c5807f18062c64439854f0cfa2c945ae813d1576241c5b5852b0a9104f627f83211806153c0cf8b190cfa2c9455d805d00020b141758b27027a017419084ff0a9e2aec1628b2705d619e209ecb1b083e2e3a03fc32115d22f1c4e189bd138213fc2a7807f06422aec474823c81e7263c4b8407f86422ba427f854f00fe2c9458d8abb120e2b9c4de805d01e604e65b58b9881e70c8416282eb164e19e203fcb1b06422ba427f854f137a2b9c03f8abb064201740d287d3176101fe27f89c313822ba41908c031716153c0cf8ae7157626f44fc8b0b00ba1c3459384cf08ba2c6c20281b3178e0fe420c841d17be01fc27f8ae9099e135458581391636017414c887310ba0bdc29d8ad9166a293c60084a1010a19340a4838c80ff2ec460082a5042a2b4c3c285290b8e156c44582b117fa07f446484510b9622841f6813d00fe03ca5efcae9064213fc2a78abb1382300c5c58ae7137a27e4585805d0e1a2c9c267845d1636041a5d8c2f715b2293e1758a4f0c9127e658d819f178e2b945718ae715d2223c3248675116a0bdc56c898313f212744c7885f0e221db43dc821e97532b4c47d4b8f90e62b4c31188fb0b9607f435d838313612e2e27384ce96d30bb45294b5d963213fc2db819f0a9d2cb61c183708ae710a42b9829c95db285c4db4ab7963219a443981fd156d1c963348cb48e1b1c345d883988e131c943844503964a1dcc3548aed0a052c064788290956f2c644398b2c811716d4045829a840f17bc2654155840e0552540c1ed053529be44b89a913b92876024837092e3262c21485d512e107a60f48b34929b14845ae8ed4928b29bc4a5492b966a09ac147822c91b31c145b4405d80ba2b9c595479b978e1dea3c4c7d3080a0fe223ec2a308f9187e343861e8c4f17ec2aa43c58d061f1c447877a8733069c5fd405d861e2ba402e4341830a1e241804283850e0a0c14d405d80ba) (q (ReplayFast.packedGroup 6 0xa0411648a1812a024423f422985320ef411442e594f20dc4023804d05360b9413d485d87da26c204dc2a3013517be59282d51519024e1f285ee80ef01dc04981da90af27c4231485396321044019865490770a64116482b85360fb41738a7880df023c0378b649053139400c801b15e10e161c2826a901f0a4c4f44175963a077c14d817712e5019e033806e82031a6c080414982ea05223f3c4ff061e238a3b8c0971055075e0eb81850afa0a3644788dc845f0a3411747238e46212238cca0515ce2c2a386cb1d09fe014408a436f972a0dba356c9df07a101be03789df0d5903ee37c8b1d1aa2356407d46f39b2236b443c46ad80de019c1e8467d8f4a07b458e467985aa0f621d8c3a10df235645b98d9307622e141b4465d8bae2a0c3b84653880208f2328c54915d22b9c298443b9656151421d852a89e713cc26446358be62f12312c8291e89188e042842e8c3f2bf441c45db9636332c46186188b8f18ec309413d89a21d1c09e8a9b153904f63a384d1027916de00683f301121aba2cec9f10fcd166e6b18d650d222c7444f8a808aef07d43b4453d963202441498a5c8a7732d458c8b1b1996230c13e436987421be46ac8b73078215dc31a8d890be60da458386508a1f2c6c56c864902e1140e2ea8914893b1c044294469839e203a22ecbf901150de61768378885f059c4b444178e060e1407c40619636102c14d809700c10fee542846887ef09ec5b584ad124102d61b880b506d90d06155834087572e84593438d817a1ab204ec17501390d4e4f8817085e3149439742c59e6a120c79b42b78af2105a0b6c013002e05b2145c405085a08f210ac37b07020852139cb6b14bd06464ad8959134d05c645a849c82db1164600416b8b6a0e2c1354149833e077c0ee41018f9609ea07ccdb31b6a0a2c57f82810716253a066c89713520a72040c86f0e2a1db2035cb250e22296c303405d926a24cc3ca80f917d62c9458c88730b6e172c04089430d39013e187804f15ce2cac035843f164a2ba427f80cd124e067c22b8399054a17ec0d38bcb14f6112c5938ba108b211145e38ae515c601745b58101137626d40a482a5164e2b4c4948b25174209cc58c88730b6e13ec54a871f0d7a235c1488adf12ba0ada0a4cad312522c6c0a486490322306a080c04f15ce2cac035843f164a2ba427f80cd124e29ec2258b2715a62b945718101157e1f1c3cd8885072605ac4f58431107605c20b5cae515c622141c98ad31252169c23089c9085e20340b84101809e2b9c595806b08ae10fc5928ae909fe033449381a716d6067c69e82e1057e002c6e48a830cda0e642fd8e5114f6112c5938ad31252199475b8f2308b23d547bf8bc715ca2b8c7708d891b2a1bf425982c5084627c44f589771636332c73289f307060dec02881090e520db416482ed05de364447d82f11b5a195c0b68b4711060fcc2a488f7011239c4743872d0e5e17ac5c48a411db23b0c58887b11cb22d3c6de8da71b3a090c5e0822d04562c6414c816b0b6e0402162c04f15ce2cac035843f164a2ba427f8927033e115c0d38b6b073217ec5e58a7b09ce24a42258b2708b22f1c5728ae300ba169c4e98653163211440a48272856f257c4d341718a320ae2080c2b10d7503365718ae5178e01ac2228ae7165610fc2258b27125213fc5748975020226ec4da81710b820a9415b845716d6033422c805d04e50ade5698b2517422c6443984fb0c0e1c4454a85d10b6e1a743a68795147e088c60b427392522c9c04283f30a920bec208864d07b2264c2304171819a2b4c5928ba105421d141a98b1902e2088c1128873147e222447d84fb13ba269c2e889510d3908561418272820313fc574897512522b9c595806b087e2c942258b27088a2ebc080886f0e2a2afc30f83fb0c0e1e540d6838c8203013c5738b2b00d610fc592844b164e2e8410a8e51125211145d784ff15d225d469e866d08ae3d547bf8bc7058a0adc4e989af1632033459f85c116d6372415287950522040449486491666171c23089490a05040666581010b3a2e4417d42b789fe2ba402782c509922b9c595806b087e2c942258b27125211145d7845908ae01742d3842313e225dc58d833900a20db417683530b822dac15b83f3164e2b4c04284ad00fa19342a483d913262b1215bc06b15ce2cac2258b27087e2c9449483530b820a943ca84ff15d225d45e38b1910e60ada1c6c2050c4a2aa21a9c2a10e8a188c58c42c589fe013c57489751a7a0b8415f800b1b12365437e8ae7165601ac21f8b2508962c9c5d082151ca224a433285a91e463cd422c8457088a3d547bf8bc71dc201740d384bb07322dac6e484b3058a274c20989af163232d447f835b07420dec1648aff1b2236b432b8b471106033425683f3010a3adc2ed807d1b3a19346d384611b7a0eaa162c04f15ce2cac035843f164a112c5938ba1042a394427f8ae912ea34f417082bf001636246ca86fd1b9212cc22b81a716d60e642fd8929088a2ebc33686651d6e3c8c22c8f551efe2f1c77085a71cca108c4f889770e522c6c665838106f601440848aff06da0b241768d911b5a195c5a3888307e6152447b80891ce23a1c396872f0bd62e245208ed91d862c443d88e59169e36f46d38d9d04862f041168b1905320ada066cb1b111e033215bc5b7171d) (ReplayFast.packedGroup 6 0x223c32481ce950f2c740288b1d02fa14141804331927a0cc2515cb2b0ac2147a2a8c551145525765848b1c83ef0a442c6895c83cb3b2c1ef8ecc80d301a40478067017107060e081e5166a07dc1794a858a960d221acc37b06b127b6048854903b11aae73280cb0e5119d658d86db13da19d2352c6a5179a1aaa540c4ff124d29be2e08a6d95ce2caa52ec8930b29294e4718ecc949f1e54477ca830e2a23ba526ca0b112e2d4c2cd41ef83de2cd20b2c16508e51d5e208803d0ead290e2eb8766947f290c5944a398e3e05c2518c30f0e8e2c7427f8c02944717ec2a7436582d20d9250cc4e5061e2bca4fcc71511452006187880093e71bf4259435985a20d624f4cbd70ec927966648745196511f658e81a7009611f241ac02100460c3c1f682e709ee29e20ddc835037620b24cacf35090e3cda3c9cb2909b62fda366c1510b1a1e4a2f2cb1d0f421794366498791aa26544c349df963a179c3d08414907b29b45d6470f8e1e20f24c4c641132226224e4cb290d36153a4dac20b0b45215e3248ad310ad26be58d864913e2223c34186749233225c48c859a93431a84001836a92f3139c2cf497595b22b3c28f495d93ee1f9a11dcad30475256e22c842c82bf09ec220815e8cb7139401e865a92872ca41908aa291cb239414d47379d563b1439a85eb0e7a250c39b492f8a42249659e8ed6920f160419087228f271d343c948e996562eac29748d98726238c35648498f0a2122469c9e50bae2a0c5bb48b1884a25a2451c7950ecd1ba64468570824304840e286e8913f2ca4192890690f3013c5944837957615b2391c39f0ca5072e5cc8b2a837f072c0df882e8d4f175c43986a686bf0d7c6b182bf05c234f45bf8d648c6b0e0c4924567964e2b5c2b3432b963200fc19543698c6a0da21d8c1530e450a2e186828a872f0e5c1d84817872e22c209cc13916551ff66008b28886b10d458c447d88fa2c7204dc09b163516de10885b68fcf2804470422990de08a20b6c16d1651045608a8b1c813b027458e421b84362caa093c12716351f2e4ba8b2889d313a459547c3974a2caa39cc6770e711dc62808a8e8a3f2cac28f85288eb70e944ae46d9864e256a34cc0bb0ee11a163f38b28888720dc41a41558886055233fc84f17dd19be19287ca8cbf24bc337436b86d63b2a32bc01d0032166a30ac023003e166a21ac6d90869171e3b9829d11aa26b21cacb2502ce0e52275c6150b8d0e5627583948c032ca42a78b7b099d151e56c854687ab0f5476a8ed70cca3a8c37045c390e601722bbc8a508290b2637c8b29059203ec4748d3d1ab2353c27f897481270f7c049454d95a6228a293c2b10d4113ee38882f2889b2acc55c8b3687c71dcc35543d989f62c621e1cb2b16d61f82143c189050d0eae3e1876886df0b5c1e7436b9d9a28543fe4287963617d414e863f06d5096658d85e90cfe18020f8c2d50eb5078603485c283b30b2c1e741c3864213fc52941358bae04d20e0c1e103e20bca0c8c54d07c61a1209ac1e30aed0496165844c823713941aa402f83b200bc180410b96f2074a060c0c10cee16c2074c50500a20dbc50f4097873604bc369406d90e61d1c487405d8e8e015202bcccb1ac6359444f889713521a440f8897900ae01745908ae7165501762aa8b251196132419f8e511e462ca42708339066613145058a151aa2042437c82bf001625d469e82c91b2e1bf47aa897108963cd475b805d05460aa46ce8b211b9236ac43c8a1907b20fcc1cf85270e8a3b847bf8cb316062d5446c804f1d45017659282af053a112c5938a5908962c9c22288d515a61af40c280510601015e4bc8b29034e2c840368057012e17045534057965225d46b18979038607040d381a500da042c2fd805715ce2c8202bcb2b12d22ca459585c101062c944d48897055e0a7422b83f3088a3724590854907ee23dc10885b716322b64060869910e60eac40b8ccb02121be415f8d3d0592365c3488d51141632cc5818d931b5a195c5958ad90a92020c5928b291352225c157829d164e2b447bf8f351ac635940f88f5500ae2c9c46986bd1042013c35683e71589015e02b8b05104a288202bcb1910e6152404182a51ac6359433e82910b96017402b813502421ab202ecee1163221cc56c854901063c8c4d482af0a6e225c14e8d63024a332c08486f9057e002c69e82c91b2e1bf408d865f01d2050c02e8287026202e202ecb35081e26bc16b833704b2394402e8a1507863a8c4d0405d8d5a01740c8895f15bd26be3ae805d14dd205e1718b2711aa288440b8ac507ce263435649a19d6e2362085c44b16562b9c590406d9652358c0e081c312f235940f8868b09c20ce419989a100da018c1f1810b0842046a4d0c1a5034e26841f983d893432c845738b2a93272b9c59543d98a92023c1ec49799ac6359433e83ec92e32ca40d28459098925a659484db087e1a2a4aec0871781256e176836c92b3136c56d4951899e253e5748b2092930fb410a8945811e2d924a1cf4d1e7a10dc520892197263b6a457ca87115d247659484e7098d23ee0d98aab161523a63488b728eab1d5459043ab887e112c1d58b24844f01dc11380a700f6076a471c99913422cda470c8bf12f10bf632582fd15c10d8627b82e906d90b7e1b086e705be22d63328ea291630ec45a74281851e))) (q (q (ReplayFast.packedGroup 6 0x302a243c30f16510d865ee8b29147628dc501878513ee0a944be842306c20db41cc84870a250e165028384871f0fcc29a438593fe2cac2b084450416147a0b5c16b071e16d20b5c38502d52fae2148ac48bfb1a6c2fe827a93370ae44cf899b053914d62b0820b0a692f7e1e08b6097bb13dc5944b3d90961aca53bcd9d16c121b64368b28925b2234416486d89ca21b2486c71114ed1ede4c583930b161edc35943fb95ba0fec49646d19b4e2fca189cb2b04162ca43ad85c10bda297a066c0cd163a1f62066cb29061e04047288b3d16562ba423d896909fe34f459282e10e2a2a0c3688109199603345948b3d16562ba423d8d3d0da204246648745159a0c3c27f81011ca225a45928a830e2a21bc0b6875b04f6170447d82e9180629c44868766819b1f641e28d510ada13146ac8b27088a2dcc3bb8313019904260848b7309be29cc5d146d1820239445748b29061e2cf45958969164a11ec437871502a234f417088eb178e37245ce8b070dfa1f643688d51041615245158b47164e0a245698ba113ee2f745948b2b0e8a1d6c5668a4897bb33241a98ba3112e2d8a5edcd3d17452f5e1648b08979f34f43488bda83cf18a45b1869103ce34f2254c6fb09512c1e4758b9d0dfa2ebc583472b89ee1caa100c2c904012c3e7448b0e96233a24588472d9d121cb245cce8716211c5e45c8716979b22e47394bcb91061c5a5e2c8831ce52abe6df8aae969f36fc5a74bc19b56370a1afc35f1b292ec61af8d9680170d7c00542bf857e36525cec2bf1b2d23ae15f800a8c5b23ac316463191d618c2314c8eb1b250e861d086288df30e8437c4109821218a24f6c4e70a02133a02bc057163510e621c8b28847708ec59349e993da2ca2459c8b3165122c621189e8906f2e7441b439791622ca21b4c39706d10ec60b983b082b306940ac4b7996f22c7211ec30d04792bee0d08afa90032004594483d907a2c9a366c1530d9917762ee8b188917122c59542cd80220b32198c9f106612eb61a383ce9223244c48887668fcf23cc49c87e6967b2b9c59047258e4a332a4fcc86f13f112a637e84a8960f2d1c36844a9960e1b42164c1090df104060808dc9096612a40058bad167a1bf46ca8d8905922b9c59042c997622cac594830f1642223c3e3886f140a0b2408483a1199232d433482e316ee28c25d8cccb02122ec207dcccb02121f6407d4bb18fb203ea254c2bf06be0b8437c8d511a9e34f408483a1199632d4254868516552ebe6ce8667156d177e16985de975b002c6cb86fc93e7102c07b41018202372425986f9057e002c37e8d971b2a03ec6c487d8820327cc0848cc90022003c0068101165127ce0848cc9167e2ca469e82e1057e002c008800d07322c246e48d9713e52eae1af8d890016365437e4b3d9b3a002c37f86fd0cce36246ca45f3966615ca23ac5f317b910e6592843912a211d423649ed89ca2cf22dbc0130b6d11ae2eb846a815f276c46b80ae921724540cc841491fb23f448585a692d727b413d496581221524107896a889311244b249e785aa279a311c015001a2dac3114037901e0a4c0b1829b081600da054c0a90b4529a60258300944b1b94512415f8f56057a35ac4250d1519ee34584cf0e9e1404420416f963619ec534415982b205bc22c86b4974b27c42d34b99807e00f43b34b6d96da2caa046cb19095a102c0468a28972319244f8897c971f2f1c17149259d461b944924b85888a13125c0cb190bae07123bbc7c7111e1dda5bfc5fb09912c4e7a28f4714ea128c41441e783ce2c724f1c9e3164d14d62a48a05089614d234fcb131cca1a7a5bdc091013d08f6202823c968b2b84282c65713522d620f8c41103e1119e5aa8b6a83032c74028850503010ba659382e908cd2b2e58d89f105f10b365928015059a2d12297cb2b0c8212d45628ad9159610c42b2893f0a5e15224f4c64912fd1dae4f4876a96f3014426b4afb88b22bea459c4410fc9177645985dc96ef1d6c2e04acd89fe25c41f9415182ae054454185cf1145065e56c8acd0a3d06560cb819508291fd627384db09ca2c9444087f48217042c1804b7596520c3c5514a2b96562ba41058a2b08962ca25b6c44b14552da6732866d0e512d760b189b496ab10444f64b53870e0e1201bc03701ed2cf63d584c88f6722743d94b1790e62c82584cb1d1a9e1a4455f4b078de62d1a582c8af0651122e2978ba709151a16594847b174e1a12581cb170c6121fe4e981208d2b2c64521887f0d292b0e5618b288a4f149c1b54afd8b962452529ca531d951d761d2875c8e2f1c5c7328e7095e71c845764af180a213fc1b64adf965213fc4e443c187420f0256dcad905ed2ab656c8aac83032c740c0894095af2e6c4fb48c5964a231452c86a495a32b4c5474abf9ab22dca352c6a516492af6222844b135929c65388b2495772c844498570956f36ac6e04935826e2d6248cc46f096a0a7217ccb1b113a0be2414c9a91231141e49a850688f72ca427f830f0f950c26222818508f61af211cc785144108de59388d5047208dc18443db87b60b441e645cd8b9a139441489310535287e1748a1e955b061412a89b68e572c9c28084ff0d8a2c7446a87510e552aa6121822c86a72c6c447864906a52a7632489f108dd2a6e4f8854c951f0a743f7864110712a3645d829c839f) (ReplayFast.packedGroup 6 0x2084411897c843b174c10e8b2b155627fc567845a843b08745948317146e13fc26283ff073e115c5da8b1b111d0ace3ca8b00843b0acc23d821c85672b9c595421d95ce3dfc4328ae315ca174c2f08ea30f1a136459385a91e6a2ca42e28d51055621c40298d3d13561c545d1880109ae13fc5408f23098a0d0404088f10c12111410e87c5069217c42c382b315261dc42888a590ee61f442d685190c6a12d415a4609965213fc187866d1cca3b847aa8e511d6e1e346a885c5059235642898bb100160aac02984230d7e25dc2c98057142a210c5b18dc9060512563548a5b15b61252302c19d03321d922f0c04f1651174e5748b29164a136c51e830f0d15171666586c1199115c65e6892c80eb01d418045639d461cda1f1c5d7165221c43e7852f164a2a0c0a88a4f0eca1e1445f819d07c507d60fa80708a5f25a419781568a4319b45f644d99652112c2e244718e2a1e9a22ecb29087e22a20cdc19b0ba510e654285e083a3280c2b1415785aa150c1e740e381c6039c118411982a6055c0e8402b964a2b0408c84db16fe10fc59081a7163a00a4012802b05421d544b085b305aa2b7458c8677111a1c9c3a18385140a05045718ae512a210e43288a170a022b6436584d914d6235c3d1852f11490ee62c08b30871315c479443658a8a117208ccb21178e2dfc56081a703460094015875506ca104459081a3034e2c743aa82a100560094013802915822dfc4508727111a0464592843f15d22b9c5e3854318260b8c0a08a170a3e0f244998ad911ae2ea426d8819099e19ec23885010d890d9658c8cb310e6276424f8b8106ca2c945908ae315ca2c645e38873093e27645c086611b922c7469e82e116122e742908b471a9e002c37e83b319660f041f5871708fe2b9c7bf8f5515d210fc7928605128e25547668eb71cca2f0c446814115ee14241e481971dc20ee41c486f11e690e263048b25163a1a446a78d3d0cda1e4c1c488b90a02282c46f8a910dd918267618ed9148210dc3ff85eb0e6619b45f043659b922c7469e82e116122e742908b471a9e002c37e83b307820fac38b8ea30a4a2c945908ae315ca19844398ae71efe2f1c574843f1e4a39945e18491111a0e143ed8af71dc23adc76187350bd6136c3c986f500da0d9430446f5919a140421b831914821a8476c46ed999609f2330c6ed14121bd43124389964a150c21f84db0bde2dba08cc411163a2c844468b1d164a10fc5908ae915ce2f1c5e28f25071217e449f81188a431bcc3ec8d88892319b45b343eb8d222d8c5d9411996422f1c5738ae915a612444508c1305c6285c40e885708c6108c08c43899d463b845908ae71efe2f1c5728ae315d2353c0058d3d05c22c245ce86fd163a1a446e48d9d14761f643938b471b120ecc4508d9118260504171850904a6285c49f8eb710ae332c5d185e516c21c5c2928e6517860e245128ae113b236cc6da86610b4e21444f5843109a22a2c36543899cca3a8c7aa8e5b11be39b47558b0f1d8a248475f8735075a290421b83eb1e52148476a8ecb1d9a28544d1838911992f165908af708021f6c44682e3077a304a5d9c6911b922ecc3ec4bbd8aea2ac25d9cd890bc92496492852096ff2dfc5924b8d8aba156459a4b7f940a1bc45934ac196422b9c5954503950601544528503053923367aa86f111992a4618c8a7393be15ca3fdc0910ff522ce5948013001e06844594a3d887e29b20f1c1e3009201c251dcbaf1b121bca51bcb29064205b2519ce5917890db6029836c8233093c12b81188f070a444fb88d70f0528966e486911a7a14ec3ec43b182b6054c3c283b094371d6c13d4a0f8c9a16da327ce5b0c9d2496512892492af2ca44ab8ba716fd281e58d89f10d06223c20349ff888a27fc2628a1b16511d560d4875516390e161c28b20933737245a3498f8d222e8c5b0498784ce2b024a2c269128924b65878e651cd9177e1bd85de919b3cd43ff453f919a14fc548491b91b20ad247dc8fb14e120f65948b2b16c6015c2a48c0f14922b1404488d8905b20cc1a088308f9f05a438a8b250a860b1a3d3ca8314851b1659386c5107a1f3a26fcbb3164d0e861d08b7309be29cc1e0410b82162c721d5c5d5075517965c38ab1169e16862ba8a768ae314844d08ed48a272dcc46d8108890f2d8446d8630890b2ca427c897086db01442d04361890e27fc50284450a3e12141b08b2b0c8e1e141508b2909ee28f45198a010a92297c5de836d140e283c594830f098a25c45118073163a2c84114888d171a228a1b6c9ff140a2cac2a488e9127e111428f848506c2191c3c282a114be2ca45de864109ee28f451b8a03146628045f8830f098a25c45828a2300e62c742f2836d164208a4446829d13b613642b886cb15ca2b8c40387a3133610c44c384d0890f0d844ff8b2b0c8e1e14150845316d50e164398570863b263c3d3831c86db2c745a0818d0c19074648d887303a10d861c289ff165628f451b8b21090e0db43ed882d125a223c58e8b1b00a20d84150845316d50db62438a0114062c844ed838517ba28ec51e8a37146627fc222836d088a27fc2438b2116520aac447888d16362c7402887af06c20a845028a5e86db2c84595882d142e1d341b68053041a0b721b6c36d090619421b6cb2b0a920db4211897d127e2814474420d841a)) (q (ReplayFast.packedGroup 6 0x6d41d283a31d6e0e641f18b1b19960c1c4cd8bc309220ecc5b48ec30a4a1cd421e81fd0382116c14e41c195ce3dfc0fe86a11db229041f481c109b6133222dc445087e231221ec7c70c8220fc41641fd964e1dcc56987c703fa03f438f870f0f722244323877109bd07067918f5503810f8e3e3888f153a2e0a0dacad30a1215242958445035e23143c182b3053a27d40da80fc856727dc159436f8c2e184a181c341164e2b4c58c839f06062c6c324888f0f8e0c8427f8683078a27c45738a0715ea2704561854f088a23143f78a3910710d065948ae70896227c26c81a514bd0c367bf89e0860f32d41d08b19118618a46e487a886070c84329405b8cee04e402d87c70ef61362159c639052109e65c38bbc84ef356428941fd95a61ed20e0cf35164e1a8429b86c2835f23cc49c88e0833718a446d8b62819f1fbc067413994da04e20c9c10913ca0e820a4c74516ed04e65948b2700b621c427f830f02921f1c3cd8ae90d0a25a45618b850f9e181409c41498fb22ca418786850f9e016c0a484ff00a6066c0c9887112ae22bc30283490b0e2a4c26d8b250e9627dc5938ae50ce21e5442b81af163606144a0419b8cee016c43882e30f8d05263cd87c682731c243e38b2515a619c43da87e905660a743b988bb0d4904be3bf893a8247052414d405b90c6016a085c6411061035e7518b66819f182c14e407596e22c4202dc88f15ce2cac3428ae903822ca4027810b0bae2c6c5738b2b10e219dc02d8321073e1c8c4ec869d1702025430d83e280b7042c438805b10ca11c202dc86500a60aac3c68ae716522c94595843f113e150c085887100b63cd43d783f30a6611e423582cf0271016e594804f1d461714164805305561e3457384ff164a2cac21f889f04ee35446ac851310e2042c33b8dc9160e2ec45d78b4716d214945718891110a3c9469e8ba316363d547bf8e651d6e066c02d80cf0176035c03a83a30732136c2cf40759656150c28483cf059e01d413d405b90e217143c68d51059235642898eb7021639945738f7f1eaa34f45d18b29009e3a8c33b8f2500a60aac27f8b25165610fc44f8277110a22445718dc917622ebc5a38b0716d214940cd89d91636016c5738b29164a2cac21f889f159a02540858ae71652013c592852f1655016e353812f02460c1c211805b074a0e8c49f87fd064e271a02dc05305561e345738b2909fe2cac284805b12d20c7c03a869a83832194594878d0556014c59387af15ce2cac225889f07e6042c4388471164a14245b5831f087901d61cc80748337276477085d71a7a32cc24f819b038216ac3d48bc309223b0c39a85eb0ffe10dc5208ed914a61a8453e81fc84ef2cac21f8697165d06ce35281b306dd091e1ff830d17690886208808702ad08765e1849083df225c0ea41c39cb215c20e0cb63149a18a2085cae9021506be5938ad30f0a235c35c86bd14aa1dc2092cecb1d9a149c1f283df03dd042e0858ae71655042e594830f043a1d540cf804f1ca21e346a8800b0b8a0b246ac851317621bf46e484b31a7a2e8c43885d31356069c566896915ce2b8c09289c11dc207042258b270b52042a092cae716520c3c4b4821d034e067c5668755009e39443c68d51001617141648d590a262ec437e8dc9096634f45d188710ba626ac0d28ae3024a112c22b8b270b52042c77083ff176a2c6c447412596520c3c4b4821d034e067c566875510e2174c4d581a516fa070477083ff137a223c58d81c3176a0bb4092834082173cd45938f7f1e46399433687291d461494594830f1eaa394475b8ad30442223c58d88271656223458e89691656223458e8b2517421c54085816d1639042e7aa810b1dc20ffc11e8bb51632000433882910f2a2ca434288f109fe115c5c5410b9656204440a8b2509ea09542b082470e2a21bc4468b1d00a220944488885055609dc16b81af0e2a284c5088a0d0d7a144451085010602042c0e98c0f0bf606b43b6888707020dec33e8610835f20142a48a5f012a11141e78a210822104c58c86770c1609e458c877314aa295c2d68519035e10c448d42798d521af42888a7b11ae14fc3b84277964a1c5444888851656158479a8b27048e09dc751888d163a0144442889104f2294c3368e51164a16a4791888f19960b244468b1d1aa235642898b9d00163adc7bf8b2b0cce2ca43428dc909fe34f45d1883d1cca0c0a13bc45b04ee1b1c2228a5e88b72c9438a8799166e111453d88fa84432ebc5a387cd16ce3b0c2b18735113617ac3d48b8908b62d8a0e0cb29043a067c3aa85d316fa0c3c603871511e221c457389691e46069c566804f1cca39443c68d51001617141648d590a262ec437e8dc9096619b43948ea30a4a26ac0d28eb70556014c3388495175e2d1c3e68b671d861cd42f58221036614ac25a8b29034e2b341878b7d099e1384603804f0e2a06943aa81c0896b2c9c276829100022daa110c6710e2a2ca41878c0711e2133c7bf89691eaa12d4594830f159a013c11044b5964e2e243c28a410ef23b6452d86a0892b1524585448196c62e1a22dca410cae149c76c4221980e2ca426784e10e2a0aac0e0c54911ee297c13985590aba08843b081d9090210240e081d286832c9c38a8c0711e2116c2a388550ce20d043b987850d79116e38a88f115ce12543c286708683) (ReplayFast.packedGroup 6 0x27dc5d288b713962764078809701fa1f1c27f810b02fa25cc3e289fb0b2d042e18f8b2b089609ca07ec76b007e09cc077810f150d021e593847d010d015e58d8051165213fc5748bc700c221bc38a8151150606045d087e705660a44152864700ae06a443280fd0e1a0a8c2be824d0d362b7c0fa89d50c4e07f422284230381015e030886f0e2a05440c08ba10fce0a441528b1b00a22ca45738b2b15061d9c01f80570e1a1a6c0d98ae716562ba444f83f30a922c2a02bc1811cca34f41708ccb02122e7458d88c310de01842388cb50c520a2454187150ece05445d089f70b5223ac37e8b29009e3a8c6a88d9d060e0d4402b8ae915ce052202bc21d07662da479a852516362ca402784ff15ce3dfc5958ae91eaa34f477089050e8a25c45668911025e0c3c2d38f2312ee158c02b810a8383070414e40fd95a61f1c59484ff15061c5443780fd11ba06144b981f5053a0c3c0fe41f58baa1faa0d9c4570b820e641c6410b8216237a0c0cae715d2052459340878e1a1d6c043414996562ca4225889f090a114c139410b9636230c6658dc90c9501860308b28810f2c9c22a82e904f50186043868500c1021e5738b2a80c3021c5938061140a1362056c8af099501863e38087164e112c08584f90bf606941e2879b0fb20aac1878453073212b403088af12a101862088051061e1c544378b9901020d64056806108160e040fa410b81f62b9c59540fb963627c41b78a0500b6026a043cae716561a1407d814915ce2cac1878087140a1e5a043c30f15ce2cac146836103022b9c595804f08a610443a2844b061e13fc0d2839907e6021c110810b115e2542085cad30e2a21bc0d681b314b228bc10287ef02150a36502856e83032b9c59584530eb60e640c087d882932c6c4f88ae716560dbc502805b013503ee5738b2b0d0a0a3407d8f35140a3d545d08ad30cce01443a2804f082234f4170871510de0c3c27f8ae71efe2cac2628ac310022b3422281490b823c8c6ce843d054a021c0d98a590ee608144d487470e9a1e546a889f710ae35646658b7317462e745b18ab706a237247518e5102022f2c29285a91dc21ea472c81c30f62158a0d9c1b30d5103ee5028dc91a7a0b841e280fb173a2b9c595886f0e2a013c14681a5072e2ebc5a387450bf63a8c7bf8ee105963a8c72881011b9234f417080fb173a06941cb8baf168e2f2c292874507e604bc7918f550fb235446658ba308223cd4336830f0b523b8422b84bb0b8224c473287cd16ce158c44d87a916d62d8c34c859a859709cc20882cb1d6e0f8a1cbc7450eb60e5a1f1cf551ca204045e58525061e23fc33684ff12d2301c79181ad0a4e1cbc7328883108d0a365738b2b163627c4502828d06dd0e5e20883f312d50dbe58d8683024d0d466ce86670da10b0e3a682c286830e6426c432b996a176a192c0a50a290a3602d80f0848b367432c41af912e26a40d741b599c21bdc66f419d9b6a212c6d940cb8032006c06540f19326026e078820b013504163a283f281e306744478b2901361f6c58c80530d060f1427f81b5164e19244f88b9b15a6155c3ba828d030a0c0412285e3140e2b5c0878117020a153442b82ed0db20a4457888b7054a12bc19280950fe21fcc53780f112f21812122c1b5164e06741e2847b100209120fec54f1586155422288c4836b067459483c5013614742b741af952e166a0cecb291632026c58d874510f2066610783f308cd04be1108396819b29047bf8b42813721e404d8b290332067423d84ff061e21bc38a8605122a1d54561409b813611ec1958b2916322b9c06683c5035e2b9c23d886f0e2a2ca427f830f0f2609143418053124e04bc0da8acd05421f1c4478ba105fd06d659484ff0369033658d8ccb0e8a2ddc23d8b2901362c643a28f7f1d460334732866d0e52149427f89711a7a06bc2d481fd0896297a0fecea30cda39447328b19196a1be41d08b9d118618a4144899b0f9a2d9c0fe8ee1165213fc18787931e463d5479a8563060e226a195cb2914622ca418784ff0e2a21bc3458c070e9204bc19541b58f8e06d427a4245965213fc38a886f0eee1f1c4478ad30c922e841e2877317061dd42628927088a091435287f7117612bc36f88a28657063421c832a860700f420882d50eae2e541a842ff93ee19245698857153a0acc3f7861e83fb0e7c11e41af964e2ca426c8755033e21bc0cd809b16522c9c26c83c510de1d5422587d916520d0c19485f10e920bfc0c6832a833706740cc89148137026c59440af8336369a04dc04f09fe11ec4378a830e2a18140978151015e0c0c1a08b271632014c04d83c5060627c41a08b2715ce13fc23d886f15061c54097860502a202bc029857d06de111421f81af118a09d40e0829d0c7e07f427f81b483fb13d449f84610c6e2b8c5728997133e07f21b7c4ff0989026e58d875b05461c3434d83e3088a10fc22b85c1035e2314256839904ea026c516857d0b2600fc21189f9038224f4343829d0c760dba1f1c70d15ce13fc1f181a714bd0f8e386875b139107f63ca85970101070643788870f7622243a5876513ee23f20dacaad049e0c02057c4ff1cca32d437c88eb0cce367437f87c706063b847518341164e014c5738ad308f634f44378a830e2a2e841d0860502a204bc5ce89f706922ebc05785871526))))) (q (q (q (ReplayFast.packedGroup 6 0x14de49c86c88a5f32cc6a881e916320bfc52684808a4b36743f642f985f22c6a1abc35713ed13ee58d86d509290a26332828888eb18345db8318863b14cc0fa831c8427069c109406588521eb4032440f9d462d6a066c537019902be04380ae86d3229427d829c865321f405840cd819a2c6c1b4889d163219ac593852f1652112c5028b21058e19244f8825906522dd427385c3070a1f6c3ea89f706a625d21b4cb270a5e114c58e8b290896281444f848500d106be75b852481371be40438b9d01362d1c0e1884504e63b2c7668a1516b6268c0d7827d0c9d0c16240845a812f1be40438b9d0442026c3828b4717960bc42888ecb1d9a28540e189a3012d079e6c481e7062102361b484751cb60c1200fc01f001e02321cbc18303160e5a14ac40f052a154229bcae7164107a637c81e907c909de5eb82c904ed02c67a780b083eb3d340fa45339e9a02c20fecf5503f909365f0824c8a4b1cb412645118a4a093225ccbe10e5d0a2639687308137026c14444878d3e2c4223cc69f1d590bf65b88eac84f30bf45a441e783ce09e222ac7c70a21111e2d18a88880f111c59542d385a626121dac4f709710c361da8b1a860f121c58141e7810e079a17fc0871aa218640f38b1d170e236c08540cd819a2b9c59040cd861a1f6465986f9061a14bc5938a0516ea2f3c5ce8d890de636442a486911a7a1bc47918b251652112c19484e7061e13dc51184530cda20d47328f551e6e2c645908dc9111a19dc43985c300da12a45a38a2b02821ca46ce851f11d21f0c6d38ad91d6e0e9449f8ee10d421ff46a78455169e101c5e188df17c222e439780cd0bd60c1c47682ff1d461e1c665430d963a2c9c59484f90a5e112c50284c5090a069c229806885ff3cdc18682ff11da232c756885908f10e0e1c188d28a5f2c845738b2a85f317a417c451b809229fa043c08707c9144e56981bb0a0213fc420885b0ee61caa279c91f116a13ca097c12f165114465698727111a2a3a286c5811285142629c855b0915047e08f8f2289e71b944974273972609ca276cd4f0781138e1218d9c89af212c43d44cd963627c43f144b98a0213fc4ae422f920208ba25bcd891a7a36743188b4504f912d62fa8a6714c217d2257ca0b035d1196232839283df32cc1888a0b1b1232cc69e83a11b2217940f78189035d07be6c48cb31a7a0e846c88b19062207bc2f244a58522285c39084428623362469e83a11b22042c1888ab1120236242f28ab1045f21640d741e384ca08ba01dc3810076078a163cb25058e12945958a0506b512965738b2086b72ca41878968858f281416342d389b60c3c169837b06b5127e46b89ac83f7362465983e51b2236746d381fa892b18fc28642c796322ca45908677164a2c7424a8b2b087e1d1c439888d0282072c1d18b25165610fc2a9830f058e28fc0b0802b00d112565738b2089232134268447b8fb6082c4db412f8f5604ba0fdcb4f03f6115223cc657026e1642238c18703a911ae2718b2a88ab353c22a8b1c85fb362465983c116c20bf458c446790fe2c620fdcd8919660f946c88d9d1b4e353c58e81fb16310ff66c48cb307ca36446d386f9057e1bcc58c8bf3155e0ff4581445b97e6168455744559a7a1a445ef444995fa0a420fdc1fb0c322ac41fec1b512690bf617e818307f90b0e79582c2887b04dc0da8526880f2b845e9840684f307ec348827888730acc3a085a91e6d047e25c811e886f1d74212440795c20ff42d78a9d19950ff66c48ae1126a11d20fdcd9d1b4e2ac40fd85e487cb1be458443e387022b521dccb2909aa13ca1dac9f1080d0e5e4f8892910d10e3614e87bb0e2507a60f483a086c324e442b414b829610641fe43079e6e2c9c75b821d108a29041f48eab1d7e0c1a049cecb01263b32183c2ff123e3c8c3e484b9060d0bfe75b8f371d7e09cc5208aef0e820d8417f43898ce22c02051c0a30ad504961b581f302490c1e39e830686c33cdc5938f4d1e9e3d147a388951e7612941c440579652013c02b43518a8619e2097cae90fc9015e573812f16522cac1d283a30732015c592843f0fb904be59484ff1656015c5928ae912e204ba0f4c8db157d0496092800303d10bfe0fe82fe863b075c1c840878212236c04340cd8e5e21142f580cc860f07f47a682ff85fe0e42146ca4b05190bfe2ec81d685d33ca414641e99d963b341b583e507be07a2165c3b50e7d0b0e1da8f3e856710dc39f428d886e3cfa139cec51db509367618732844323ac37e400b80161bf2100c6fb0df907f67bf862e83eb3dfc25b41d79efe146a0e0cae716550236008808c80d309cc595406593160c7202fc05f00ca01a20d9c6e9164105ae5a9816a835320dc59441818ce60b0a08cc119163105f61dc8b2a82b32e3c590414988922c92087c20f02b1042e04d862c81fb1d545c240fb841e2bea078c6890d99026e1d08628812f06bc40b405780ae2ca2043c20116e5016e292873080af015c4c989bd0b0a1d8c51b828b06de016c04d405780ae2b9c3428b2a80c3014c1b740578fb2015c59484ff15ce2cac5e3806110de1c540a88a830f8e03ec1e2888f0c9201440438ad31742075c0fa82fe810f015c324888f16520f145738b2b01f61f1c4f88ae915ca2f1c030886f0e2a05445418ae3164e021c225856d113e0c9c18f82e30e96) (q (ReplayFast.packedGroup 6 0x3c8c59480830a920e7c1ff8b21058e03345d08a37048e0004008845703b2297c04a87db13ea26e408c8290817319dc58c40838d0a372465986f90102362415f8cc916322c6c09f80870de62d1c254839f1d463cd418887171cca2f0c10e81270a920e7c59484f504ae2c2c121824f04aa111422b80fd13822c845948317165213fc58d8649111e03345698b19153616844d7852d041a303c15886dd06020fb41cc80830171049e0938b1b0a9203342ab80fd0fb6111429541279aa212dc4e08b2909fe19b47328b19164221cc0668ad30a920e7c1ff8ea3062e0b1c2d485ab16be09cc0d783ad0e7a27c40fe839103ae14cc57783d516722a0c2eb89d911420f3c4e182d7068e245c4ab82490d2903f65908b1b111e0b1c58c8acb0f1e190a05cc3e70171033e22b8b1d0b820e6453440af96ce2d6c2f1409d96322c6c44984cc812f2c6458d866914b90206040860b0d0a2c743ec408196422b9c4a7860b16520c3c0668b190f9e1f6458e835b02da13fc592809709ce033c02880af024e2c84057818902f2061c3ec8b1d019e014459484ff019a0a8c040875510ca219c180818515a1020606787d9163a0a8c05782af00a22ca404b84e7129e182c1ad8b2509fe1f3c5908bc7061e033458c808111e202741f68977181e03f43848ad30c8227dc4be412795a619045d087c7107e1fa441688650976069c1c4800100d103f60668b191402280c3c2827513ee13aa057c0cf1652025c273894f0c161f6458e835b164a13fc187816d0f9e2c845728bc71632220406680fd019e2ca404b84e70fb22c7430587cf1632220415180af035a15443aa8b78815f182c4a78b2115ce1f6458e80af019e0a8c0288b29012e0d6c59284ff061e033458c8773024e1d5460183010271049e06687731652139c30587cf16422c6444088f1024d03f6569867101fa17440d685870aa227e43aa8c0303621ef44b988d70426177207ecb210f8e2c6433880cd15a62ca42738b2515ca2b8c5e3894f0ee6088c43280fd0f2a1ed454686a484470334592877316421f1c5d08b190ce22ca4273860b0f9e220404088f1071205643c289f7000222143bc86a50c1a2ad445d8223053a1ee42188b37139a271a109c7d1061104e656986710612235c3ca412795a619c45d087c707121e140ac88d7104a1af2067c7d9163a2c845e3894f0c162c6c4f88127078a1362057cb2909b2114c1098b6c812f2c843ec8b1d1632253c3058b29061e206409c8ae515c62f1c5738dc9063a0a1c58c8187031207543058b290f9e2c741ad8b2509fe0c3c4ab84c9034e23dc56c854910f205b41f9868b08ae0e6404486ad05721a8442c8eb711de394440c8f35019a16a47518cb31a7a35441e086f907422e74336860d1dc2025c58e80510c16152443c8b29061e05b427f84c9034e0fcc34584570732022435689a3163218840c481870f9e0d6c592895711ee2b6415c82a5088a220406682a30c821c243e38255107e033c3318ac503b62ad437788d70b2e112204bcd9d175e1ddc5a38ccb012e02bc73285f2850f2c6c4f88286863b2c845e38ae315ca182c59487cf129e1f6458e835b164a13fc187895715ce13240d388f715b2152443c816d07e61a2c22b839901121ab415c842716522c7418784ff0992182c590887902da1a2c22b8cb30df234f41d08b9d044237241ad8b251632255c4778e510966206479a80cd0b523a8c7918d51078219b43068ee1063a2ca41878b1d09fe1324305868b054601440d388f7088a0d6c592895710320e3218ecd9d175e199c1e28b4719962f2c73287cd063a226455880af095e2d32213cb1b07890ae658c8881019a17440d6891514f606c43de88e3084e177440187f9139a1f4415c8598871b2b645908b1911022ca406687c704aa05640ed882514420e32308c0cd1632171c4d6879d11ae1122306c39f048d171e2e380cc8c17182c59042879632061c143460b95ce2caa2f0cb251e4622542f046099642015c58e87d88bc706bc13985e28bf71f940d185fa81f7147c14980910a9203ea302cb5f0cda01d2119c66d097105764228a4115de14cc0eb839103ea1cf42f5866d049903ee52f815d046603ea2fdc8b3165d00262bf84fd001115c66a78571163917ce55885d887770eec3e045d9838622644228b5b14823afc2ec431b96521314264831b0b81176648f85d88bcb2ca422c85ec8bb30fa43e482cb0bb1178e2f58a410bc31cf457785d983fa17622edc02b167d176629981d70723253c1c845d39cca1ca211ec58104790c765b38b5b035e09cc18e45c595a616822d5cb5f0cda2d6a2d0cb1b0d060d4a2c9c89313be11d42f94509963a1d1c4498a7289df1424595423f847e2ca226acb2909aa13bc26740e581ca2cd22c3c5d10fe9161632281f68ae334f44c7456b963a0a74452890a8ac724a4599455b8c8220ba2aac12900720e0452845439746150a15ac2b503722b1203fc5d500fd154e2c488b083d707ac14d4127963204e409345518ba21faa11fc43f147d057e11f815e816314cc058811f10f9141655885050a8515365778532863b17ac520831c823f047c792400b86be002a18ecaef05660c722a3c7110f6d150e240853f977a29dc5a743d59d6e0f52207c84504e6199420743d585fa09cc75f83d4895712ac1be45398a022cb2143c179050d) (ReplayFast.packedGroup 6 0x52e29981fc828b053c0a2814a87b303341ec82c684470c3c1114309965210fc1fc85fa83eb004400b830880c707d403141fd83fa018a13ccad90ac220ca040c08104f10a1e44e8286889f2ee4227401980360062269c4d3165105ce0a98172869b0d3458c44cd8bb60b1a23ac475163907ee04081fa87fb02041fe401f8042007a1f8c72301050ed622283b4854f0fc40414009854e0022249c90701050396072808283df02040f7427184160fe41384463874a0fe43af408381062ca20d6cd8903590e462548b688427084c24941b19a7a06c20f3cd4f163a18640f3406380c60e421ebcad308c50ed628084ce84af0e7c2668b2083af354458e80571755049e6a88b1d00ae36241af40a18102362465986f9057d01f606685a9058d018e1fc81d680630fe4595823d1636160418b84051642049c59280310896115c22c85c1164e1e243e982a500fa2e841b089c513e2107414882f9163a013c2a484e907ae095c0318131014100c6595823d006216040938b21062e28c405f83b4810b0fe404244ef87f2178209cc3f9027105761fc815c89d70fe42ec40af87f202ba26fc3f909dd07f61fc81fc83eb0fe40fa44cd95ce2caa235c3f908d501a61fc806882fb0fe40be44b787f22db2189c3f90625122e1fc848a896b0fe451544b187f223a20e5c3f9039512be1fc851e88770fe421d421b87f2086a1e4c3f90791129e1fc87c2878f0fe41e3449f87f21f8224ec3f90bf112561fc8b0a891f0fe452f445b87f22922219c3f911ed0e761fc84f485ef0fe417b435387f214c2051c3f90a5502862b380a3014102fe5958b21009e2c7458d858113e2192412c852915b22c941ce888f138a24a405f8b21009e098205fcb270866143c1a980bf1182285a130c397163a2c844478260806300c45904127824e2caa224cb330a1110c65ad8e6511310af62bd82bc884f3adc3328b50813f027c5f241e1813e078220bc4ad13e5100e4298aa504f5006600c801d0bfd0ffe58d8a64838f2c6c31e81c71065035606a83d287f32b9c59043f1818616da1bdcb1d0e1a1d1450d40ed88220a4c0764363816e0f32045c20b07020dec04541c98392260a172cb27167626b208ecb1b095a0b942fe836302390c163048080823b0c1408e43d5864e0bb453c43c5963627c424a43c388220c3c592843f09b60b5456e83e301b20f321dacb2b03321f821c6cd3d05c21fb40a18abf196a35443a3806d06d10e264398a4286a72c6c0e78352870f15241cf88bc869b04a44d2428b8f421e7454a41f9964200c60fc8b1b00621922045c5b505262d7404541ff887e000409741f9869a0c845738b2b0b0217942c0866f051503b64a285cc806300c45738b2a817f2c74446871b03f220c410181ff0d9627b43514031869a16041908031017e101420f83f90cde0e9c1d4895b10d900c61c38b1d163627c412c8031142e0d842868b2680630d3458d8387163a26bc573888d0c1216044a18b270962082c149858108021f842a48031010a1702062c0f70dba03b2018c0c500620a4c0488be70f210e1e57386851655021659580850752030c250822d0482122a1a6cb21154e020e2c08082863b0c3c47f430987e62d5206ac0d50ff50c1605a840a86031c6c2c5882e859b01542b5426195a624a44a789f10b3a2e4459981cd13be098c4f6888b04c20152131c727039a277c1318a8b144e151c44542b98fb606ca143c9f10bce192436940fb819a2b4a000c0170022000400a894f050e2cac2e08b210c020b344a782871642004400a8b2b0b820ae410580fa859b033416384e515f21d3c58e82cd1656005c008820b14bd0b365cf888d0e4e144c3ed8a5e85832c9c58e872716661d4c26f42b98022005459585c10c022be416684e50e9e13dc5938b1d002e00045cf888d0e4e144c3ed8a5e850f2b9c5904275899a16ea0b7cb1b0c9205bc50b846882e705cc579406b964a01ac1da892684932c6c324825915d9091e28089ed0c020172117c773114a0a7438e8b3c8447146c14d41ad890206b2109caad091d015e02b808083d7394433681010e5103e620b838701f106c60848b1d1a9e1a442a141af833a12720d6cd8917e608bc22d41a99b120b2415f8bd70de6353c58e8d3d0d222e8c182414387421fb45a68d8902860f020c4cb1b11862b2466581e7102e050e02b8d4e81fb149455840a98a8a188a052c0a50151039620087fa819307cc0f5405780ae2c82063c1310286039205cc8a1069a2eb2041cb2115ce2c645908873018e020c05c87c30fb606ca063c08316522c742258317019a15b40d481a705ee120c59483170ec20f0a041c08315ce2c8204ec0cd058e1dcc4d688d70ea22c64439861081070e7c58c808316520c5c5908677013a2c741ff8549058203240638a490fb622341c2409d873e03f45908083163a2c6458d8669012e0b1c06689f1013a1dcc0c48097019a02041638b19163619a404e877313e215242018b29062e082c27a8b0b1772157c2228457157a171c17682b1076a25244f4837705b20fc450784a683132e7c569872705f22bb43c2849e82732ca4093c43f039503f658c8b1b01062c745908873112619a43a381411576025c06682c717721f84222872715ca2e843eb89af013a2b8c51084b50c21020e590887901062b9c5904083964202e4594831712d2))) (q (q (ReplayFast.packedGroup 6 0x2142918082810b0e941d18b25165210fc041820f16d600ac5224083964a0b1c1828091002e08c459485450785005e163801705322c845e382b9163a253c10782110fb62c94594843f16ae0a3c14b85450a3a2b7c027889f0ffa134c3aa83f308660b3c29581590ff60f4406d8b1b0556034c06389d080d70d8450b4047800a3b8444c866d015d00c61c580470836123200bc031164a2ca421f894f002e00442474031964a0b1c594843f0a8a136c5ab828f052e02140188b27164a020c035408583e2104449182d515ba0e940b083cd04f61094099802b00660d7407f8111166a15fc11f408396422ca426d843f0a8a013c1878b1d0e8e224c4a7895113be072c1a985010ac624fc56c84750ae501ae58d8b251652136c21f830f099a0b1c59282d507c6052202bcb2909b610fc2a2894f03960d4c2b1893f15b20c3c4a889690e9e14040354031964a253c3784005800a2ca2013c2c9057e1bcc55b81af010d003e69e83a10782003c02b8667163a2ac43488b4c801f362427a4005800a2c9c01885610896160417b8256800b0c840078755006200142c08b21010607e44e28305041610041cf817d073a152404885350926127c22784df164a157c222845908ae12ec25f87d301ba037c0a2892b029a009c07781a70732030c04c80850c9a092c12880c9053204ac0b48b1b13e20394301877f037904ae0ed804906ce0c9414d40ef804e05a401883050416020c200800f0b02127c25d80dd01220e7c1ce855f0a92137c190845908ae1f4c0a2892b029a124c58d89f1088a05f4592844f0a6a07e44e2875516422c7444989df01ca00fc012845b0186021432682990c0606f44e085170efa07244f140e59636304c1bf8a8307122a7c11b805d01de229437183c4804f020c2008305001e1604018820b093e12ec06e8493163627c425f845708b211141cf839d0abe05f4592844f0a6a15241908005136a16d4120816b00060a9c0618399004e2c7460789c105c902fe0c58711045d01ae23a8508801f00c42c0839f001e2b641ce400f8b0200c41cf800f08ae152424a400f80d6003c274406b892602fc58d8b21163a0c84018817d073e160404187d301be107420c820b0a6a127c593844501ca24a4035844881cb00c41cf83050a6a2c9c2c0820b093e137c04180910a9227141908493163627c40be840101ca0b5c0958b25088a2c8427388891742171417c89f68257037449584f1099103760418297057902fe2c0808300620e7c02b820b09be0c8424f845908ae1f4c0a2839d0abe02442a482b7077224aa018c5811642020c05f8b1d025610041cf8549012203941e982d7064213fc0b684931636223c06e80bf163a069c01840dd8ade22b42a78ac309922c9c22284570fa6271450389f101be03743248c0b1112154c1998c0e806304ac1cf8031010504ae05f8b1d009e2c8208ec7470e4e2234418898105da23545508491114902fe08e8b21111a16042498b1b0c9227c412c80bf0bce03740b983f502de11a41eb87db094e2c9a08ec0dd09262c6c59081730b0219241cf808313e202fc2f382590802152404883d3023a124c58d89f116421c9c1b08248823b2c9c25387db039e16244fb898281bb16045698a47070d02fe3018b20816b36246ce87ed1a7a2c844468dc90a0a13d42a38385196900c60cc8030800f3cd427540059642020c20b804f07e2020c20b81f90b022c8458e8747000a2c9c225811d13e2001c1b7805306420b9c05a82d907de037410987db08760fe405f411d9636001e0028835164d00165908b1d0e8e0fc40418417125200140038ad3111a0c840598b1b083e02d40298415137a0a2a059cad3163a2e7c0b9821f06c22c52003c0b307de0e9c1d480230042020c5908b1d003a0fb418b874707e2105c002858111ca0dc41bb8053016e087c58d811d0012116413884cf081a0a3c132812b053e07340038bd10f4a2234367421f963a1d1c44985630aed02ce01083f1062e2c8458e808300460fb42028747082e001411e8b1b1126158c452841500a60b6405980b7043d0fc628084f7039b020c20b8b21009e2c740e6889307e1073604184171642013c5938b1d0e8e00140e683f18642160458d83f08adb0a640d9456b8a922dea216c3ed12ed006621189f100322c6a061c42d018609ea2a8c6651695153675b80d688ab01d4144433d911a1c9c0c3864108aa20bc42785a282cb1524407414787da0cd419e8164825304a40a389ae82932c9416a8411012215240a483f307ee0fec1a840f78122104407b44f387422c5c65a4441956613420aac4db0e8a055422086b489432c746a78a24875b29041d683299e6a2c9c5928f230b52128208fc89916b63afc48f85a50f9213ac3a0811f065207f225ccebf09e5093603a840e81af12e4126866501ad14467518eb70a21151e1e08725174513d669e83a1078213d2122cd8915fe16d4122454387022872298c5bd1342253228dc96507e6146c13d4417812215241cf840101a907362b181cc86cb082c1b24359863e287a0b1c41101220a4c01e896502c60d6420b452b911e05021a0c341165114a614c8aba8a4b170428fc00110d9146e1088699017602242a480d5006d143675180ae89431cf428640c38106030c250450d8a9a07f227ac7ed0a0913a6009839f0a9216040a7c20f08b5) (ReplayFast.packedGroup 6 0x1f6c5b5888d02b20a64042400f80ca27c458d87471142003c00f8453111a02d44a78b29003e0c3c007830500ca009406682b713e22c6c41a80190506114c22588a1084615242588353076e157410a848d009a01a440c856f081a01cc05540eb8e8e0ac45a0805d0b86102c01f80ea80ff2a0c3a3818300fe140c079c169045102d63ed8b6b042e0564042c87310a50096594801f09ee0c3c007806511ce27c458d883500320a1400b8a83084623244e7816f03121c9c56988f501e2173c3ce883100a6245c32088ce803f003c03289eb13de108c00b8b2715c6007c4a788a100ca27c458d85491652082c012829910e608a41a7885316321d6c2e0859f00e6123a012c00f000a0c14133826907da39943368d8900ca27c466582c9057e088459480c30de6048402781a907661ca469e8d4f17460fac5e1854d1d6e09b410589bb15c62f1c4a78017164e16a479a8a830e8e27bc18788c90cca3b8402a80f3004a104404285d50bae00fc250860502ba052479183c909b60d72042c017150601544f780f313d623244e789170ed2097c3cf8a990a32113453140258e8e27bc4e78b1908fe0f642eb895f0ed2298c54c401f83122b4c3d1879f15321194226851917d1003e4a7812111421d1c594804f00ca27c458d89eb13de108c1878929002e003c1828549061e112c22988190ade0cfc246804d16d6062c034400f964e003c21f84db0f2608fc5698501010a0b5426d843f002e2a0c1828549061e082c24e8987078e08b411583a5053205a40b080b51486009400f8b6e816b0fe4203408583122234393867b0f3a1ae42148ae312f60472007c88d1e46399433683051b1201944f88ccb05920afc1108b2901861bcc090804f03520ecc39488a1002e2a0c3a38549119219945938f350fce2e844ed8185002e16a400289f119960c140d48d4f16363b843ed820b070a02d46e48d9d001e1284042418b80e608aa0c2c22d04560a640b48a710eda2ae45598a9882430c142a48b29061e005c4a780dd16ea2c9c3f38185173e22343938751114206bc00b892900ca27c458d853d0242253c5ba8b270fce06145cf875115a61c9c446829516521a1457189eb13de108c187818b061e005c28084fd06da1ae410a8374831718042228383031506be5b287db0422144c4f440859d6e02120c5cb2715a6108c2df837105da014c5d489ad082a2f643b9418580ca27c458d853d129e2dd4593865f02fb0c1410585491652228407f8b650542090c21941219376019657180051252273c2d388f3120a019409088610315048600289cf1252169c481890502420c142a48b290122061408380c1101e06dc0b4886701ba07240be8b33035d06de0c28005060a024449489cf0b4e23d44818549002e2324217880f02d207241d88a7102fa07dc4a98a34820f241447a8903002e0c143b5874702de05a40838914830b001449489cf0b4e23d4105816e82430c142a48017164e033422980e5012210443b5874702d224544a581cb16d501960028929139e169c479890511ea240c3ce8121012210440de81850f3a001449489cf0b4e23e400b88c915ca019423087a30f421e7c35d81b7037225b455982ac830b2c9c22980e509361e8414c8429096a094c0e58b6b039a22345948b2708960c1458685650cfe0bb425284430c8e061413c8488839b04a443b41cb96520c3c0198c1315d200a42b741c991e623d400b8b9f0e4e094c42441bd800a24a44e785a711e623e448180170f4210a40de8169060a02442a48b29061e005c22584f701ca1c2c3ac89db0572281410d80ab06a612d44a884b10aba04cc1db840c837b2c9c35d80051252273c2d388f5002e1c2c59181f682431e740028929139e169c48288f9002e2c64066867702422c6433b89cf10e60712090c6bb030621cc09041af800a24a459489cf140a169c47c89030d0a13941878017112610542f386bb0ee61c7419186cb13d21e4c1da82a50c0e1c1c604418b802e001458c847f0cee1874439865d0e1630220c4c01715061d1c594804f061e23244e7816f111a1c9c47a80f10b9e1b2c0298539122d05fe0028ee11e4617ac1948551148105f65948b1b061e19bc4a7831282df2e7c07f416b8d2237240c48cb5111a285c1c2415f809e0f920a6c44b0651052e42f849a8293005c541800516523b84222843f11123c8c35085eb108a2904194414584da2c32099c5491652253c2258b1b112627c45e38017096225d449f85a107fe217c02e412f830e2c9c0bf80bf002d04ae79b82e90b5210e40a540ff81fe005a088c66d081d03fe5d081f681df11e425c40b18f921d0405881fc81cb2ca41878a051545038659480dd025d037e52d890c81bb0c7c00040db9ca21482069c30f129e19bc292400f996a2f0c29e800e8187013c5eb4099860a082c25082930cde057c12d408388ba00043d5402b92522c743a38592802f3724592800516422ca421f8083058e0c1404880170a8a3c946c48ee109b6248c20885ef05aa0e5423681611a7a0b8415f804f061e2c746a78b0907c61bcc25489fd168e3adc4948099164a2ca421f892302c20034015894f148902661f9835101c20fec455809f06ca1ce43ed8b6b057202d422982eb10e621ac43a85650e2e2c9c79a8e6513d627bc4f88bc30c4a2894042c60502b9020e59282c703e2)) (q (ReplayFast.packedGroup 6 0x227432489f1060a362469e81070d221d1c17086d3057e014c55b8bc10de636d4480870102862c242798a7f196a0b8c17687d5101203045c840279b1232d40138cc90a79041e5908017060a362469e86910e8e0b8415f8ab717821bcc6d98db5028613cc4288cb50db61a4c5718ae509a22452070c3051b1232cc050807f0de637245a340ab814232cc5e783051b121bcc6e48b4680b72ca407080831e4602ac02d40e1996601f402d8f2301c234f45e7858306b6353c1e083ea81c32c844a780d9819a2b4c393847b16520c3c26d843f098e17b40d1848e81573d1c7a280170b522c9c53a84a3162603c40548cb501ca37245908d3d17aa2ac40a184b51b3902a65908893002e16a45938b2909ee0c3c2258f451e8e29d444a89f104ea02ac0368583070a232c3ed838114f211dc2574083940a2ca4007830516421d1c26d843f0a8a020c08e810701b22ca40548b21087e038206cc0d9164e2c845948017009e098206cc1f50122104416a89e700d200641f183cd02c2168c06c8472823b0c3c59440a9965210fc00680130422123a041cdc9060a3624664811d010602a44b481b0810733246e48b2909b610fc1828d890d16020c0d8411d861e2ca2083cb29061e136c40c40fb860a0244552848e81e7229c3d9829c81e31a0c59040c1937e0d5a05fc16302c902ae5028b74812b399406d405b801e00147708e6501b6016c2f5873d0129026636b8286812b001477081fd0a662bbc5208eb7108901fe1f28685179d0196594800f061e0c142a480ec801f003c5904055830e02fa026c21514f1003e04a80c1009a2c9c032800f00aa275c00b854915061d1c489801f15ca272c2688ac701561e7c3d18b4100fe27c44d9809903a21c2c42f89108133161448c8460812b02540328017001e2a0c3a3805512262d044ec8b19129e0262060c095002e01940078a830e8e01544898b4113b22c64340894f013102560268b2700ca003c02a89d7002e152454187471226007c57289cb09a22b1c0558b4100fe05bc04a842b053a19044268830801f0134593800f0fb6082c0b7888d05421a241c28199163101560268b2700aa1c9a055c04d164e1c9a02ac04d164e2b4c00b83050a92019403f88a10e8e0134593805511aa03c400b8065000a152403f804d164e015446a8bc701562b8c4a782ed11422b940c380c1055e005c00783050a92019403f88a115061d1c0268b27165221cc2eb83890ed205a416d87a5067a099c1f680b508220adc18785490012155453c85b509e20f6c13540c181e60264060899f132e25bc2688107174903ce00b854900ca01fc541804d164e05bc19e888d0b9e05a40a581ba81e30a7428180bf107502660328cb5179e00141828d891a7a0b8415f86f30d222f8c0d6822107662da458d8017001e152403f86a103ea3994450804d164e16a479a8ea316523b843ad8eb705e20fac5e1821d02ba21147918a4107d205544c3809901622d7c29840c1809a2c9c4f886810c7e118449e80fe816b2c6c4f884fa81572a0c3a38b1910e6175c0e2836880ab005c02686b900aa025600b806515061d1c2a480f10b9e1df400f4055802e013435c8501000a2c9c594830f129e1e4c7918bc7001e0c142a4806500fe39946c48d3d05c20afc4508a830e8e1a443f385a91e6a3a8c7708eb700aa2b8c0268b27002e1ae4545806515061d1c3f38ae502b6280c0e8870b135a08dc42f8a57040a228c3b6813d12122a644cb82b480ab0a441988b1b1996042437980950bae2c645f1841102d600fc0d68dc91786087432a83910532057402a86a0812b00141828d891a7a0b8415f81090de61404594830f129e1e4c7918e6504421d1c00b85a90a923b845a0801f0d421e046a781a917460ecc5b483eb010b2f0c10e815c80cb003c594806508b20214196832f086d02160268017164e1f9c4a78b2900ca115c22c8085088a0c142a48095054a02243a88b65016a04bc0554095929e0194594845713d2140427f85c10542025205ac3050a9203040a9888d142e0aec58f85f681570c1400b804d164e1f9c152894f08c62b64594806508ae1164042854901122d9422282370ea203040fb858d0b920a7426b888d0e4e090c2ad4095809a005c59387e7129e2ca4032845708b2021422280c10a9222343938ad3142e02ac0be830513ea191c04a883904da2d92055cb27173e1d4411d40859652139459380170fb6082c1088b9f0f56109444687270ea2144c2644065929e2ca40328211041e109428f40659652152405183a3074a0c3c436404d809a253c5ba404d801e1d1c450804d00ca1f6c105888d02b221cc58c81f5033200641508b1b13e21a0c0b98649039e27dc0b840659652112c032865080ff05e403f4065800a0c146c48d3d05c20afc2b080ab199604243798d9d0aba0194594844b001e3adc11085491d463b844a784b107460e941a08d4f035215c45d183b31cca02145b4866d061e206437882c508ee13542708f231e8a37241f58bc3043a14340ae8b5f03ca2f22055c065165201344f8868102e619244a789f712fa0bb4042c30f09ee206419f8a7880cb005c5418b29089619442b08132809b2284594844b15b2013456c88a11652112c22980190ca10136328802596361a0c56c8747165214ac50280fb086610440e5401f8ed603cc48a40198e8e) (ReplayFast.packedGroup 6 0x17ac52083290896086c26a84af0aba285c096836114523cdc0548046817f2ca43378036813b253c05f809108a6006404e40c3964e155c5cf8ad3142e1e1446b89ad13121dca05fc747164e24a402e8ae30ac6047204fc7db0416155a02ecdc9001e353c02e8e51004e0c146c4835f19962f5c3798b47146619b4732889900ea04045e580830a7a009c0078e511cca22643368ccb000a0c147708d3d0d2214ec59c82fd04e629041f48cb501162c84013800f1ca2399444c866d05fa001477080bf001e10440028305012215243488b29061e19b473288c3056e394400b8d891dc2114c00c809d1d6e109c2bf80b11e6e16a416581fd0a660ba41618f2309b6279c4ac821501f2168c16f8161013d02fe79a84270161022e013800f1ca2399444c866d05fa2ca41878017000a3b8475185490822249404580b1142a3cd479b844b0b520b2c0fe853305d23c8c4b0895905a6125c0a3409f871e3672045c027001e394473288990cda0bf400280171dc224940588f370b520b2c0fe853305861b9c75b86e080bb0c146c48d4f06be332c5eb86f3168e0174590867710e60ae404f808b129e0272045c00f165220d42258e51004e28cc3368e65113201d40808bcb01060014590867710e60ae400b806d1dc23a8c048841100d62d6c75b8f2304e63afc2f58a41140a2c1407586a1123e022a04fc00f1ca2009c1828d891a9e0d7c6658bd70de62d1c519866d1cca226403a81011796020c5908677060a21cc15c800f1ca236246a7835f17ae1bcc5a3810117960194035409d801e10441828549165213dc225830f095e12c4267821b079215741db831d081a0a3c2b58b0d04fe20aa045c12b023d020e144851080d7003c59484db087e0c3c18282b7082225844f3895901ce038c07d857f0429019600b8b270b523cd40028305001e39440138d891a9e0d7c5eb86f3168e28cc3368e65113201d47708f2302fe143202ec00f00ba019400a8211060a02fa032c0d3165100de18281f5006d01761878b28806f104428d4027804e332c58d8b29002e0c146c48b211b9200dc69e81b10212253c5e383eb17c62234439806d070a0ae43eb87d500b62c9c569872700ba0a843a28785196602745108471062101760028ee11642009c01b894f001e332c6e483051b1206c469e8109002e2f1c1f58be310e60ae4594888d070a013c02d835b1e460b2415f82211ca212cc3798b4717963a8c04a85110bd60ca4520830f02da2c9c3938ad300da123c2228a210b5e2ac475b87ed108a3674350880b01bd016e594844b09b212140d3848e806f1a1400283051b12009c66582c9057e08840078e511b9212cc5908b1b002e3b846a78bd70de60fac5a3888d179600dc105803d140a19dc5718ae5070a207c40d880b103a12d45938eb71cca19b403283090f9a32cc791854d03ce17ac670843d036a0ca42d68a41121a21140ea809511aa2fac751403d86562c6201bc3051b12009c6658dc917ae2ca42728b1b1b3a07ec3f6803d156224043808b29001e10442dc4027806e0174013800f1ca2020c5e5805b1e6e022c79a80f107d6253c5908ad30e4e11ec594830f0896027c00b8b2908962c145908ba10c92224c4f8838516ea03042e1806b15a62a742fa406b8da617a4035409f996a15bc5ba8d3d0782353c0d38485091d022e01b805d004e003c72880831796016c79a80f11652112c0458b29061e13945028818811734f45e782e109e632cc58482b90b062c84027819303ea123c00983408107003c72883051b12040465980a104021c1403f86f2806f3a8c0418b2101160c142a48b29001e0c3c0af80c3196633240488411077619bc06980bb01ba196c5b58699006d022e6e48083060a1524594800f1b120c3c50c809f082200f432d811b15fe022c07e409f93e203c4751892901061a143248b21002e2c6406689d30132141c5728ad315c603944c182c112aa2a2c21a839281073a8c5948d3d1642027c5908747112634f417080051d4624a459480f113e2005c04180e116423a8c0278b2881c3353c58483eb078232d43078583013221cc1c28ae315ca0c9c07085e9142e230411282350aca26344c8842912a60da44d384e714b6206459340e18132192449489f1002e229c36980f308521b6c349868f118e24542208aea813f32cc5e783eb009e13b202ececb1d9a268c4ce809f114a01740668b1901e2005c590889310e61d1c1c28afd00d5027e02e8b19165203c40078a190a4e026202ec30501ee082c7658ecd1346267459080e1114a1d1c048854907c203c400b805d00060a1c04f81ab1819017659080e1001e10440488a151652005c3508527056200e4094887700ba139c2dc40f79642038469e82e10e8e224c6e48a151d9a3b2c1f0859b134626644ce8b29002e0c146c48d9d0c922f5455887ed02860e342798b09196a09bc53d8a05121e064c57286a108662b6418040e191261994007830503ea2ca4078896501c212b41868a190a4d038601e82930b6203dc04c81290a4d009e01380e116520c146c48b211b922d1c0838d3d05c20afc3798b090212064c5028cc9061e013c0b681f5143504761cb8ad3113a19244f880171536098c296410784160192013c0e101e236746e48b47020e2ca400783051b12009c04c86851a9e0d7c55b8b591431041e594830f1642)))) (q (q (ReplayFast.packedGroup 6 0x243a2819903ea0fdc02f86ad0322028c0d2828f07ba15fc103403f8016003c18281f5165200243a28199006e0c3c27f8051003e367420880910a923a8c5908747056e3944080803f16520024187894f02d900fe25683f304f607c43fd80d509161ab435781e10c9a0a64147805b15b22ca427f830f060a152415b8017007e00e419a8345122a0a6c3d0879d03da02942c48515158a031c1bc405b80b60e042aa80c9018e26c202dc00502623c8c594800f061e19b41828d891a7a0b8415f8dc9004e394400b8ee111a22bfc55b8b47179628cc0e1809d0bd6016c1ef837f0aba3cd4732804680b73adc0028ee11d9a21145208329140a016a00fc41101221524594800916421d1c3a2801705461d6c2e0839904f60824056817b02d207743d2801f0eda0bcc01f8c10809b2514091400b860a3624050820100fa32cc58c8009004e2ca40078e510016067c5908dc9179e19dc25988730de60ae45a38bcb1466013c7518a0500b60d6c79a8f231cca011a00cc43f0299002e00283051b120284100807d196600240138b29001e39447708e650cda0c3c342807f11321bcc502870509b21ca479a896916423c8c027850d015628ca004c027001e394400283051b123b846a7800b06be006465983e50cda1bcc382804d1996020404c80091b3a0ff47328bcb1466226403a8083011629041f4832916520c3c502823e8013003c7288027003219b400283051b12353c005835f19660f9437987050152027475b8a3301323b84059808116520064187823f00122c64590867700ca2ca45d38579060a1524105800f061e0b5437584f102ce13740f1805d023625642288413081209ac22340b39e4617ac1948a41049a399444c40a99b922d1a04ecbcb14661532032cb2101321d1c032409981022ca4187894f0add02060268019013202740548dc9010102a60078e51004e006400283051b12353c1af8cb307ca1bcc0598a331dc202a4520864f090e022a059cdc9168d02a600c8099009a332c00283051b12353c005800f1ca20d7c65983e50de61c1433680271dc202cc04c80a8816736741fe8bcb146615342d28eb700fa009c0078e51000a3b846e480810c9e02c479182b303fa14cc1748b3901dd02c659484f708960c3c26d8950810336746658d4f0d2228140408b751a7902a61058b29140a12da04ecb21096a0266013800f1ca2399444c80190cda00141828d891a9e002c1af8cb307ca1bcc3828dc90ba62d1c519807501062ca43aa80650342068c770808b14820fa419483f3129e2c84594830f027208440ff408b9d6e0442036c08908b501966a780191966003c7288027060a36241af83e50de637245a38a330cda002c38285d3009a332c732889900ea020c0328a051652003c7288027000a0c146c48d4f06be32cc1f286f31b922d1c519866d113201d418780cd1dc21e4c5698eb70a0204445208027001e394444c80170cda00141828d891a9e002c1af8cb307ca1bcc3828dc90ba62d1c519807501062c64590887300da19dc79a80cd1dc21c9c5d0888d03661ae418c82dd0d961f5c46a88d70d420a4408f818d08ce3a8a026c01916320334007866d16520c3c5908dc9000a0c146c48d4f06be32cc1f286f3168e002c7288705179601344a7806b002e01b402b8f231dc2009c51980731cca226422a85eb00ea027c2a88a41065212da039cf23001e39440138a33000a3b8475184b5038610c42a682730759015e3a3800f1ca2009c5198893013e0014770846b0f26015c75b854d1e6a14047518319038610c435082731d7e29041f4891f016101ae184800f16ea39440138005060a36246a7835f19660f943798b471466002c3828bcb0cda3b84791806b1cca226403a84550bd60ca42a88a4080d73c8c0078b751e6a39440138005060a36246a7835f19660f943798b471466002c3828bcb0cda01f4770850d1cca226202ec4ab129101364a78027001e394400c8e65113200141828d891a9e002c1af8cb307ca1bcc3828dc9168e2f2c519866d00ea020c59080cd0aae1f543938ad30c92224c58c89f116520c3c00b8ee1009a009c0078e511cca22640668ad30c92224c393882f000a2c6433580990aae27c4336807d002e3b845ba80d91e6a3c8c28689290c1e274c1cb80c310be1e2c5df8194809b1d1c43980c1009a2c8400c80cd072e02ca026cea316b609cc52083e9009a1d1c2ab879306c2140439d8a16809b0ca42258b0508c22a740df82cc80332c8402e8005060a36246a7835f004e2ca40078e511dc202740fa80911cca19b4187889903d602fc69e801905c22c2475b86f300e6372405e80bb168e28cc06b824d14820fa4026806b12c20344201404d83ea024400c804c80e70c146c48d4f06be027405f8d3d05c22c24379805d1d4602fc0078005060a07d4048801901523adc3488d3d1cca07ac0138e5111322ca4187866d082215247708dc9168e28cc06b824d14820fa403984db02ae177c03583f3196a0d34045816107822ce412285a280e700147708a4107d207d40488019009b2ca418783050a920adc5028329086615bc22584f709622b642ae8069127e2e4403982ed009a168a054ceb70e8e003c73281eb004e394444c8b29061e19b4208800501221a0c44982b71dc20a8401989370b66372450281591e462d1c51980d7049a) (q (ReplayFast.packedGroup 6 0x354400289f1007a32d400183051b12049c66582770de62fcc732801f1d462ac410e801d1d6e00dc2cd8b1d00a22ca427f84231dc20d640148d9d060e2b845af85ab0116290401c8d3d0b2224940048005002e009c2d4800f1e463b8400f81d7060a36240938d5113e2332c13b86f300062fcc1d98b691cca3a8c558821d0a2217ac15982e90a66018a01fc03f148209cc2d5853b005634f201fc00f1e460014770801f0012075c1828d89024e354466582770de6000c5f983b316d239947518ab1043a14442f5832880730c1458c8091003a2ca40048b1d033e25941498175095a03d201bc00903ae00141828d89024e35444f88ccb04ee1bcc0018bf307662da47328017004e16a400f8ea3001e3c8c7708a15006e002458e8b2908460d6401040379e6a3724558821d17860572018c00903ae00141828d89024e35444f88ccb04ee1bcc0018bf307662da47328017004e16a400f8ea3001e3c8c7708dc915620212014cb2900122c7427c811508fa0e3a013cb27019a007c0fa802080470fcc1fb40219652112c0048b1d129e121426c81a700d1000e0028b2116520c1400e8aff00122c740ce8003003e00840eb81270aea36745e083b300462c9c0948039056e372475b84f91e6e24042cd801710b2150438089a11d46003c7918d511b123b8473286ab061e0fb4024803b05e2150c0388d3d0bd607cc39e81fd0a662bbc5208845043a14fc5d18cc90062108438140238046191c49e801d17aa2b4c013846e80472c8400e8aff000604a45ea8701120206745948009163a008c49c8029064e0adc01c84ff07da012403885c50a8607cc210841b0e05008e00b8b21174200745ea800305220a8401b88d515a602441d2802300662b1201bcb2900122c74001801f03ea09ec4a784ff12e100ce00f8549133a1ab2011c2110c9a192417d8b1a8007007457f800317aa067400f8549019a2b4c46a802700660e9404486ad0b1225fc50280228067009c4a7801716422ca400e80cd17422f5446a8ad31b66007c2a4802312fe11bc4ce893f13ee1ab4150821908b500a629b8016804f1c044808b2900122c7421189f116360c3c42e402396322c845948009163a007443980cd15a62f546da80170c8e2034403881302b21d543a684d90471008600481270aea36745e08dc9168d00766e48b2100122c7400e8683111e1924010820d004d008600e8b21163221cc00b80cd17422b4c324888f13e21a0c0108023003e15245948009163a13fc1f6830f041a303c1b9836112fa0cc405b8795052224fc2958a05054201b4356401d804600741b580170042234400f8ea3000a2ca40078f230012049c6a883051b123b8458d8ccb04ee1bcc2548b47005200cc69e8ba303de1c5c73288351786087479a8eb702b900ce0048685163900ae00f8b2900122c743a2803680532c6c0048b1d00a2009e00f80910042008c2a48b2900122c7420882d1061e0d8c53f4025803e2ca400481f506f5007e5908009163a013c594400f80122c744a7835a8017253c4e440099cca00240058b29009e2c82004c0091636003c4498b20801f00141828d890012332416482bf0442003c7288bd70de61c140138899003e002c49486651d6e2c6c4f88b29002e3b840198bcb146608cc2a4866d061e093452083e9003200ac59480051dc23adc0078e51004e00cc51988990cda0934520800b0cca0c146c4800919920b2415f822117ae1bcc3828bcb04660fa400c830f1636005c5908747007e2c8404880291e6e02c45908b29000a3b8475b8027001e394444c866d049a2904005866504660fa400c801f1252002458d89f109de168428780250ca100fe593832906060982015cb19019a02d42ca8583013e028c0cb83bf13ba015411682991642002c0048b1b1652005c123802a806700241828d8919920b2415f8bd70de637245a3401f80122c6c3418b208017002458d800b0d062c82005cb2100122c6c00f809f001627c4182864905f20d843938ad3142e092424c8529028900a60048b1b13e20d843938ad3096a092200fc00b082202440048b1b16522c9c2258b2109ee007c3ed8211041e066401989af0ada253c06280291391007e0048b1b00160c145948b271642224c00f8091056e15244f8803f0c922b2c17c805300ae2b642ac855d02e627dc287897d0e360bb4417850b05020df202bcb271652112c3288b20807f2c9c25a8b20803f0c3c594400b96520c3c00f800b129e00fc59484ff0f9500fe6e4806a803f2ca400f843f1e46002c00283050aea36240048cc905920afc110800f1ca232cc58d8b19027e021c37987051d46009c7708d3d02162fcc5e581c30a2217ac00c8a410116399444c401f929e002c0048b1b019a027c2a480a307460e944368b21001e002404b8b1b060a362466482c9057e08847288cb3163204fc04386f30e0a15d469e810b17e62f2c066809f0a92028c1d283a31652007c1cc866d00ae01ca00fc0091636027c2a480a3127e005c48e85c30b89002e0048b1b019a27c41b0872715a60924590400996520024590804f165200240058dc9001e1d1472881011d6e009c00283051b123b8475181f5033200dc69e82e1057e19b418784ff00a2007c6ce803f142a240455b8b47038602744228a4107d2006402d83a5140a1ff202dc00b08220c1404885491652) (ReplayFast.packedGroup 6 0x13fc58e400b8032002c73280031b922ac41828d890012049c6a8801d0b362ca458e819f1a7a0b8455f86f317e62f0c1c881a5034e0fcc00d82110a3a2dac2e083591e6a00ba00dce650006372455883051b1200240938d51003a166c5948b1d033e34f41708abf0de62fcc5e18391003e06940d383f3002e009c2d485491d46003c791848b006a26c457882c5003617040238e51066e0cec3ae401b806a000c6e48ab1060a362400481271aa200742cd8b29163a067c69e82e1157e1bcc5f98bc3034a069c1f9802e801700640048b1d16520074005810f05360c3c0048b29163a13fc2a1400b80122c7459484ff0062002c00c80270a922ca40048b1d002a08441d280890916006c1878b2880372bc4241801a806b2ca40048b1d034a069c1f9854909861304051403180322ca45d38457089600c41d2808908c60c3c00d403196422ca42258f3508ae006400180291b922ac40048b1d09fe399400b802717422b4c2d4801f1d46003c79181d7024e1a6c2e085fd12ce0a8417682a313ee25f46ce864717822eec5f98e5107662da45e180468037007400f85491652002458e8af112ce0bbc15182a905ea15a42b381310d5900660018dc91562002458e8051000a2ca427f8e65003a166c00f8ea3001e3c8c0938d51060a3624770801b0536043c01880051652002458e8305003a006c20d80031b922ac40288e650b36007c751800f1e46049c6a88d891dc2067c69e82e1157e1bcc1c88bf3043a14442f580190546045c08681131b3a332c2db8ba307322d845708b5f01162904229800f065100660018dc915620c146c48009024e354400e859b16522c740cf8d3d05c22afc3798bf317860a6c08781a707e601dc01a80051652002400e829b00ee003c7918ee1003e000c6e48ab11d460c146c481271aa2166c58e819f1a7a0b8455f86f317e6087428885eb1786043c0d383f30eaa3adc0648bf5014e0064053800516422ca40048077163a13fc00b80270b520c142a4800f1e463b844508a83044e08ac14c82110a3a0eac2e0894f12a2149c219813b02ba2e3479a40199ca222640458a41003200b41858328806b076c03d8177005a3cd422b831f005d00c603c82a3022e04340898d9d199616dc5e082770d362fcc1c8821d0a2217ac01b8a2d006a34f45d18b6115c22d7c0458a41003200c201bc009163a2ca427f85c1001500c65948009163a043c27f800a805f000c6e48ab100122c745908b2909fe005c01385a9003e1524751800f1e46011c4a880b91ca100b6182854916d609ec044822a803700742cd802d0036003c79180051dc2007c6e48009024e0c146c48d5116522c740cf8d3d05c22afc1c880031562399475186f317e6087428885eb034e06941f982a3022e04340898d9d199616dc5d183990b822d845708b5f01162904007830b0651006e0178dc90012049c1828d891aa200742cd8b29163a067c69e82e1157e0e440018ab100b201047328003060a362400481271aa200742cd8b29163a067c69e82e1157e1bcc5f98bc3034a069c3aa801b002e009c2d4801f1d46003c7918223061e00c4021801f1642228401b8b1912c607d425640319ca20d5402384bd058a10ca017ce6500063adc6e48ab1000a0c146c48009024e354400e859b16422ca458e819f1a7a0b8455f86f317e62f0c00f8ea3043a0e443aa801b00a2005c01385a9001e3c8c77081db044615544ca8b1910e6011c0ae8e5113421c443d3402d826e032c00d80031b922ac40048b1d00a2001459484ff1cca00742cd8017004e16a400f8ea3001e3c8c0eb81271aa20c146c48ee1007210840018eb71b922ac40048b1d000a2ca427f8e65003a166c00b80270b52007c751800f1e46049c6a883051b123b840ef8bf5008234f41708abf0de60e445f9821d0a2217ac0168e6500063adc6e48ab1060a362400481271aa200742cd8b1d03be34f41708abf0de62fcc5e1801f1d4608741c8801b002e009c2d48030805b01140178d9d022e04340898ccb0b6e2e8c5b08ae116be16ac0458ebf14820acc0048b1d000a2ca427f8017004e16a40078f231dc20c3c01685c103fa132c2998093051900e62be897308be367408b81031782332c5f983b316d22f0c111803b0aaa265469e8cb3011a02ba01bc01715062c840048b1d10e604d2018c01d00122c745fa8005165213fc0078f231dc2088c187899502ba04940498579099100a600e8eb7006e166c00481d7000a0c146c481271aa227c466582770de6000c5f983b316d22c740288b291cca108c00b80270b52007c2a48ea3001e3c8c7708dc91562087428885eb007200c422580291b3a00f400f8ea30012354458e83051b1209cc2d58ae116c21a145ed403d94820acc0fe853305d200f40048685163900f669e8ba316c22b842d58ebf124a247c21e8591196603a43a284830332253c1a94031800a003c7918ee1003e00240eb83051b12049c6a889f1199609dc379800317e60ecc5b48e651d463724558821d0a2217ac5e1801d006e166c58e8b21165213fc2118017004e16a42a48f35065200c40238a41087a394413988a1061e1a142d589b1085a34f419b833b021e09f41e78105196500e60018005060a362400481271aa227c466582770de62fcc732801f1d462ac410e801d1d6e00dc2cd8ee1163200fc58c88c30012))) (q (q (ReplayFast.packedGroup 5 0x10cc55f8ad90b3620a4009893f1539001e2a48b21054a084407f84b1164d000e00083050a922c840048d511b120a644398cb503d21fb46ce820b15520e72000c0171642009c5d08003000a0c1400f85491d46003c791800903ae049c6a88d891dc23adc0008cc9140e09dc3798bf30766001c4a780150036009c0008b1b06c219244f88b21111e005c5d081870022063c4fb800a8023005c388802714b61c7c0008b2116520c142a4801515a62c6c23d848b129e12c405184450b1e140400880270e3e2c8458d868313e21924447839b00a62b4c00487bb040620c412a824f03a50046359884b06c219244478683135e004412e86750a5a2c6449e8091161a1e545b282990edd004600b871116422b945718009163a1acc2c58a7b0021006e2e286a113ee0a845b58e6516d212c417885eb06522904422821d1b922ac200acb21129e001c013800116360d8400b8ba115a62ca40048b1d127e0e942d080190732061c3888a81002a080c0058010802b009c38f801714b61c445908b1b0d0627c4324888f0736014c56980090d6620c43dd857c80231a143b5400b96422c6c34189f10c92223c1cd8a07135e007c0048305031e0a4450b83490fbe17c434683af0c55001e1d18b211652115c0088015004e000458d83610c9227c44478683140e2b4c2a4894f0e32116c3ed81c707fe073c49e829d0f2a23540a0897f077a00ca000ceb7004e2b4c0018005060a007c2a48ea316422ca40078f230012049c6a88b1d1b123b84014800b142a282c047801b0d5a0f9c003801108ae07d40ec83150ec232cc1768dc903d225fc55884a90de619245f98ccb0e2e253c00082f108661a2c69e85eb090602e419c83291ca239e404d8a40800f002c00f8005060a023c00d85490d5a0f9c0338a1500523adc00b8b21004e2e8456985a900063a8c00481d7024e35446c48ee1000e007c1828549055e005c59080271742002449c893d13ee276c3ca82a116d601bc02f8299129e26cc4df801302322c641a585cb030218cc35b819b0a961ac41a1400788c215942ce8e650c8e235c665866d052209dc15086f316d62fcc037805f04560ecc5b4829902d2372417881511562008472880068027004c011401b940a2ca400f83a500122c741d18399127e0064182800b011e00a40138ad3000615240eb81271aa2362400d8cb303d21bcc5f983b3004213144b8831b0b821094150804b005e191c4be8461181e0f9c1998339079900be00f80050016285475b8b21004e3a8c0078f231dc203fc7288bcb05e217ac1948a41012a211200dcb2900122c743a289710045004e2a48b290026053a00ccb290012) (ReplayFast.packedGroup 4 0x2864026400d95a600246a881e90c9227c4000801d060a15245908d891a7a0f042408d631aca1efc2cd88290f8a023c46a8a9d15c62b944bf893f11b1002e6ce87ed03d232cc0fa8745005634f41708abf0b36008c5028970800f002458e8051165213fc000801d1aa20c146c482770fda3674151802519660bfc50581370b36048c5ed84808007000c6658b1b00020c146c4800b0fda36740048d51163a00943428cb31a7a0f042974003800a2ca418280011b12002458e89f10c92004458c8cb3019a276409f82ff15a63324001893f074a0e8c00c897d079628141cc83d5067e0c6a001c001060a362400587ed1b3a1524594894f092a115c00083051b12002c3f68d9d16521524105848b04aa002458e8011163204fc65982ff19920a8c24a800309fe033a001cb21165200041828d8900161fb46ce8549092a1164105848b09c6005c0068089005a2d94001816902a2001a008cb21003e2ca418280011b12002c3f68d9d041615240048b1d002e02440fa84110022007c0fa89f116422ca40048b1d127e0e9400c8399129e0084262831b164e17045cb833f15361d140308c0e80230f3c245834709c60b6c5868b65053205444a780070732006418d400b803a007c59480091aa22c740f482771966332c66481f50e8a00ac69e894f05c2)) (q (ReplayFast.packedGroup 2 0x75c0018e51024e1bcc3828729061e1524751800f1e463b840768d3d1746120432b861506d637241788b470bd6036c4228a410652281425b400b963232cc09f82fe800f002458e8b2909fe000400e8305003e35446c4800b000e332c0048b1d00a22ca427f8003003a0c142a4820b0546009465980cd001a) (ReplayFast.packedGroup 1 0x59081c1060a36240048001000e2c6c664800b003e00145948305000236240048d51000e332413b87ed1b3a3adc105866d1cca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000400088040000080200000000000000000000060a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000400088040000080200000000000000000000060a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000400088040000080200000000000000000000060a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 85, 86, 173, 183, 206, 215, 219, 234, 251] 0x8000400088040000080200000000000000000000060a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
