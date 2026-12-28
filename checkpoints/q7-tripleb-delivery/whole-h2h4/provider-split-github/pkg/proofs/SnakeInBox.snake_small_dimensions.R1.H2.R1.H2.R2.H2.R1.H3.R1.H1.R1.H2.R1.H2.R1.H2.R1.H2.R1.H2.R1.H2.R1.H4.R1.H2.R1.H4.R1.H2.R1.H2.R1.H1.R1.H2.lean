import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xf21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x112a23)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c631461883)) (.fork (leaf 0xe619431843) (leaf 0x121892))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742a84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16228448889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10915f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1e9)) (.fork (leaf 0x11318f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b43584d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10613d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c32863) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22844c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x72064)) (.fork (leaf 0x1ca2d452825) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1a433827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3284d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x107147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xea1b432825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108177) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1722dc54839)) (.fork (leaf 0xf616c2581b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca19431845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1111a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10a133) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544a855)) (.fork (leaf 0xda1942682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac678cb)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45288d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3582f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x6604c)) (.fork (leaf 0x16a2b452825) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x104147) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x105177) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4b81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d452895) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235462855)) (.fork (leaf 0xfa1b43284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10a13d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c678c7)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101bf)) (.fork (leaf 0x10218428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432825) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10615f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133836))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631461883)) (.fork (leaf 0xd619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10716d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1a433847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10a131) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x101147) (leaf 0x10ea1b)) (.fork (leaf 0x1422744c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10314b) (leaf 0x15222414809)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xb614c2581b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61b43582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xea1b432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3b4758e3)) (.fork (leaf 0x12223c46889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2d459833) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045f8b9)) (.fork (leaf 0xe619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239462865)) (.fork (leaf 0x14622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c678c7)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13623445883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1822f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d4598a5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10a177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0x1021842c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3785f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b62744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd219c32863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf617c2d853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1a433847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x105147) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14227448821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x106a0b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d639471863)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102151) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8a1)) (.fork (leaf 0xce19431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219c32829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x13623c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d459895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc21742d84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x11218f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f470881)) (.fork (leaf 0x15629c51883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1141bf)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21c434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1be36c6b8d3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x255a1eac95d15fe11cc2be43c392ce0f0a1e7c993131e2d521e6c43b08420f2e1e283c7049d0f261d68941078725ac12b434b8696093a1dbc0990fb90ed6095812d04a90eb65a3893d03c625021d4c39b074f0ef41dc824e87370d3417c438b87860f041274387873e0e9412a43839fae3f9a179c2f31c690e061798e3286ff0bcc718437d85e638ba1b6c2f31c5909f613e8d4886d309f46a3436584fa35121afc27d1a850d7613e8d40857b0af469d4359857a34e21abc2bd1a6d0d1615e8d34867b0af469942bf857e347219dc2bf1a350ce615f8d18866f0afc68b4335857e3452199c00b1a190cc616d8cb6865f0b6c65a432d85b632ca195c2db19610c9e15a8c94858f0b1c6424323858e320a164c2c918ed0b7e1648c74850b319c16f828518b10c8616f8c5486272ce43aa4311966e0c820b5cb3302d5028659980a085ff0c4c5a442fb9596198c3f342f98866108217bc71d0e3e2d5217ac12316750bce71480011c550bc668f87451a410bbe0fe8b3e85db2cec08f802b02490ba604b809085cf279c4f4825285cb2c6452a404b968a0dc4025837885c72cf43ca8bc90f250b766468c8f05ab19945a042bf9a22097468942bd9a5e34c40c2c185167d0ace68f8b8d1a410a066a58d4d04ff06dc59f427d9a7a098469f411399fa33ec5c38cd0821733940858ce68017002c67b8ce519ce09e400582d705b633dc0898ca7196e332400582db056a33dc0898cf919ba337c6688cc5196a0b8c652427999762e0c65e411399ce339464e8b79193d002e172811305b632e416b8cab05aa326c1638c8b04fe09f414082b3057a09e40058fe51fc6306a005c00b185109e613c8c36857b0af462042b38566313a140c28118bd09f613e8c6e84ff0afc63e411385b60b5c15a82c7059233346678cbb197a32dc6538ca9193a327c64b8c8518ee044c142827f18ae31646298c4702b23112089cc6718c2318c08982dc85cb0b6c16b82b519c2338c66882e1199232dc65482e3992a32345ba8c8e85c3334465d8b7f19790b7e16f8c4304b2311216fc27f188d0b763768b3a85b732b412f8cae85af0ad416a8c98856b0b5c16d82b5050a09fc6348c6b18c6315c62c8c53188e055c62242db859231e216bc2c7190d0b5616a82c9057e31ea16ac2c719110b26638800318e50b1e63f825b19010afe13e82b518d909f6140827d18b90a06159828118990ace15e82b3187d0af615e82bf1fc63f8460c42bf8016309a15ec27918690ad613e828518b509f6140827d18950a06159828118790ace15982b51fc23f7c60b42b580163092159c27918650a1613e827f189109f6140827d18750a0614082851fbe3f7460a42858016308a140c279186109fe13e8c3904fe0a047ed8fd918210a060058c1e84ff09e4616427d84fa09fc7ee8fdb182509fe0058c2084fb30bc13ccb371855002e5998c1c801300245e3800a84db00245e2800a84cf00245e1800a84cb00245e0800a84c700245dc800a800f00245d1800a800b00145b2800684c300145b1800684bf00145b08006800700145af8006800300045ae800284bb00045ad800284b700045ac800284b300045ab800284af2ce459a8b5084ab2cdc5998b4e84a72cd459c8b4c849f2ccc59b8b4a849b2c9c005424b960e002a124ca7f0015091e53e800a848b2714005423f9386002a115c9c10015088e4df800a844326f40054215917a001a0fdc8bb000d07e645c800683c722d400341e19166001a0efc8b1000d0766457800683af22b400341d59156001a0e7c8830005073643a800a838321cc00541bf8ed2001a0dec765000d06c63b18006835b1d7c00341ab8e5e000a0d3c72d0005068e345800683431a2400341998d0a001a0cbc683000d065632280068327190c00341918c82001a0c7c63f000d063631e8006831718ec00341898c72001a0c3c637000d05de31a800682db18cc00341698c22000a0aec60f00050566305800282af18240014155800e181c0024153800e18140024151800e1804002414f800e17fc002414d800e17f4002414b800617ec0004149800617dc0004147800617d40004121800617cc000411b800617c400041178bd6002208ac5e90011043e2f08008821b16dc00440fd8b66002207dc5af001103e62ae800881ef11ac00440f388d20022078c4670011037e232800881930cf400240c786760012062c3390009030e19b800481830ccc00240bf8662001205ec32f000902ee196800481730bec00040b785f2000205ac2f7000102ce17a800081630bcc00040af85da0002047c2e300110236170800881170654002408983220012043c18f000902160c680048107062c00240818312001203ec187000901ee0ac800080f30554000407782a2000203ac14d000101ce0a5800080e30524000406f818a0012036c0c1000901ae05e800480d302ec0024067816e0012032c08500010166040800080af01f4002405580f60012026c0790009012e03b8004809301d4002403b80e60012017c071000900b60378004805701b40024029805e0002013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d12324c373168919163c68b3c8c871e5459e46418f1e2cf231fc26d165118f60048b2c8c771f745a0411f823e2cea31cc707167518c612d864e8bdb1c0459d43398e122cea196c70316750b263828b3a84f300242f64045808a2d12069c33901a634140898cfb19fa341c38b8b3b19ce33ac66a82c9197603ac65e40d38c620cb46738ce504f20cb4672863101a60b2466b8cbf0656080416e832305be17bc1908c5116d2314a13cccd119aa09e416440d39976034c65e46379dd614ac77646359682198c56587450fb907960f28b3c81c7039c071824e88ff11fc1274125824a2cea2f7c5ef18c90cb61968cee895712ac7d5463389563ea2318c32d19e10b7616e8c9084030804650462f94e22972316cb410cc218ae5a088130fc1185e6e988171ba918565a088110e7a1f92309cb4116aa17ec40a87e08c233bac4b68eec8c1f0e9c21b84268c1b001412a460b9c1e0b4470646099bc2374c6ea8ba086eb0dd45a24607830613aa039cb4506f22d9c1ba407180e601c41774605861e0f82301c30f168d1806031862b167510b65a485f908da10b21fbc8f507ee22a427445ff81d2174414e4205840a2cfa2fec17f167d17ee5628abf16a917e65a48acb159e2d1c18784b28bef10945d7841e892f125c5aa8abf156917d64b4896516a917ce5a4830b09ea12da2f8cb49061e161c259442d956a243c5a34333885a112c214432f8cf21162193c7710eee094a168c2d110ce2cea170c2a305250b6e1198231049d0b5e33c8700857f0fd44b68b46857b1de43bd8252856b2d2423d852909650ace12c861684fb2d24279846c821701ec05b824e82131d3c408880480170acc2f8827d057a0b1c69682bf065e0c9c00582b505ae0b6c6868cfb1a1e32ec1708109197a33f435a8c8e82133254654810b197a32ec67e8cfb193a327c08486df1675042e65b8ca5196a332c66e810b19e50c9e1938cc50666044c66c432f8666044c1978cdd19ea002c68745f18502355a159cd6b1ad217c46ac82b31ab517c61638d2906b20da419dc2811aa90b1e19d85f1065a33d4163832f19bd17c6685832d19de33946738d0919fa2e2467d432d858e336c66c82e105930a1466042c7850a0c9c6634285865a17c42f982c7059217bc14245f385ba324a2f8c201194517be2f78b3b18c218ac63145ef98c2018c63145eb9c36001c70e45e99caa001472b45e7968a398c1a88e6488af179c59d8f1b08ae3c722f3cf1b13763c722f1cb491efa14ec7bf44ab89562d222f0cfc704da3f22198cfcf00123f42197c32719960cc410082d7194d0c9e19785e105ba0c9a2f0c2011949177672388a91c91176659f820f00a60ffa100cc9d0cfa327a0feccfb19fa1c9c391825681032cfc0fe80810401175e12b825f04a9172600083490b6d16f647688f70c4e16c412b88fd16a916c647d85b08b772c345358a568b7329cc5328a5a8b6f0c1417e45b594ba2fe452b45b38fc62d022d8c90104ad16be2bb85988b5b1a4430e86168b3b1a3c348825287630ec45a24599918a232c21044ff9ec213fc7b145958fb62d022c9c3b3075609522c4caef13ba2aba2c0c791167915de21d8b448aeb1c4412b457381d2114c21140c7968a0de40258b49097612cc063808904a902f605e82548ae3230c46482528adb034459d406380c62cfa2b5cb4908ea12d42b0c4f509ee09522afc0d501b2093a2aec93d168d15465368b49061e0dc229dc53b1689153e0b2846c8a972d2427b8165096d15265a484f702ca12e22a2c2cb0a870674200454189da2e44273453f8252095c00283b4862b2d1c1fc858b062a0f7a298c7290e562d52297c7a50f422d52296c7a30f522d52255cfa51f4e12ac5668b468a5725f44bb82568a4f2e3c1014523891e2aba28dc9e113be094a28bcd871b3900ce0198b448a2b25845ea895a824f049c59d4511928a2d1a287c96117ae257a24bcae3092d142659f820717220ffa283cb3b059604a2281cf9104ca3e4a280cb9d052513f659d82c5025113ee1618490897f229c57784be89df04a459d412396762ddc09144df88462ed420f44dd9d7e3b4a26ccf2704c63ca2269cfb109a5135e59d82cb02450ca62ad8328894b12947dd44d3894a3ee21f2c3e5168d06c659e879103621e3a254caef0951133e2c58b5289971a3c32744c38ee2123a25fc48f12ad0f961f28ba907cd12be52d8c0f14b112b67b084f91ec512ae7d2858f1f4d12a64538956894f25e45aa44a59f6a099c7db44a3924e0b9a24cc4991675127e3e487c704a5123e493848e893b2c4c59644998e022f64381449795da2d5224ac1a304ad124e3e287c304a512461148290891f24941294207840e2cfa242c6d317b21b420d0c1a104ad11e65708aeb16a911b625b8ba9097111ae4af8c0112b10f261e48b4682e324b43e2869b0c9d0296165829a8143099c1fc85bc80330b5459e800f001a2d040508745014a05ac00c817088d30d1c1a0824e813b02743338b4688cf2d2425984bb011213d412a4465967e060c2a682ee86970d4c1a541d992ae07644ae445995e62002227c25d0f761cdc39844498306138a209c25d0e6e1dc43984403914a255a200c29b173e0a521ffc201167d0ff6424884f16a90fde4788bf511e90f765658acf07c106ee2e7823103760a421edc8cb14ee23b21ebc3bf15de) (ReplayFast.packedGroup 6 0x1da6331884d0da51d9e15082b908010ade15082b7052d1d9659d80e9059604922c7cadd0b1e2d1a3b1c63b033216ca06dc90712062d5206bc0d701b6093a3b0c74f10111d7e11486e883db2cf40f38b8b03d91d763b9876f04a51d6e23b8475049d19263248ba706ed1d6642187558eea20fa3a9c58f0b0e2ad2374c0dd0dd1149e59f852707fd11fe1a680db037111f623e847e8e930c0c3354747806a036c0cf865083d705940f54743968a00e439c4741860e19aa0bec17d0ca91cfe246848b049d1cee105820f04a91ce65a2830f0a720dc239ac4830e63161c2be4605968e163c5a48b47074e10cc30246e985860a8c0ce829c8b1f163c5a446df967a010410781e8837300dc0dc86508dbb1a8c31846d98f622d0217fc2ff1689156e2ad8ee08d973b1c77046c79d8e3b6a361cea11d6d1b0617e8e8a8bd739dc74545e78bd6179a305cdd91bd917be6ec8df28bd30d746e145e39b5a370a2f0cdad1b910cf619e8d9c80bb01746bc45df9abe35e22eec05d1ae5175e6af8d728b4f169436f8ef08b4b156c36e8edc8ab7156c36c8ec88ab70db43658eb886db0cac3058ea286570bf42f48e8c85fb156c17e832b06da38fa2adc5dd1cf10bf628182fd0d8e3812281c5030d8637ba281c45b0d82376a22dc35d0bde37121aec35d0bc636ba1aec33d0bc2367a19ec2e906ba3622174c05d067a35d2140c25b00260e2c174405d866a0a046b04031801e003412c805d08d200c206ac9b708b5024612d80d5012e089c04844cb876623fc48483ab0bad12ae493865704b61ef433a84ca88c72c8c518446188c611820b7c55b02dd0e0e2d385a48147169c05143258bbe0c92142c2850dd10b761428ceb05ba140c6814335850a0cd41c18cec86ff0dfc25546e386fe1b8a26cc4d90dc51cbe7ae8f6e8e5b3d7c7b6471f9eba3db238ecf3d1e9d1c6e79e8f4c8e333c2c1b2470b9dd23bf2384cee71df91c1e7748efa8e0b3b9c77d47039d7e3b52380ce971d591bf674c8eac8df73a5c75746f99d323aba37bc3571d050bce6fc82f28deb37ec17946f39ba23792378cdcf1bc91bbe6e88de68ddb36946dc400b80163652375c00b1b251ba66758334850b1ba41428cc28dd332fc66b43319f7e0cc21b4cfbd06610d667df8fc286773ef47e140d381a635f216fc0d31af5002e069800b1afd0b1e16f8d6281a71ba419d836906b2034c1638d2a8dd30b7c6b346e585be3592198cfc1066112967d984a489573e8c25546e39f4212aa319cf9f0c651b867ce863286ff3dec1bf44d99ef20dfa1becf7506f90de67b9837886cb3c641b2435f9e2e0d7a22bcf1509b2115c79044d989b23cb236fced90dbb3b1436cceb50d973a7c305ce890bd3177473a43579c8a0d5a1a2ce4306890cde72083368bcf38f419545dd86da179c2f48e3b0bba392a2f4c5e91cb1179e2f38e6685e7382c17943239c120c8a190ce07064117ae70182fc86db1b1c1b685eb1c02182c70845eb8bd6387a363cdeb0d87375c360cdc10bdf36ac2f1cd9b0bc336141aecd71067b0a046ae43359a020b72140c50305020d7419e8d2319fe0cd2140c2811a9d140e6748383997e334a100cc5304010e06628820086630e0419885e11f990cc61988fd487030e0c1c085e11f950e061988fd286ff0dfc7c785e31f090dfe2818f9886fb0df47c685e31f050df62818f9686f30de47c585e31f010de62818f9486cb0d9422b8f2486cb1364798435f86be115c791435f89b23cba1abc35706be1774729435f8bd239821abc5e71cdd0d161a283570bba39421abc5e91cbd0d162f38e6c866f0cdc1a285dd1c9d0d162f48e5c866f179c735432b86560cdc2ee8e4c866f17a472d432b8bce39a2179c2f30656182c70c432b8bd6389a191c3810646182c70b43238bd63892190c37f0642182c70a43218bd6388a17ec37d05fa182c70942fd8bd6388216fc2df06ca034c693835685bf0a046a942dd85ba0d7c1a283371a490b761408d5084030cac10082dd06460b7c19085ee817b00045a28379009602f417e453f8cf22cec33e86710a7d0dce01d8b45025a015409c8373087a1b5a2d6c3270ae2094c31485ac8b6f000446585b7168909b61368b0d165112ee5a48acf1596180c25d415b84ba11dc0b0815a8d7f096c06580ad01211aee12c85ac8a9f2d2427b854e8d730004182847505f915b64d489b7136a15b4213449d84ba06bc0bf815a8013002424e46b784b6132a0b8c25b02e11ad65328a7114b504a659d804d005a04a2357c6d5179e1b6a348c29317320a5a347cb410fca2f443f141238246049a236c46d16911a363f08b408d171f7c5a046898fca2d02343c00710f11a163cb8b3c87c30f845a3468380022212340c2651509099e1338b0a8bcb09b42f2467f84be1a3233dc943168d19b649f8b4686270614189466b80020bf2334c941168d191e00186468ccb098c4e344b389662d2232ac25d02b50f7e1ef8b4687c70f8c5a343e987d22d1a237c26308dd0f9e1f38b468ca7096c048437186e22d12328c2590061080e1018b3e86df0dbc5a2433f800a0cfa327c4bb169112c62588b48896f12dc5a444b5896a2d2225cc4b91691158e132856283ff07fc59f41ed83da2cf20f3c1e7167901fe001807e83d307a459e41eb83d62cf2326c25d0e610bae00382ea8c970de45a2437786ee))) (q (ReplayFast.packedGroup 6 0x2d24436807901322cfc5a082a1054e26dc06e82c3052206bc0da8029001229dc2ac8183022e163c5658b47004e167c2d080c1015e02c41f4886309d103061278091012e19f41f2895701be238446987cd07ed009e5658b4714ee156401384e309d6005404b88a901820c44302832506c60d8208bca770306156416182a9111a009c27188a916822bcc22c883712ae2cec39887f50d7e2d1c333868c801303741618291005206bc5a08b450692093c0048acb168e025c302400981ba0b0c1488b45069200a44db80090fb2229c57783db106e1f844ab89610312065c3ef8256801303741618291036a09fc25789b7030622340048455022e2cec27188a908b1002644681830f1e0374161829100522d141a482a3167a299453589b701ba2bcc4358837001215f4398857f168e214c323844d04560bdc4b4895c8133026459f48ad95d60022455c9570fc225840cb825690c7037c3e6445995e6027633c8956813321b45a0807905462cf415482a1054e2d2406e88830f2a10944db84210132163c5658b47013a15645a2834f06920c3c1ee83e9012e037c12781af05220b3416587cd167619e422c409d96822b2c5a380dd084a26dc57988630f2a002455f8ac508421f845a2834f06920c3c1ee809d012e18541278257035e0a441658b3b05ee189c48288f0912f12b47b44893869e0d2443d4891910e1a0a436c0dd00f21a4459f43b387660dba40ccf551ec91f566c0821d1b051f2e6e988191ba91e7e6b785d68f2714d423146619682204c33082848eaf2d04424880f0d1d118e2c685e485bb118c3ab428596821a2c5ee868c82270a1408982dc8edb39ec74744959b021e7c6c142fb8e7a213417d42139b02084c6c141f7967a095439d803d03d9026606e88830f2a10942108079168a0d3c1a4834d167e03745798893106e26dc24a8099114e29dc45587d881332bcc3e588910ab203744db8af3106e224c24a80030d220a8415382a305522d2404c867903ee29cc59e8b41136e2bcc00488370cf20cbc31389570f2606144698a6b07ee21b45a485970f9a11340c5876d065907de4ae8459168e13dc2c3830f0fa9026606e8af311261a4415482a3169215644db8837092a2cf45a082a1054e002459d844d0596115414881af049e1f3422c867d0ca6026407a868d09de2054407860103ee0fdc0ca8901031e225a3e5c0dd15e6224c4db88630fc2095c45681b705220b2c59d86790c4e1f2c43948ad800626dc5798009106e12bc5a4853b115a2d2429d80dd0d220a8c59e8a6514d62d0415082a7136e1e4c33c822b1676161c187844d08aa2252456cb470b0e0c3c1f0809b08cd22ae0c488ec912f1f742c0445995e611644ab818511c2234c1fb476d8322160224acb410c8e1db424a8b470cfa2cec14082cb049e06bc14848958f9a193a3c9c95d0f26201a449c86b0d222cfa448ca4514822aea447c67504a522362d0859b106d222e5a08b3d055220c439e81bf0c85222659e873d0f3e190a442c96b0cde2572441c43b168922065498a8f14ad21fe19d836890fb36a46d8487985960a5240dc3270e65068e6e9881b1ba906660d181990cd106b640381ad1001002653c800890eb156459f42cf85760b3c3e6410d86b60d54127407981ba2d1421d87e3084a10841a78349168221ec03c8af3000620dc565858f168e2d2418783e100ca026c12780750ac212d203ccb41136e10ec06e8af3106e1db4565858f0cf22d1c5a48b3b061e1154226887507c20fa4299853500ca093c03a8079096a043443c8b5290f70894113824e90f3214c43bc2bb052921d62fc8acb0b1e01d41f08065049d21ce4788bf311e521c639b825290df0a8c0ce829485ef2cec313867905ee0cb2436c627065e23d40c288a909c521ae5a08811106121a67618eca90cf014c0ff47cf9ea212b438f8f591ed21f3a24ac679136a07644ae8495100d218e338895d0346201a3e6c4f30f99216e4b0819712ad009e2ac84e30162093c014802705dd214e15382a116a5214644d867104ad1cce399864c90772bcc33c832f035a201a41bcab5181e2aca40fc80f103d1d86408876090632d0415482a30b661cf459e48298a8e2d4a411c2570786208644d8962903f20545aa48099dc63bda049c0930ca51ffe77b8f068fef38dc17f8e388fe30b2c3f6c1b505211f9602f8746863f0c7c335418b831605b419647e381ba10ec210834f06920b6a3f0c89b12c207e447b47df85b61a441518b3d16820aa439e85b31021191e323878587862572323cbd70ce21e2a1dbc43708410636320818d0c8508ae34882a3167a29ac532867d16820aa40a6814f0cf22cec1658291035e093c329809d01ea0edc34684ef0f0a1e0440a880f0c021f742fa85b10cd208ac32347dd94ca29ac5aa47db9e923d647b447d9914e29dc47b47d5968e0f841f4809b057f0afc12a47d19f0e15647c447cf89b20df425286e10676134c1b447cd89e22d4a3e5c18903260cb23e3c2a30a891e8640982568f330b345a9479786b60d5416d4795884a2ec42104793901e17d20d0cb3b0cf225740ec81a10c711db63b68813100d1e4644d82568f1f13c42a384ea8f1b204c33888068f170f0c12b889b12c11e2632b86308f0f037421b84248f070a445cb82968eef2cf439e868f10211db60ec88071022095a3b5c6750c61) (q (ReplayFast.packedGroup 6 0x283c1738a93155a282c277806314220af449b82b31682198c4228619037a1e2a508c291168a24340d78b3e941f2cec0748af3121e276c59f82cb141e2c6c4a48b40941f0a440d7890d168928365048b4094170b2c59f4a09921e2b2c503c7b110c528164878af312b927e648789f8940703bc1274a018c420dc24ffc4510b9610a24fbc0dd020d27b64f6869b0d3e27da4fecb0f15ae18fa44acb490bca22524fdcb490f262d4c3e685330c9d27e617389f093ef242c58c82e713e22d024fac4b50c9e059c29d864093e708a404c49f195961ec44a949ef9162094a4f6c99512162c644c647358902120c12747318e621cd4240824e86a32d041a8863a93cb186415949e395e625724f0c4530855276e07686529163052409087ad1161276607080e5049d049e59d812516da049a38cc7190e35271e7398e7a806b03340cf8034875f0ebc4e38b52939327243088b4693af26545a349d59de6274e49d8f0308ad27466c0852d1b05273e6c0821f1b05273659d806109ad272e42f883e93933bac1fd8eec826733f467d81330e2e2cea3ffcee30ffe0d7a4e3ce9b07623a721d7ce9d1d360ebc5a249c59d362ecc74e49af935e270e4ca898c87b7229c1ed49c188662d1a2c7c58f16811e263d786770f110f0634d86570f5e0f022cac1a50352093a1a8cbe90b2905161a88b4482831f340a081450ac126fe0628254937b36f430b8dc71bb91f6e1be89390fb526ee5a0884d0c29269e5a088110509269643681ad0341267e48e892104a50f0649086770c610d861e0830306820d824cbc0370abd264e01b83708c13378c3048dbd1b8d0a6614c8b7d0521157e127855f0ca11f2e30e82b283471f2c0d182568a0b14145a9498f9ba620946ea4745967a0a8c0f3416782ce1d1459e498381960334127494f9596253a4c0cef71ed23c1c7ac835f0d6724e47a446b18d661ac41294979968e0c344a849758cfa255a4b7c56104321f320b1cb4102c2058c59e88430c7525563e0895395e62aea4a8cb4707d22dcc1f1494f968e253c1878b48929f2d1c22283e89003217c40049498f722b2c55d4947959618ea4a2c8a50d05250e59f820316da08124a0c2d305dd019e17a8067023d059e0b38b48927f3a1c7538e730bd524f621b83bf0f291a96352876a8aeb1c3c2ba42c987ba0c3c5a4413196760b245e98338825f04bc0988b5282eb05d432a48c18192095245fcf510e3e136425283811eb23da41be86e109a62c7445f47cf874e0eda336c26104ad15765a38acb0ab914465a385110cd90b1e1788d6f167e2cf46ad8213058e35dc6c5438187021f3a38cc8c10e310de61c0837888af230422b46e585e21b922f3c7f70bcd0bf617887f704020bf474843378fee0cda1a2c7f706891bde3fb86f685bf0bc416f47d185e20b1a02ec20105e20172069c2f101a50cae17887f704020caa360c20105e21fdc36045e985e208042f4445b85e2080422d45a584021fdc17885a486db080417887f706da3ada2eec20105e21772281c2f10402140a19ec2f104020cf2174c2f104020ba219ac2f104020cd2089c2f10402044a1aec2f104020d746e446ed80161bb22adc2f10fee08042ad44d9870213621bfc38106fd1b8e1c086e286fb0e041be471d8fa21c7238dc7d10e350d7e460835e86cb2304786836492771f4479c49398fa23cea49bc6990d3a0b9a289c5130a7612ba499c1af0366093a498cb4904aa158418584b4904f0a645c2829a904b209c4128256925f0e842378b529233246448d825289973a6c2658e9c925b2d1401b86489257176c58d8690921b0d241a7824e92031f045798aae91f319c44ad48f3968e10dc1f2471799fa1c5c67d48eb99761a5c65e48e98baa0e6a471c1b511bb0b0c14c48db967a18744268640874708041788d6f06790e861d083a316a5231e46388d993522632311c6230c360aca46bcb3f0586060c10247a39b02084c3d18b3c91ab129437084d3117d234e4018be91001234615e8a548f671ecc5a048bd90862d02375c9b71352137a005c2f10dd623446b688cb117a002a468c2df0015232e1098d588fa33ccc4f58f3485e32d2468f8d210fa20bc45a047d182ce2cf21c0c7d1167d080646582010c420e02465cb3d168a0e04023820091833c441928f0e917f3f1419848bd858e034a339c6a50ce618c245dc0cf059621ba45cc0dd076d15662ac854d14b122de0da81b714ad07ae10581ea8f8f033c3e348b595e2277455d48b3886e10aa0fcc6a50d52094a0ebc1f903ae2562458c2530a361d4420948af923e218a441cb3d04a60c9c39b818c806b00d4328432d830e0644196415982b2055c2f6486d8c7205dc2f6486395e620da425c2d50cc60f9a38ac7130e2a2d522aecb4705fe198c2ae4511979e144240bc2d50cc60f92028c03300a21942406c54d0a491ade33986b68fdb229c50947df8a762d22333c5390a762cf419384ae8b431c4c42586da89330c1c1b04447967e017c59f8557030606cc177436390aa213414a819d167906f631d81bd0d190d8618e866a864b0c942238b44864b267c5a342f79676189c0cb42a980721942115c0c907f609520c9c193031e1b420cbcb3b0cf2126208bc817050903065788760815f19e440640998b3615f203cc0ad012100a60548092804f0b0c3f6400981ba220c21284210f2a) (ReplayFast.packedGroup 6 0x2b942694b1d92263aea58bcadb1b45235656d8da08cf7244c75e4651918a23520f0c9b50c5223b20c9c1930786095c0f0867a809f013c32843c9837a0f22214c421170210a220fc45301d2107a3d0c8110f4100c601c803096170c941b84b0982c21952073c03901ce00c2583c03914fd23660b3863a82e705cc32a48d5932a2c8435088d886db2c84350883e86572b6c48980eb06561b0c574836c8dc72b9437188d48dd321ec3744b05800e2d4a581c8750a9a0b92580ca4f06dd17be2f7832095eb2cf40218af495f318041774af7975a0dba57acb3d02c2079629c81e488fb217c1a5c7ab0eb101361a5847c805700ac026850880ab01bc02a89be95db2d1429c836e95d327147434ae59f5a2bfc7d749139d622b9475889131d652b965a383bf1d6518266e6860895c72cec2b08067089a2b7e22a87cc95bb05840be4adb9b2e1ecc6cc4ad981ba10ec2104ac788762b1a55cc5db0ba22ae23edcef70fb52b563598f58932711144c94ad38bd6182e30585e68c432d241878ad2808f18840238b3c8f270a943c94ad38b0e193a567c30f096107a639d816503d12b360d781b307952b2622980d108452b1e22980d1084d2b0e2e888b89583256c5ff8958957b15c443949c19252247c48789c1084d23ae0758b3b19ca1c5c1744335866a03ae65d8cbd11d603ac59d4aad91623a4a3edc26b0fb52aa621b80d108490cd619a81130e2e339a39fc73f093910e62258431084510be217843895432d2412a830d08cd2a7e0b38688953b3a6c2c98e9c95370c846ee8df0950b3a6c2828e9c944b2a1455747f7969211cc2f845a79692059427b84b088af18ac51242f182c212ca036c3e100da0fa20c0c18102b50806525845705e21fdc10085a71e090c8652583208bcf292c2f3432394960c8a37aca4b0de90bce52582f28657292c19546c194961b021b6ca4b06d92a5e5a4858708e6193a544caf30f622aba542cbeb157126be34a89ae88db2d243ad856108d92a0e2228b4688fb11f429485248f872d0433187c295030b0c1484a7f81ce016c32845858b0a17922e7c5cf004d254e48f895294fb2b2c4878ab294f72c7c48f8aae94e31a4c422883e90fb3784304861710f929be00185608a7714ec4f584b2904b20945a048e395fa19dc51f402791c62df401347a79b021e9c6c14a6d9136259c2874a699d36242474e416782ce2d02442c8850f15299e002825694c7020c27640898112193a224c87514ee1122530c5391691297e3dd87bd04a5296e3a8864c916b1ec445a4a5392522aba528c58f0b0e2ada527c53b1691119659f82c3036a1192525cdff10aa37f2069c0d31ade35da524cb410f722b2c3318167108a18ea064c3bb076d02fe450862904a502ee05d80bf07cd030e06480c307cd0c6618c866a930722a418e88ec8893166c224428193060a02523c6a30d4e094a521c211041a2d4a318c6590c6128fe4ab8bfd12b126264c48145084128f64db89b5083e03a459d4a3994be2f9452a4a3796822b2c3d8828494632d14219830f00951f0e5a08acb109a1eec3e14a2d805601340ff4a2b81ba0a8c280c501052910f621e8b449453114c08684de89130d0c2444a2795f218f2512c1bd04ad288616882c3100d1d5658d885f0d261d5250fcb1b057a217c501c693107d25c64928402894f25c425348cd919a0aca35dc1470d7510e621c8b52891310cc2144487890e122444549f5967626d40cb46bb864e1aea4f8c61d0db523360238b448de7233446784928ddf1bcc3778dd31baa372c5d08dbc92731a8c35382e68eef2cec67288eb02251c763bb8b408e3727d45a4436586ca1c7219bc3650e350c86190833685bf0b7c6c740d381a6364238ec9390e39253e49c8f4a86af115c7778f04868b0d143fb83571d0924ee1a28e8091630d1473f445788ae24ea1afcf0906bd222e0768a028d2f03ac34b8b3a90ab21545a046ad81d61ab459d46a58546222a333c5290ccd181656586048933242c32d86a486ab0d541dc8498915b243c4f847e38b1e253a0f5c1eb16790d8e42283628f6f2e7c3f1475f8a5214e429d8b3d0eea16d236ec5d10ebd0d4e3db865b0db906e61a981b88c0f166c3034281801a0a02245c14b116100d602d803486c3122c1b0466d92421a92282c8ff0b26242433644ff9ec23d8c27f85048f6b26cc456479388861e4a3b7c7b50e6e1dbc32646498c922d1204fc2d51666027a3d1c7a31b05177e37285de941b0b4442f840082e3196433b817087a72cec055812480c7018c1e98b4087b32d2429d8a0c87a71744504406380c60f641e98a18943b233c466825294372bbc55c4a19936e26d44d48b3b01d2109250bc5350a662d4a50acacb156928465798ab4941f1ee45584a0b81c2194a4f6c0ef08411f0e39b863a84d73c1c1af426984d209ac210461980be1942031c063118a0f4c1fd83d900c605143e185d10842243c30c47c3828a243c5798a050cee19e459d80e9084215c42ed87c313d22aba4f1cbfb119e0b9c557461981d22cec33c89e280c70f641fd83d313da018c30c8a0a941b13c43274a0b940a19e459d80e908422d045048233046224345a24619973e28245a0406384be0f4c037806900da0fec1ec89ed121e2bcc50289610cee19e403185d114122d02031cb3b01d210845068b3b01d22284579890f13b6)))) (q (q (ReplayFast.packedGroup 6 0x235216bc85f05ad1d3659d8081160d1cce3a6873287a72cec09583d28df710ec486856c83473a1c38086fb1d363a745348e9311fe22c40d183239bba0c8a3d7c5e3066a1eba41ec8b117811f9e0b387e6907320e441e8a5497c32c6c4fc41f7803a006c00f81f697bf3aa433d432f8c16185c5a041ab892606ac197486f81ba21ba5b0cb6114a92f762e887b705c123f611980e10f0523ee47d88fc97b710ec2144431886211342124bd988621f325ebc23304620b6c486866a976719e44ae4359874e2eca198c3590661256e4ae8bf312b52f5616d8bc48a6314c45a04bd38c0219f42774bd1819a0f325adc2db05c114362868cfc8bdf17bc30b415982b22d6a1afcef306bd2f160678bc4979f222c27d49e181a227825e6c93b1d251b0e77a835e845f08bc35f45318cc621140de40fd99fa14c467d40f381e603f21b4c7ab0f421f9a06dc00701b50cee19d83688a2f145c2f186c2970727645c149bd937a0c825e5cbf30f7d2f261a189e0978f00c41b082da8e8f1d1c1e64bc5854606745c14bc38226175a5e0ce93177b3aa44c94bb99dae1b1a5dac3bb176710cc2144b67815a194a46ec19d11b92c7616d85fe8ccb16c4332498f8f5629c22f5cb65163a29a42f5898f0c152c9e019824e93cb3b9477b472595f618f2269cf6509a51996392866492bf25ac4af46318d3218c23aac3cb0bed1bce58c86f312a51cfe34e811b13c91c0e11880130e7d0a06009801505011bd64238754868b1bd41a242f385e60d1237bc6f50ded129617986f686b312941ac433b894a0cea33dc67b0e052c5e33d8ed0932719ec76742df85be2c5a069c0d3162d0c8e6fb832291ab363446a419383262d1a38dc0e50e35245e48a8b268d77264c5a245bf82361aea11ac7b304690abe42a82ae86ab245c5b342ad8b7e0ab2188c47506a906a6454831082d7059c0b54031835200c23edcee30fb52ec61dd84370f29200633c8800862f0c5c3354b07876a0bd20cfc34f033d08b6116822f12190ece02083b2833f067c58342ab85563d825d7c7ab107d2eae6ee85ee97533b5c76f4ba587760be25d1c751065d2e863a887ad10092e764d487d883c3229c0f0469b8d361a7c1294b97886e0e9c3ca4b918cde19fa5c7c5170bc115ce1a185728d6f0eec244437986fa0de435b4b2d932a1a5459642c7858e235258ecea716392bd63f7883e87031acc1c041a5967a0a8c0d28af4971b185c6ee410f821e03f607e8b52971710cc2134b898be609525c3c90d05512db659e8b450a720a8c5b68af512192e163828b719dc62dc23bbc777066a22ec668487f9e8a0df47aa837f1eca18ce252887e8b0733f409c8cfa89a70dfc1bc84a50c660d64269833085cb277417240e59692193c5c584b48063039401842ad8a6e160c1564b8385960a72156c43f055a179256ec19b15b9143667d813b0a192e062ed85d115962ac25bfcbd302112df645485c896f70b4c08f4b7980a60bd20dcc20d03712dde4a78f5896eb0a7c14e49039d36240c74e4b239d363a745348b22938b189c09847af9ab62cf459f8d6f04261eba0f2cb3d0546079249fcb1d138a24fa170c0dd05c1079659e804303c9050e0a1814096e7098412a4b719dee1c6413586b3117d2dbe6fa832296db2d140218b4e96d7015c4df4b699b1623525b3c65b0ce52d967528b1c8f5f175c28b46738f5e19ca19fc39f067d0aae1558f6296c7145c6d94b618a762962569c5170bc521fe43f83790c66134a361cad30d852d7e73e8e8e96bb00140fe45e79dbe2752190cdf10641143609e8b528a17142c5a2442f968a0d0c21783a106ed142e3258b6b06ed140e28185e68557142c286825483730aac0f340cd80b603340dc4a47948e094c5adc62905652b5e39e868e916b2b2c45a4ad195ae2b445aa43538cea0d4a5acc9dd16362bbc4a44b578bd61b0a5a8c7ad0f5e094a5a7cb4508760dc2507cacb141d07862b881e0910f0f0c4438510969b059c0c64b4b82ce1a1231ccb3b136a19e431c4b439d36036c74e48998c3e1c443574891913222423aac7c10ea92ce612c85ac966f17d43344b35936e191a442c9b511092cce33e8a3e91f3242403948d98c9e12dc2c788d8913b227447f88ee913f227c28a47bf92d623e2318c7bf0c612cc61688298965f1c1438c4a4b864a265421049b9932a1b4a318c6770c611ade1bf8633149518f64dc863c8ca3242c32846598cb21ada596ca1d165726b44c649e58c4a0af44f2825284bf097c12b4b2995c612da593cb19135f23144d74b0b96161b5a0ccc3ad0332095a027c7b115e220da019c033009d1b0636086c2964b05dc3684a3d935228f2591c8ff04ad2b9614f8adb85720a5243bc29f10ed244e453891291fb204c408881f11fa095a525c4a509a621fa489c9b50dc319e457e8a3e84031b8426940f981f210bc5a980f1084503ae4898adb01d6080245fcae5117d0e8e56d80eb07450e0657283808d87244c36142fd95b603ac52582fc8e07244c38144dd9226137202ec0eb00b91b060758adb0d8117a60758adb0bd1116e0758adb08b516964898adb01d6292c2d245dd81d61772281c0eb15b6140a19ec0eb15b60cf2174c0eb05d1044e07581128a2f2b6c28b435d95b603ac1ae46ed95b61bb2005cadb001636946dd455b92262b6c0758a4b0ab5129657284a489a7) (q (ReplayFast.packedGroup 6 0x314c5a2830f08661d7c1b880470c9628c441580c517ee2bca062c9b5168e10cc1f486af00da0314388870f0dce2dcc282879111e917fe2ff8a711681315e4228b408bff0a1c3ba82bd167a00042ff888a98a7163c2c3831c86bb09ec5a380ef168a10cc4f489e706ba12ac5a04b0b89562d021aecb4506ba16b459e80470e71291e5a2844500861ce2467ca47161520064008b3d0de9200613d8b47050e2cfc2ff8311111517fe0b0849c84f70a2c143827b04e6233c40085ff167520061438c5310022d044228b3f15ba222c00084ab0e952e46387896b172120065a08c5315e61eac422828b050e0d4c40081851612222c000874a98ab054c0a8815515fa227a629cb3d0de9233e4878b1b15e628545a041a18e9e06820b9c15f02e50ace46782b287570eac5a24c13854e0a722f5ce8f16ca17ac74e4b3193d2287a124c8ed049223d216bcb3b136a0b5a4c7cc131662234a06cc0d9006e263a201c67915fa100a12fc49504be085a4e5c7c11395314616d857c94d30d0c5344c4f88aa04ba626c77504fe2a0459f4c4b84fe1dd459f82c305351b8621189b70dc1179615385e4989318dc00182be988f0f0c44d890b183d311604a80a70ca50c362a7830c9423163c2c38a10988729cc53c881e8a4b0d3429241ef841605940f74c298b1e159c55b4c258c3618941594c218042132a2f6cb3b05a219e42f64c0d93ba29dc52a4beb86860f6a468c9dd14ee23425e5c4d505dd286e5778a1b17d62aba2f5cb650bd623fc74d4bb993a62ee477a402790f6009a5cdc67112d62bcc4878bcb14092d665a48473061b2d2412a856106192cb62c38b4895632d141a68a30948f1b6c517c047168924d6247858885272154422829285bf0b7c6c080d30fa2356c6ac8b9b1b05168e5a484f9145d0c5657985a285ff24d417f83df062a309205ac0b5185117be2f78b40873b0d0c1ce4a1f92162cb23a5c7c1143d0d7615e8a46829305243a5433d867a0d724c7c01118191cfe19e8c20837f06fc59e41e1828e1cfa08dc11b03c10b5e16b8b3a9223217c4c747e5921e2d6218ecab718022ac2065c3410639024e065809286b70d6c3f2472590ca1c92318c9110c610d4e48883528e07003c38142bf857e3baa3a1cb4508661d0a620c5cd069a2ed2291c14702962bbc2914acf803e006c10b4021804a008410b411785aa2b2c3d8811691af2cfc0ce88d6816f163c56585f9168e2eec56740b1816202dc271438196923d041c04c3f8c223b0c36345d98bb22d1a04ecafd013930f6130863690af2bbc4b0463f90ae18fa243c48716892e4e2768b9309d10c3618680e498770ca40d442bf9dda272415f4c398baa22e2243c91f1ee20d344878b4712522d2429488e9090e2cfa61bc08505d530d65a482d5013618ae2b088d8890f06d42ea84871019176618183e0828718ac5a04141967e0b2c2ec413f8282050c09f856098672cec229806100cd30c63f48688818723a45a240bb818602ec274481b968e10dc04b83e08e971d2c40d4c2f841a086c171462b8cba18aa10ec20f043930b6162887b0521078653b81e098530c1c05880bc98172774614402d840a00b41774b9598162962158cb9503fd0abe0368b6b07d1028e15780a305610c7618e86b8985727ac2e48b488e173b9438587190e3e1364198820106fa3da47ac86b304d62ea477c4c29963229dc4628a388d5f1abc36d86d505aa0c941f04a6394c6138a613ceed1dd62124427897b92e625ec5aa4bb181ba2ec2612c3f116a5308e5a482550616119a610c35d0641307e4d4850e94df29bc2a04c1d92ea13ba60dcef513a522f616a88bd0c75100e4d68402928f251c5a04c19967e1cec12a8179128509460c182d304a101f603e82548127029c04942f185e22d2260bc06d018d30562fd8aba9827217c4694c0b9816295a2a1c2a30a8530461278469181b24cc30c4bef967e06745f7479f8dca2cfc6b78d770f3d21f66d88dcd10f91b5e33189950dad30264d488c5114e23b25c6c9b7135a10921f5c30f07d5291e2b88a4686bb0cd43728d7716d236cc1ae8b8d168106e60dc8b3c8dc70df43714c0790be20ea2f7c45b0bdd30164da866f12c52dee59d80ad16f52ece22a844d14851b8e58d86e28fab26b45d942179b02360c59f87d5042d01f603e80851285300e3e08aae97ff2c6448f8588843b08742c04bfd911621ec5404537914e26d447644638a6e118a5fdc5c30b962d4a5fbc3bb14a52ebe162887b0f05099e2fd826685832cec2b087cd00a60b0409a82f496572cec57f867903411e160d687848d571aac5d74209864a10a2045c90b1655020e04184b5010a01f41044089811212ca041c08b01060822444c88907fd0da639e8368963b0b2c58e4bf583b21e82583c2d1160d2ebe42f8bae97e71aac23e4a0390be1f045014bf189ba1c121cec43b0796278216cc2d904f10c6e18d839f0739068643681a097df290c1024bed81ae10825f4c4950f4e095a3ccc2b90f3104e609c85608f7f2bf43df489f8786227c12b4be390a60a720dfcb410e7a190c0df868e9783236c1294a03908e280a508c7c1142114960da85d50a49085e10b8254942b1ee450a48199ea212b440c426784ce2d52583c18505dd1e7e3cf88cb16d1200e401880517d929a622884228c47188c12946758cea255a3cfc5df0f3e) (ReplayFast.packedGroup 6 0x317c6318b3f0ba21a4416188a714322bbc1ed8601147e244c33e84ef01ea194a631c90d069e0f2c62f87e5168131864d488aa98bf2d1c18785871035316601f864898972cfc03082cb0101311e59d8ce50e2e177261ecb69119602d2606c48f14352f5643d8c4a92bf2b4c46585e28cdf19bc4af4ba7936a28fa5b3c5d715a523ee47d87a0962f0e9c03c44b989722e9c25a48c18c42022446049939b8e0c8a49fc1450aee231421440b5816a23546b78bc28f3f177c5b1893f1ab11bb6376879e8acf178437286ef14ba3032251c5670945017662d805c928b3aac4c9493b9d562c5a33dceab0cf5246e7548b16848324ec120491592763a52458c8b104811d0e4588e948643377c19042df85be36da005c2df0015034e0698db48dcb034c6db45e181a6002a1d1c3a30bc1178e1d185e28bbf0e8c6d94335866a177a089c3350dc902d608985de816702cc05a45958e862d120c0c595030119660068b668bdf26dc61e421988e2086205bc0b716910cf619e85ee8bdb277c4a244e7922a139a2a9c3430aa511be48e846e868f055462341e1859617b206cc34701b105260a58148833704840f0415b8336056a28cc1450a3114f648d86588887110c29e463f94d62c3c4cc863e8ceb26b433a411b8242046a412c14f10492f464d6899f13192e0662e85d1178a2f541e287b693970d342e68bd0923324645c04939963624e44e544a59ce612923bfc77f0efa35646c187d10499219e59f821d10cd1e2649387888f3f1bbc3cf4777836a0862179c7771bd231646db82f316de369c43e4c0d96de0bca3cfcc0d05e517ce4f585f2894b1e7c37b84a51ab61f440698da71b6a0b1c43e479f894a356c3e880d300161bbc6d38db4894b12946b782de894b002c6d38db50dde129437b8de910fa1bd467381130f3d16fe46485be98bb00dc0d98a7f869e29fa62dc1130dc916fe31485be94bb36f430b8a5c97e72c845f9465f9026197a62cc00b1b6e1bba62bc53903dd251e247890090af229c42b415b82fe056a22dcb410cc6251a197c45b065d1ffe7438e8f12450e067a087070e321ffc1c0451990ea14642574aff8cfa2bfc4ad49e19676114c4f049459186251260ec8ef164b05b459248ab831222aa5d8cb49168a2d1c18783bb182d180e5a48b451252243c3018c1696e30bd44db8c1c950717445d849e1967601845bd49db968e11141f0830f169118be532862e8c1b04cc2c1860d03f902a604a80a9077a089c4ed49d79d521c144c98b708893112459f42b1967e155c0c18c1105a601841584867967e0b4c43348cf8cf226b44ab48418f5621044674189831223b249fc213167d248e49f8b648cb7231449183bb13ae263217cc013001a0e9c17c45538876278213cc55304f1176616a865b15061762608cb3f00c2155c4a047c5968e243c2ae4039849e00e460846598f8a196261ec67912b1290e2958003045522d61f983ed14851dde06982df0fa21b946b687771ab1139e58c88b482f705ec27b84e6830321ec0c0824e89272bcc2498aae8e4721544218296821f33f467d81330e462a1207bc3e107ce03dc0874985828a2614213482582aa20923a1cb490a722d1c18782f108661d0c1d38c1696cf21ec5b34a15921e2852617c2b105dd2ce64f382e713d22ce2564c43b06862b22052c19d014907d60fa8d6f1b020932606c87d16dd30166d3887c93731a844dc44a38b1e30a4251883696eb24cc540496b92d6301215dc2bb16e91f0661e82be8a0b141477545858a721dd459e453d854a170429e85848dfb10dc5f646f98f82218a120c6f90dfa2ba4749423d847a090408f45d7866a175a386c679136a1c325ecc1830dcd1d560cf875492832cfc0c1894097972cf403683e10e76040c0f349c39216270a126cd7716d1092e486843b17d90886126822104962d520afc47702bd2e4604b865296b3008c012801f1692161c5ac48dd845223725b9c47313e510fe21f8bd896bb0bc44864b0b9636300a584cb410f6227746294b059d9625f4423446f935222844ab43ef87de11ba52ecdcb1bc105060a08c18919f216441f4869963621a212fc7a704bd21a615e835c908f2a145b2482b89a22f2a3d2c0bd16911a063d28680901b3bac77683f1160a25ea373c6e7167d0db6423836c8313062447b48018cf226b40ec436d8eea0db23c8c8450e951dae59f80610e1f2cfc0bf86e78aae0bba364c2d50d111ab630888688ceb248433a40af90be02ba18bcb410f7216ca180c301062d197e32f8b9085c730bc5218b53043e0b8a2ffc60110ea0bba282c97b1dd902f607680bd01de1d6a24fc58b055d0d762b88c0c82cb0594258428b90ea28e205ec0bd01d22cea143c6850d921a2213dcabf15c220da05ecb45017a0a2c14380ed121a09ec59e86f484f72c240bf8b3e82eb197412b40bd817a03a459d415f82be05d2139c133092a2d7410b42198a5220320f5c21916a50316527852914b902f606288c3119202f412e825309562d0205ec27b168e2c6c06e8801018a2324461849f06ba26d413986ad05162d1459f8c57086603bc5fc830f074e222c3a088a90bb201b416a85ff0ebe192c46780bd0e1e07ac282877511de1b9c41f45ff93d20b9c247876a86bb314c5a084ab05cd031606287b916810316356827b01ba200459f8b0b06ba2c6c2ff8b471636))) (q (ReplayFast.packedGroup 6 0x27ac579886110b22d2418782d10c021ff404683bf07720ef41d386f91422256c43d8933093a01c42fd871b04420a742aa854704c6091427988530da9023607d885f03061ff43f78b1b108a2d1459e81cd126e1e244f485710eea0a1c4f3825302ae096459d80e915e62824430885908662d2418782d10c02070421085f707c60d244498455089a023459d81af12662c5c056865909fa0b5434686db0e5617ea046c941040e17fc14e85470a320234535897b12b62a4426783e116c20b543f341cd8eea217c59d8af31412218442c843316362d24187831d0ebe314c53d8bf7158a02dc0748167073617dc2cc8317136e0a1c3f581cc90cf211414781170a8e155443a8b3b168a067c5a4853908660c3c14685c30512081c0ad820d041e0e9c571882f13d6039446c84b701e7205c0e480f306dd20be5a28b49061e0c743af8c5314aa2b2c05b81450c9602141574479956231c45184465963616244ee85231252249c15e8429069a31c20e6c59907d229544bd88e108d5070607d8b1b118a2cf43ba860117fe1a842328287108a2d2405e8b3b1352247c4c689911332060c3288b45061e0b4441789eb13ce0b9c0ab81cd081a0d244498b7b00ce0bd44868933005612742ff856102ce199c32781c108f21d4a0e6c183168a10cc5a4830f0856115422688670b1e162c3a9888d08f21e3c00381cc90cf060c5a4806d182e1c6c52785610ab2219a417c99113322d24422831d14f61d7c05b847902ce0702132c82f02d21de43c481eb85ce251a0e5c1eb04ca14120e1c1cb038614224fdc3490e9126fe0b387f6906b133454b4655946226fc28540fb8ba203ea277ce7b043110766d38db084132f6c1044369800a050216cc2191d9509c632a8636830f165c22a82d8826b0c3c2c3806c81f72d242398835168a0da40c3883310be2cec5a38bb516920c3c1dd8587086601b4639834f06920b4442286010f4a314421280fb08aa11343c4841d1692212c16a8b47061e161c0368c7316761804138893313f62f0402c84ef027604d436d88c102ae0b9c3af441d963a14240468a170c9e230426484c10059061e5a484731642061c5a28b490a721a8442f8369168e161c18782d10c020bc432d859508661074206890d18eb212c02c811e830f21143508b3d16921dd4590886110b20da45a38b45030e23144d4865b050e10cc42582d5123e26344cc89910c25308604f8bc1968e111404b884a8b9b3bac1fc8eec86d317340ce8368966b2ef448d8ec116ca2ed474783431d0d0da62e68369078e0f144994369967a20d41b442199ce6086235fce7b18ed082610486d28b9b2d242e6885f16762d140cf86bf079615ec0ad46bf968a19443188b1b1596243c4fc8af30c4a1e942fb8531166917f673d83748bd729dc35f45cd906a17341e383c5169218c43318acb13f215ec12c85fc84e72d8c13985de8b9b2cf441a83698ca2217c59d86310cc62d144228acb121e27e4579862501d217dc4db864714da0da210cc2190bd6125456942199ce62d1474785eb16ca3084569402980520f320c3c5cd043105b60c3816d0b0108660da821888f72d2423d8b450a522f0210ccb4516920d3410c4bc1869a2ec20f5ceeb1dda1f041fc83f103d51e765a3830f0b0e31cc03680988ebb2d8c5c746ff967a1d745e046558f3a14120bbc17718e90b0667386ff19c904de59d8561026e0b022fec75b049e17f40b1865498ef24541ba49b99332264424b428794e6299452c41cd8b1a2d4a0e0c1c1039a0a1a023c043008e26e2267c58d099d1b8e38f8bbd0dc5120e24182f098eb05b436d4c73968e0c3c2c383e890972d1c187858707c10c5e344831705aa0b22270c4db09c2045a1f1c84507c6212c2c7868c98e3051453b8a5481572cec055812b09dd196e4d4865a8b0b14a43ef858514ad2aee4878aba93030eec2198bc88dc73b8c4c086e298df165c2c88b5298db0c3c1bd48a3914606221f1c3e912a20f8c16a8325108a1b4a604ca77181131ae099821698d329746d4887c98cf1e944e64c1384a60af452d45c18b82304a632c5d1045d318e4da845898b3175c569860b1d0e2d5c087832a97632d145a48b470b0e10cc5d84c4b91462494617c9b50139288e3a78a2314252efe168885f05212ede2c38c5095d313945df84e8953b155c6254a27962a29d45134879819e21e218dc55700c2114c18d4319849e0e9c18c4a71953a2d12537c925120125165ef830b0cf5200e21d8c588d770c3c1a786ba873f2f0c5694375977a2514185cae91d1d027e06c824e80d701ac047809e81472d141cf830b06e9027e051809e8dbb201c58388028d7f15c451c4335866a23546b785d68a9326dc2b68bb70845094633c8ba6845f03a41658290845b15246114117985e2cfa06bcb411536185a04cc8b50e7500a60148b3d0dba2cfa014c0290692035c1a783cb045a313458d8b4908e602645a0858f0f7208bc128834f07962d245a0822d121a317c08b8b3e84a329c459d422f968200a43dc890d069e0f2c11782d5050a1fba117c22f1676217a014cb49167e1b7459e8b410692035c2e8822d0d22318c1a783cb087628642cd890d0052317c239890f022e2cec5a08acb10aa11643d8862d10d629b44548a6f04ad045e2cd86bf015a094408b4c6396920d0c1a480d7069e0f2c486822d0876) (q (ReplayFast.packedGroup 6 0x109a104ca850a2d058e5a28b4707762d2462f838f169211cc3d58b45167603445a384370776212c16a847b061e317c2c38b3d0eea17443c38ac305961edc62e84310afa01bc3c2893f08aa1644499870302c6170410483d911010e3e5a48b45061e161c5238539071d04ae59d80d1168e04ac04d812700d223ca213c8a112ad0e3e241890c80bb01745b442ad871e1d020f3c145114e15dc2b8854911c503ee15682a3033a2d1c1dd80430a7203ec0f3438d87260e3421347cb8a7231b23cec14d16c91e6e5fc88ee84e318dc3cd82708f0b2d1c1dd83491782092a3bbcb47077610ec3dc88bd109515264d48548837f06343b181bf04ad1dce5798a148ec322d44a1474384060ffc0c282d111a51cae33b8956809301247654727832a19121fbc56107ed1a0e4da869309561ee44228c0715e619e442f874b0f1a1be449289e71142230c12b896303c61a0a387c22508ee2b72214ced708511c3649b878905cd1bfe43087b483d30d0c5c540a3968a2cf429c80a303d1120e2418b488df3189c388870c8dc708c40ad46db9b7a185c4c946d588660eec5d28b8d17d5112643988f511521122214cf410dee22c455684dd165e10a22fec7730f9510a67a08b4914e20aac37143258a521492104c79917c507a60f4825483330824214861f064a0662160c4950f4e0b02185c91b061624ea2fdccfd0e4e33ea2eac54711ad158e3ba8a6b16222e52216c349085913f60298508885b010c29c8305169d0ece1d98b44811b1744046441d828a291a1f1c775126e0eae4f482e70ae21f2a1cfcb49095a3d047b8824106ea13745c2439b9cfa3a3c49143818546010c62b437b9baa20946e9414f804a008c538414d829a053c591401d82a60554591401b8036007453843759ce61afa16fc90f15e61e12160ca67042d0abe40785b2853b2d140218445061e291c5d68aec82d31eac33888130db905760b4815d107d0a0e5908a1e84cb2cf46ac8495073d098e50b8562811b11cc046424595de29f210fcb8f01ad08766bb8c3c84172bf43b04207968a0d0c1d28802839b1d8c12b41cb85861e9414e41c18c2e0c8a005c82d0015043e0878bbc82af2cec07189e1049d03ee5a384330f3903ce5a48b470b0e14e4187843318e604d41a18089070e2304020837a814f1de449a409591361e82046c3bb0b0e27ca037c017002a24341ac404994e22d92005c0fb00162d1c504400b81f62c6c5a48b4505a21804187885f14122bcc59d826500de002c29c819f0bfe2d145a48539108a0a3c219830f0baa0a342e185cb10ce14240bc820d041e08442678ae313d610b446c80f301c9002e59e80fb04ca2114037828f10be28244308859168a2c6c5a4830f1f360b0416886011066175414687890a1202544f589dd13d2279c173857102ae1894143800b13520702005ceff00160efc2038a1100ce0bd438d802b0ac1002e58d85d5167a20cc3c48571050e0b4414685091ee2172c2e18d6f1ab22f0c422828f169212b4761886110b2217c30b8b4508660c3c7a08e731dae002c62d8d77187a0b7c377841d0c121bdc0248b490b1e17ec036871b04c625ba024c0490b16369c0a1808d0a122cec52785330ab222242c0821d0102095c10d800517f609542268066811b023442f8b3b15e6218442c843316920c3c58d88450fde1ff44a083e3062e15640b3873d14d612dc12b852b09f2226c13389a308d502366de8dc7064622c426e80a714d6072c3828719117e1acc1358ef71dc6023439e87811646360c5de8ad30e862eac73d408d8b661a1440f821f04360232053cb49108a1bfc2c0821d02ce086c5944049969201b438d84f70ac20abc0248b01043902565798a0910c221645a2843316362d24187831d0ebe314c5fb85b5105e2b1405b83e914ca239c470816712f60c5c3f5846a811b098c5fd406f81f6217c59d82d10c0201bc58d8b4516920c3c29c819f0bfe1e940ce8509041e082c5a28b490a722824219830f099e27ac186858f0b16163445784fc80df03ec5a48b45108a2cf40e689eb00de0d343bb406f81f621145a28b3d039a279c49b878913d2094c12c857116361dd44ee8a091d86218442c86171f3639cc76b8d6f00160b0462d8d77187a0b7c37782d10c023dc4143808d1b7a297437b806f077e0ee41de83a70df224cc3878abf158a17ec6d38e87168614144d18db10e0207046e384dd1dfe0e6a037cd6f00160b0462d8d77187a0b7c3778e73011a297437b8dbd01f62c6c4228b4510be2cf40e689370f1227a42b88775050e3dc44f382530c4a055c59d80e913ba35645e18a091d86218442c861708663e6c76b82d10c02107450c8bc91b8e3a1c0d1832309ba2ab40e08eff085201bc59e87751d863b5c0d78283121a31146d3820704c2008431b8ad307022eac2fe406f848a3b0c59d8433169205fc0bc890d040e029c04a806f0a0d0916177855914d614141c08bbd06ea3a6c74e8e7b075623fc5d5825f0489099658d82648bff2d241df83bd074e28443ad82f089fb2ecc212430d80da0c32267cb45169214e4187831d18a602dc15781c915d90e6e191883d070109166d38ad280df01bc1f24207967a3b5c5388bbd070214146248a6b0361070648f89b91319023607d8b1b108a2d1442f8b3d039a24dc3c489e90ae21dd414389e704a6055c12c8b3b01d2) (ReplayFast.packedGroup 6 0xe2c610409593d611cc4804069806a2c7c3ba88c5050e2d245a2809500d207dc3af40698dfe00d446289a9123e2d1c5a48b1f14222bcc3ba8b3b059602f45a2830f0f7212cc327808902ce13d41da806910ea15645818a6b13ce27a43588841131a049445784970442088c4ae8bd311e10496549877680d32cec5a48b47168a0c3c01a891f163e284432784f501120ed457982cb017a11143dc8843062e30d423383df07c201a42048124862f2cec1658b49017a000c029812d0df2226c33e87a10db9025601a8b4716922c7c5a2819d036606bc1d3809503ee1d7a04acb49168e2d141878035123e2c7c50884b302ce022432789a90eea2cec16580bd088a210c0368203062e058c04a420395e6080c09685608e5b3b5c2ff45fd8e0e279419b85fc8bc31c7c2f0413796762d2418784bb08ce04dc5bc470d914e30ba101c3e50a1d015e02b82028e17232c1264709968e111442546f9817a141a378c0b5119601721fdc4e902f21bc21f2cb4701360fec1f246f184aa0fd44bc46ef936a223c25f45c18e5e17022c9c71f101210141358ad50b25162656a85888d67025c30246a7903e1a32351c8090bf9196e3ed820086ff080419d837f097312b425c44a39e8a128a32cc4e30b3e1f32319ce731161180e45084588bff11e476f871908ca17f638f826b0bc3101456a83310b133da42c445df9012171638c826b0e3e2b542e0c4050b273da419d858986fa08022a4c95903b225dc1df83e481d7169477a80ea86af3bcc1ab45279aee235226cc94f0e59133e4a78f5a89731acc39644a38d663d6a23dcee51df111e6771870888cb3b8c77c44298bc21bc220ec5e10ddd10167cd84d884033e6c100430d861a2d1a18bc7b9062d0fde2ed84a28747149c3a140a797ce029a1cfc00d170d0e06350865a86d306741c04135826a2d1a139c0b504e5061e2e2818686a72f6459f40f5953a2cfa035c0f500d50d2e1e38c5e86370d0c18d40e181c219621a3c69d0bf90c661dc89fa85a712e45a442c782b20e8a0e4c151068d036600680d8833723240cd41a38bb626220acc3350bbd00d60ac8b1b0ee6068c5a48b47053a00d459e86f4834700d40ac8b1b058e068c4878a0f06a62d245248b39033a07945a241a3968a0b1c5a48b470346060c01a815900860b0c255819d0e1e07244f589e905ce18a42b88b49168a14e44da8433061e153c39c8aed121a02a42c98abd10ea00b41fb41c996922d1c021853916360b4c3dc819d03ca1d14387843716922d1429c830f18a6169c26781c9077a243439c42d396361dd448842c7806a2c6c59e877512210a2e5a38b490a72067c18788d9047b2d1c4f5875b18a60ef440d41ef877a01e2068c90d063100d60d18159169228245a381ef0e1e0a2c59d80d1074e00d402d8411080a08f45e2428b969205640d18a09168e07bc3878b3b00f22d144868a4683df2d245a2857702b228243dc8b1b15e62d1c59e81ef03ee2fda0f7cb4902b21ee458d81a314122d1c59d8b4518ba2cf421b82d300f21d6c0fb831d1202314c3af81ef0bf2180c0298145121a0a2c03841f7963624dc386834b119215220f7cb4716920c3c629875f00da119a0d1c683167607bc59d80d102b228245a38af316361ee45a48b45061e068c2ab845300c20c440f4834313820ef45fb831b142227ac16589cd076a24cc04141a39dae068a0f7c1590f7228245a3843713ba2c6c2918589124e0af45798a5316922d1c5848b4508ca0c3c3af806d08f2158432784b10a3a059c52d835c83472d145a4857719ce316c5a4815914122d146d380d314ba2d1c2528e730c2e36f42f086f11d863e6c77f81a30426010c29c841d033a0a8c0f781f719ce316c0698a5d0c2e36f42f086f116760b1c6b786db1aee30f46d842c79d0e2c6c16389370e1a15241a542c7858e2bcc5a2819f16922c6c3dc819d0f4a174437183cb06d22b2c48786510c6214c43aa89f9136e23240cd864686d32d2423985d1168a14e45a38bb116b210cc3108349026a2edc2608140858f28245a38b49168a14e41878b1b033e17fc2198af31ce60b2c3dc819d1ee2211418e8a6f1806314c05b82c9124e01b42d3816705aa0af426786891022312416388c9033629543d0887506d10b1e58d8a6f15e6300c4938a7b1dfe3b0c7cd8c131ea21424029842883ef356c0fb8d6f058e0afc5e1847a83473dc462d80d314ba3a1c5a484ad1d86185c6de8b1b1e82356405a8db11b8e1b6c0d18aad073e13745d58d6f178609945698acf00420afc26589d68aef11c4192c54d0649152600585fc873f3dc476188b109ba3a1c5a484ad1ea23d041ba839f1cf61c2c7758eed13923a3c582447b8c2e36f45b18dc70db60d141cf8bab1b4e2b4a213cf9b073e26f46d38db082c7000c6118931149e2d320accb4502c6109c1a9885f0cf226d423d8be10ef61a9c464815888f72e040b1842708f62cf228bcc5d05b511f642f86930df111ee3ba8843163624e4456412d967604b40298b7087b33b8c5b28ef707b10e3e7b4838e884f2cec5a28b8102c62cf431888430f562c6c4568be102bb0f8c005815c87b309ac76586b31dbe3d647798f6913a60e3e1be8f4506fe2064319416396922d1c1dd8b1b168a317c1c78b3d02c62d1c1dd84370cf2174423e80dd174a1e145c686a70d462bcc12e8253124a))))) (q (q (q (ReplayFast.packedGroup 6 0x63434486150a561e8444d8ac0807b007c0fb8b48806b06bc118829880532d142e8801f0052036459d82cb006a2cec01480d904620e7201ac299035e0e72014c5d10052007c59d80cf0596080c3e38b3d006a06ec0da87f108021ecc42a8063168a2bf445389cb121629dc4628c60806b00a44538203003e2cec3e380cf05962cf453b803d0052080c00f81b3035e2cec06782cb0f8e2cf46058aef07962d143db8bdb052e00d4486403d88020a6442a87b315fa122c0f38063007a01345a2406390222b5a026c2310f6e31741e5403d9216318201ac8a71676033c2fb8035136e2ccc1404035854e229c59d80cf0bee2f6c4db83db121a28fc300867d141601ac2834029805201345a44029968a2d2476b82030c22339c00f8b3b0f8e356405a82f31bd2316c37280cf0596369c43e8b6f0c663a1c6d88029092226f45e6833f0e0a100442a8acb0f6221ac14c857b0b5e2bcc2b785791b7a243c3db8b1912a600d459d801f019e00a43d882cb04062b2c14c857b0f6e2c644a9840110d616bc5798579121e290463088a90b92145a01ac035146631845be8516806b2b2c31681c904ae000c7a08f711ab22cf40df81671ade0b4c0c38561088a026c0318034805306bc0d983cb169211cc00f8b3b019e16bc0d981af036e080c3088ed71ee2243c5658ce70f8e356405a82f31bd2316c37282cb1b4e21f45b786331b623a1c59e87b117362bcc0b482970e460a9c150886b168a2c8c01e87df1ce62ab45ef87050052072458c825712a6000c5198c61115230ac499825b012627e42b086250c3615044398565032a2d2c169403d803e2cec06787c704060b2c0db85af0f622e6c59e81690e462d14565829710d60a8415384731e8206bc3088ed71ee2339c6ac80b505e637a462d86e51b4e21f45b786331b623a1c25788751ade2f0c03481c9135206fc12b816700061e9c5c780d7179a0cfc38280b10126158401e82d31b7a2cb40c340b19dae080c3088ce7003e2cec3e38d59016a0bcc6f48c5b0dca033c1658da710fa2dbc31985af036e12bc6b78bc31b622cf43d88acb02d20a5c4358b9b035e1c8c15382a1168a21d403481c904ae1e9c5c780d71d0e2f3419f870502da06fc0b389a908e63d040d98f7112660c1405887b115962c644a984730aca0b4c2638c2a81631cc42be81871b7a060c30384490162126c47c4029895a11cc7a08f511dfe00a421885f708aa1c644de87cd0e3e39ec3108e8f166a3b041ec41879d8202d462d86e51b4e21f45b78e87178636c45cd81c904ae1e9c5c780d7179a2c8c30b84ad0c223b5c7a88ad30c1639f41cd830b10120cdc38f8ecb1dbe0d7c56a8f6906f220647a283570d8e39cc5ab406995e62e6c239890f086217dc5ed8187136e24343e68a6d0f16024c0df800302ce0b4c2b2857f09d6285c0344169968a007c1018b9b1676033c2d787c7167a1edc0e4884d0f62080c5658b1912a606cc16d83050ade06dc0b4853b02ce198c1a84169803e2cec3e38b3d16320a1c3d884730406243c56584af037e1c7453c816704ae0b4c00185610cc628dc40a880f079e09b40b48b36809b007c59d82cb019e06d43f882330a9a06ec0268b4487d7271c185433f938e2512116cafd16760b2c0678eed0c6e1f041168108831f063c39340cd87f20f7a026c0cd0099080e1018b48862f0a2c19f42eb9ce613ba110c30f0b0e14ac1fc800304410a2e1f683f316a508b64a6812c84471f7c60b4221942e2302101c5d1168a007c59d82cb044226a448f82230442247c4d48b47035e06cc1c58bc11266080a111c29904622cec62e851704072d1c2c3838b15e6111409a8bc118e60c3c2398b3b0596033c068890d0b9210ac454844d08aa143c101812d07f2188416982550a6614d450b8085010e214c62782ea84133bac77689c90d8e25f41fa8217041108865a48b3b003e07dc5a241cd831a07320fbc0cf168e174406483bb0f0a1edc0d78c6482f31c6435141698876161c1dd809b00c60faa01ac58707d5007e00f8651006904965a48539045901a60bc8b88807b166c00185610c0e150443a88a90311007e01a801f168e01a459e8b490d062d14523842d069e106c374401f806a26a45a3891f086e1ee458f8b3b00d22cf45a488c5024a007c01e88450d4206744c68b45148e1b3418785390dbe0a2c20a84a11795049601a88c513521ee448f8b1f167601a459e8b4716921a84422898d168a291c366840d082a0a2c095856080d300d45f98b45169201a42a684710a52149203ecb49168e0c3c1d3824f01a201b403e856a82472cec5a48b47168a0c3c32784f501120ed42228123168e30d423383e108120f4a091c0530096103409140bd96922d1c5a2830f088a07bc1d38083921a305a034c035163e1dd44628287135201a43dc891f15e61bfc0418b0b115e279c4f486b10eb221044c687fd04422572041cb49011a2d1a034c77516760b2c5a480bd168e2d1418787b9006a247c58f884315e6284404a8069053a01842ab8083168e2d2401a8b1f123e02540348b4501b22cec0d7828d074e154a041c169010607dc59d82cb16922d1c1b0876b024907de58588af13ce27a45628abf0d621d6443083ff03ee155c59d8061059602f427a84530e9907de16984bb02ce293c4448643031a14b429f825713420762092c0d9168e) (q (ReplayFast.packedGroup 6 0x26f41ba8e7b03f108ae27184eb115213dc5218958844316b459e41f988f207e210bc029140d080e2a3855510a501e65a38d590fa2369c0698ec31dae12947398b3b19ce01e405a8dbd14ba36c45b789bd0c660dd473d84dd08f207e659e8da71d0e3b0c76b8f711ab235bc5e182191d963b7c23d826b06ca170456a8f4083ef1c140bc41f3866209ac2c441f184020cc20f3cd590fa22cf410e85ad19cd07866ac8b3d178607260dd8ce6837f36046c189cf042e086c14541bb89562ce20d6cd81042e07cc05541a786be2b547b4837d0e0e275438c8f4509b23d5426941a190ca26c4513419584be09320c3c90d132d02c63858334807b3dc41be4035808a1a12014c035016200a4489403596922d1c1dd801f007a067401a85d105c100d601e8029016200d457e8679168e10dc00f8233173e06745a380dd0f2e0d6c5ad88b3030e1cd41564187803e08cc5cf8b470b0e067406e879706b62d6c4598735060e0c04335839100da1cec1d1403d807a2cf400f82290b9e00d45a38a83181602c201ec5d10079042648e8402807b037400f8035168a03640588b3d09162d1c5418029169200f40848299177e0b2c48f819482132d1c01a8a83016206d4605403d968e0c3c2458afd0cf22a0c3d9823104660b6c084838b08d200040c3803d1439061e5a3830708d2061c193803d807a19d42ec8569063d061e1a08b4706060004222867918e61c2424082d5063e00f40c38ac0832b19e44d68194830f061c2954195880607e457e81a111a502c62e880b081f721744328b5481930a2c12a40b196922bcc00f80c901ba1a44153819505320ae416682c3005219e405880fb121626b401a8557131e28fc3ea8185115225b457484f309e210fc09f87cd089624bc5a2419596922bcc0d781b3079603ec0148679016226b451f88a9019200d42ab801f01ba1a4415382a1168a10ec1a18195085607c4228844b0f9a2ba20cac47308760d0c215845108961f34276859118de0e8413140fb8162247c01480b1006a2d245a384370776155c10380fa819303245a2416995a631ac4af40fb968e11cc2c38af3119e1f5445483e50ac20fea064c231006a08cc04f8b49078a032a058cb45003e174406e80c901620a64166869105420a9c01a855701b20d0c21d8439079a108c246817f072613a43e68b488193174406e8035035e06cc1e5879508762d12058c035168a1e5c11880dd0ba203641e64035806a2d12026c89b0a9100d6014804d006a242c06489ae806b00a433c804d006a26d400f85d101ba02c40b480350ba2037402680fb019200a40d781b3079a243412d85bf13f105a627d8bbf0db20bdc16f40c9803e174c0648b3d033a0b8406e85d301922cf400f804d006a03ec01481c9136a150c08c8029003e06741518a0d0a8608cc11887b306aa242c2e988dd008619e44c5890d0cc6078443689a50c021e842af880b00022a2c12981a70d1503ee00f8b3d054606740148bdd01ba0b841e38a0d046224343a3860113e9032658c85d3005219e40268035136a007c06e80b10192007c2e980dd009a2d2423980290cf226d40da81b7035e06cc1e585af121e1ec45028b13161a303c004896912ca16e442e8b54819313ec5df86d905ee0b7a058c57b0f6d01362e8804c80d70cb40c5864480d32fd4510404d803e02c45a383bb003e03740648445005226d403587671692161c187834b026a31cc23980fb046201340b4886f054614e406f82cd112901365a4806b08e62d1c1dd870905aa007c2c38af3088a31cc09a834b061e037427d8767005219e406487b30462243411180690802283416681ad009a247c3ea40fb969211cc2c380dd09f61d9c1dd86790afa2efc48f86d91076165c02683d481632cf443782cd01f62d22034c2310f6600f433c846f064e2d2442a80b100d20964438416d8cae19b208cc9b50d52033e31481e080d72d1c1dd80290192231422281af1692161c187834b08e62bcc486893304461d2403588a9116e2aac46740c9803e174406e8b4707761edc34882a110aa17dc0648445005226d433c80cf0ba203745a380c9035e1e145a440cf89f60a645df82cd16921e1409a8c730e1211cc579870301be0b5436c883b02ce08844ae8a9506a100d62e88034817f08ac04d83de809b0fc4110403d924219ca01ac029003e1f1c06782cb007a00d420088550532013462e87b3167a126416d8001064e2bcc0ca40359692007c0d980290f8e2cf406782cb006a00f408c847302da06dc39181bb0f5a0d5433c8aa304a211bc05f8b5103f2187415941bb95e6065659e806306aa2314485867908de1f54442896912ca061c090873711061d5c3478a6b0fba310c58a88650c79061e0fc862282db0b6c1e587b3118a242c33c89b50cc61724454866f174e143c0b68ae715f62a2c4b28849109e0a144d38c430b7905b603181c9118a242c33c89b50cde2e9c287825715ce2bec54589650c4e06241428249101e310c1e787dd13f905a621d890d0855046600f81b30052033c1658035009a0f341e58297121a17dc08c81030ca5024e4a8809307c100f65a4801f019e0b2c01e8401006a3174058cb470716040c384403d807a2d22049c2d500d100f6014801f007a0b2c01a8b4703660e2c4da8bc108e624cc48f845911521722035c319130e22a44674069967a) (ReplayFast.packedGroup 6 0x28946298a53124e249403688e9064e16d404387df028a24342338a3902fe00fc43a836f005e015a0d6cb19123e2892097c01f01ba001c2ed829505420a9c2fb8107035a10c422a812e83eb2f9434241b5968e02fc2b041ad88622b7c554414d8052007c2ed8e731dfe2d1c08384a5086e3b0c06e8ed7000e35643e88de91676339c62e8573045e21e405a824f1d0e01d415382a11b4e1b946028db116de26f445883751cf6137423c8e8f0092281c1df8431155211543e6812f85a612dc2c58a16809312b47a8858f016e0b4c7a0852909ee1c647b885c115aa09ac40484651392012476f411d8022005c1a487ce80d72cec33c87b115e628841688a0700d21f5c3e9806a82232ef40fb4107861e2d22003c0070052282206dc9b516760e9c0f786fa818b098445488aa800f2d240034073923e2c644ee8a1a800f001c59e8072810739ec1ba8e8f08f217fc38c8ecb0e3e2d94202801b029a0cc43e0865a80e700a40da81b7035e2e640d98b47074e2d144628b19050e247c06e830f088a1ec45798a070ea62afc56287e307ba206c036808305aa24cc48685130d7229e445488cf183e04b44b9856b18860ff454f40079692001c59e8b45168e0c3c06e81af03660e9c0f4845316762e5c2ed8343088a06dc0da838d070a172403989330fbe096c59c85b481672d1446f8385018a01ca003cb49000e27740d781b3168e0e9c06e8b45088a06dc0da830f016605140d188c31192297c04340b383662d140d78da7168e0c3c00388a715de29dc4ee83a701ba3bfc22281b51ee206dc59e8a390b7616e42898f410bb6020c50c8ad90b1e243402587b3154a25d45c8404b968e025c479825b114e29dc5a284450bb628640c4802916262bbc06e8ec3106e249401a8893012224ac33e826c806b35643e880d3114e3a1c76b8029094a39cc59e801f1bd236f452e89ef16de046c3198ce7045a35bc26e80b517861c146d88719137a39ec1ba821910123b2c1358edf13aa3d14267889706fa0dfa003cb49035e06cc5a383a7168a11140da81b7061e00d40038145118623242b68a5f010e27a4173848f04b624cc2db88a90155001e3d8811113d2041c0d98b45035e2d1c18783a7167a001c493848f01661f7c51980830b16163402581ef16722cea059c111000e249c0838b47167a02cc0f78b39167502ce7618b45003e37a40d981af1b4e35643e880d30222279c4f48007124e35bc0f3887d16de36c40f08035091e2a447a08107168e0c3c2568f511dae39cc59e80d1167200a4252863309ba369c743801f01ba3bfc0da8f71173206dc59e8de9035a087c1ba8e7b0bfe3a3c7658b65109a050c46d873d164502ae579872a810f2d1c2da8c530445012e5a2830f035e06cc1d380dd088a2e6449986fb121a1ae44c187cf0c1e012c03988a90c0218a413785cb01e223dc0558b3b076202cc236812f16a6021c61b400782222cf40da8035036e041c0c181b3168a06bc5a3830f074e036c59e81b5006a06dc1438a79168a2d1c18781af03660e9c06e802915e6281c3a98ac50fc6206c04189330df6243435c87cf0c1e22a42e580df0a1e25ec1fc800681b7144c52c808314d6163c2c5858d0ea622345758ae10f1e036c12d81ef16722cea06dcb45061e06bc0d983a701ba24cc37d890d0d721f3c30780731152172c07888f701b62d4a003c007142d044601a81b3168a06bc5a3830f074e06d40db8a570fbe020c62987b0820f3b0c0148b45094a007c6f48d590fa206cc0d78da701a629745b7863309ba00d43d88f4115e62d1c18784ad1ea20e9c77f8ed7036a3dc40db8b3d020e1f7c0418c530ea6249c59c8110820f3d046ac87d101a629745b78dbd1d0e3b5c7398f71167a16d46b781e10a4e36c44de8106822335643e88da701a629745b78dbd1d0e39cc59e8ce7016a36c44de83751cf617fc76582191ade2f0a041cb45168e111440d8082820f0dd473d82d90bfd00d65a28b47061e007c0d781b3074e037422281b7036a2cf42ed8b13161a303c0d18a1915b217dc2dc890d012e206c47986050b16163406f8217154a30040fc8a35006a060c449809112560adc33e826d1152080c1314035967a3d04014801f036a06dc5a381af03660e9c5a285db15b203742fb890d061e206c04b8605042e24946008aa51bd23bfc7a884ad088a068c03c858d0b16096c1a48c0f0b7228645868b131ab21f446d380d31d863b5c2528f7114ba2dbc31984dd04421cdc2098149030a00d42a3855503ea203412440358cf206bc0d98b47074e23cc06f80dd173206dc59e8029045602ec08a83150b5216ac194846103520354274811d022213c43e681ff10a6086c083884d006909b60c4895912f614ac40e883084c719645c942499b621c144de871906ea164a0fcc01f036e2d1c0d781b3074e2d142ed8ad901ba17dc486830f1036025c4798605042e300455280df0b1a0d242228a190a3207e40c181ef1126024405d892b056e19f4352822b0b3e03543e6845f18762e4a0fcc01f036a06bc0d98b47074e2d1406e8029181e06dc2ed8ad90a322cf42fb890d061e206c04b88f30c0a085c4928aa51bd23bfc7a884ad00f2037c2c6858b04b635643e88da701a63b0c76b84a51ce636f452e8b6f0c6613741108737082606140fc8b99036e047422a82e303fd07e667280b51b62))) (q (ReplayFast.packedGroup 6 0x60c1038353072a0e241cc84e904c6158409f83ee802b00540148a08802f1a7c4e14015803e00a400689dd168a0c947b88e871bd2369c6ac87d101a6005443e8b6f1ce62ab437686331b6212b47a08f51181e2cf476184dd002e247c77f802b0042087c6b781e080433b5c0108495005d005e0068b3d0376005a017c4cb1892044200bc029001a303c4ee8f511e8212b400f8de901ba001c03882c31b4e35643e880d3002a21f45b78e73168a0c947b88ec30dda18cc26e808700563bfc46280830f7a2cec62e8b3d168e041c21d8af30176281c33b8753005e08940be807d0b96105c20d829b02ce21d42a380170446215404940878106007c5a28b3b18ba2d1c083800700e20b0c0068015181e021c6b781e0810f1ef45a3843b01ba369c6d88b3d1bd2087c57980bb0cee1e9c24a8753044a256c043829a81071ec40038071001a020c77f89e90ae2279c59e8327168a2d1c0838c0f003e2d1459d8c5d168e0c9416180dd00522bcc503875300fa21d43338b61024602f403a8855053501f600f8b3b18ba2d1c0f7843b03060b0c06e802d00fa00bc112815f0b96170c207841705360f4c09b87e305420954299828a81071ec46b78029001a303c4ee8f511e8212b400f8de901ba01c41618da71ab21f44069801510fa2dbc7398b45064a3dc476186ed0c66137401589e7167a0c9c1738b47020e3a1c556843b1b623b5c0f08af3043e1d4c56780210f4e12543e084cb109a18743828bbd0e361c64404856104d60f4c0368ad5080e1702015ce871dae020a00bc01f1676317416180dd005220dc00b802b025a014c45482f50632103c616401793522cec62e810703de026c00f8b3b18ba0b0c06e8017005e08945ea85c3081e105c0af82a107a603243f1409b849e181406883190136031412a40bf830e093a05dc25b049e036c18c88a90155021e295810307bd01c65a2800d064a3dc40388343167a021c494891f124e2b1c59c8b3a810f2d1401483251ee201c406c8a09168e0c4450380bb168a0c947b88071000e015c043805709562cea05dc6b3049d021e0068b3b16722cf2038ced70052282476184a5003e37a46ac87d1001a00543728a5d16de18cc26e8b3d1b4e36c44de837508f239cc73d8e87168e185c6de89dd095a3d047a88c0f00e235bc0f040719ce62d1476b82191d963b7c23d83370e3e1014198820106fa3da456a835f04121b0a02bc2cb0ed500566ac8b3d039202d2007c3d11b4e3bac124400d8052003c0068b450876004e3d88a0915e60c745298b47012e0b22006c00f04b60054009800d01ba2cf401485db16322c3436c8eff1b4e28245a38437077a025c37e8b9703462d1447486051ee2281c49283270b72015c0258f4080af00a400780150026001c006801f0bb62ff45048b47086e03741de81a316322d144748b97167a096c04b8605140e249419385b913b616342c5842511e6037c4db8de915e63bfc36c8b0d16263d44256807900ae28d41108737082605240c280710cf2215413687630b66226c40f87a10b62189c439407190f20a54166879901aa1e3c22e83830629015e00780150026001c006801f0052176c5fe8de901ba28245a38b19077a2d144748f51172e096c59e80970c0a281c492832711e610dc77f84ad00f219e44ed858b084a037c4db86fd15e61b6428c8221082605240c280bb0456045418a85a90b560ca423081a901aa13a416584a1025d003e06e8b3d0052003c0398aef00ae28944878929124e24945a38327086e2d1c038825d0f762d14083890d11d2021a038c0c306b901a6399825680af001c00f80290bb6037400780730db209145a38b3d0916014459d822f05962d14083811d18ba093c03a8057077e04ba02bcb3b0596229c5a3843700522bbc06e804f025a163c25a84f509ee06d41da885712b626dc33e876480a3229c6258c2f0dde24f408d400f805228240078b44807f0a8456d402f844a2a02007c029001e2c6448f8a2515e5003e00f80dd000e00bc1618da7030600a459e8b47020e129421b8de9007e2bcc51283bf090e249c49288e900a208940b9817d05320a6c2e585c30542003c12e8b3d1dfe35643e880d31d862d1c2568f511dae15c451c8d6f1e8239cc43a81e7005a01c4102887d057e2dbc45884dd0e0a1c6438f8405066208041be8f6915aa09ac4048057168e3a6c24f83ae80af2ef455680491d0d01460148a25124a249c19380dd168e0efc4748107086e243404387b080930e640f4403f803e0374003802f168e041c21b85db1502140408e889304d221ec21183bf00a231744db8b3b00522bcc1218a0708b219e42c788a912b605ec0da8540805f00a457981ad00522bcc3d88b3d168e041c21b80dd000e00bc5a380dd167a176c08e814d007e0efc49389250496097400785ac807f05344da867900522bcc3d88b3d140e00fc16882cb144201a403587d70fa6062c19681f4807f05340148c631152281c2c789b515e619e40ec895b003e176c7398eff167a2d1c08384a5086e3b0c76b80071ab21f446f482991b4e034c52e8b6f1162137401f807505a613d427b825f036a35bc1268db1040e26f474383751cf611e47478048807f007c06e8299168e10dc014824f121a027c11a805118ba24b42118237047203c40b7846101aa155408a8a630a8205ac05f8930805f) (q (ReplayFast.packedGroup 6 0x28247618a730a0a109a013c5bd11360bdc12b4009968a00a458c8a09168e10dc3d88af3003e001c2ed886f05a222ec59d8679144220ec4da8ce518b6067417080dd181e2c345898145042637a4083834f069a369c0698a5d16de002403d810b074e025c2fb82f707ce1e84295889b0bdd00265048ec305a212945a38107101e3b5c6728c5b1dfe37a40048927124a0c9c2dc85051ade0934213400994c228245a387b110c600242c782f1074d003e56587b115e22aea003c02914122d240138145006a2d1c014800f086e2cf406e800713d600dc50d8b45020e24a44c281cf124e0c9c0594037807e00d65a38029001e10dc5778027028a001c4f58b3d118623245a28a5f006a009c46180291192297c5a2800f114e29dc5a38073086e007c06e8aef028a001c4f58b3d0bb6068c51d8a4d05f2047437583bf014224cc42d829900f62d2405f87cf0c02016c49688ef113a2cec48480690ddd00d65fb8c0d006e0c743b885b5059204042a84027804e2d1c007800713d62cf40148a77147200d201bc07315de294c61c40358a3e14744f587b115e2294c03988b8804f00fc01a800f14ee007c58c80dd0bb62d1c5a2811d006e2cec29b8601008a11fc0134045967a003c5a3801f0bb62c6453b8035168a3d045a48f7101ba047401b8b3b0a6e180408d89b5020e2bbc1618da71dfe2c3400389eb08ee20ac0db81b3126601c42dc87cf074e02442c7804b0cfa25c452f403f80522d1c00f8b1901ba176c49e800f086e1e54577800713d60ef405c89330db22acc2c7803f167a2d140838ac9068629a404f80451676137c03d87df0aa219e44db892b0c96179407f895d019a0e82022c01f086e03743ca83bd000e02e4499893d00522b241a1809f09be01ec4db806b053100de06e81ef18ba21ec5ba4035801e2cf4245801f163203742ed8b47000e014459d8b4518ba00d43f8807b075100d60148b3d001e29dc7a08b491ee22c645a380dd0bb62d142458051167631746d388a70f6210dc77f8ec3000e11dc3ad83a704b6025c50c86050312013c4928034803b13740154015979a0cfa007cb450052282400380150a3a2d1c0148b3d001e11143d889eb063a004c5798b4900fa1d6c51285b504b2130a00acb470052003c00384450f6227ac017801315e62d243ad8a5301ba0d3c1db400f801e00a4504400f803e00a42ed8b1901ba2d1c00784370f2a0ee41de8933127a001c5038b4908ee1d6c03e8a29021a186421189b700d6041414a400f805228245a2801f002a0b0c0148b1901ba176c6d38183000e27ac00789290b5e2d242388b3d124e249419385b91dae2d1c21b8425136e11d423b8bed15322a345528ec31ab200dc7b884ad17763d047438eff161a2c4c7a88de9094a041c449824b069e020c4958b910e460adc0f780970b1a162c33e8b3b19ca23cc05a887d16de18cc26e801d009a2d1a00ec01d146a39cc1368aad1152252c77687050e32170456a826b10122ef41d785550b3e139200ec927167a24941938a8d154a1a940e687370b5900565a2800713d600a400f85db1632037400789290b5e2d242388b3d124e249419385b91dae2d1c21b847508ee2fb45468aa51d863dc42568f411d0e3bfc5868b131ea235643e88de9094a092c1a78da701a629745b7863309ba39cc03c8aad04421cdc00a8d6f0e0a1c642e08ad504d620241ba8bbd137a053c00e81951b6100de3e88da701a5005661382af0a09003e3d8800f0052281a007c029168e001c5a4807d0142026c0148b3d000e2c645a48b4700fa2a1c55f858f1d8611c47b884ad08ea11dc7a08e87003e037477f85db1ea235643e88de91b7a185c214800f04fe29345228d6f052a369c42a80d314ba2dbc1a2863309ba3b5c01b877f0efa36c46c189bd06ea11e438c85c115aa09ac2328edf1d962d141cd81070c16020c56983a7002a2f0a01bcb4516322d1c21b80dd161a176c0838083077a0e9c48680bf18ba00dc375860116761f844788679031e256c3d0823f100e024c1bb400f9ab21f446de861708522cf40038b1916922d1c03e8a87157e163c76184711ee212b423a84771e82007c06e85db1ea237a402287370e7a1f5c6d380d314ba2dbc1a2863309ba2d14083800f01060ef41d3890d18ba1bac59d84590cf2077c40280870b45003e76b802916322d1c21b8ec31dfe2c34589801f0bb6356459e8de9020e020c1d38c5d1676339433c80b5100e256c007885d07be14ac4bd890514e61a02022ced71ab21f446de861708523b0c7b8801f00522c6406e8eff161a2c4c2ed8b3d1bd201142c78b4700e20c3c5a24045852a369c42a80d3031a190c3208a5d04e201145b783450c66137438287190b822b541358809168a0dd44de8db1016a33940818a7f0c0902861658b3b136a01aa04dcb45003e2c6406e85db0306001c5a48b47150e163c21b8bbb08ea11dc0838071007e0a6414a8bfd11260a9c62e86eb167608ec12184590cf222a44ad84e50142155407c892c8127241c07d408785ba0c4a041c81b049501f623b87df168a1aec359875a80e32d1c0d98933074e206a003c007169100363838b650e320032017caf30359005662e8ce4801b1c7c765840513ca07ca003c029001a01c400a8a09168a2d1c00f82c3000e03744ee831101b221ec14d82a11502170c2e584370aae) (ReplayFast.packedGroup 6 0x102403341718a72070c05b403b89ee03a41a1845300260e1c4e6803b0ac105be7618cd102262cfc6b780b10dca31a45b785671b4e36c44de824109ba3dc430b87b115e636f45a28b47061e12b42198f510052289418e8a5318a63bfc492892707ba01b416a80b91d0e0dd43968ecb0736182c3d7816d8f622d1442683270b6a293c05b8e7302ce39ec3448e8f1026211a040c933010104c659f82c3033a235c0e8882680932d0476b8cd10226339459d871702d21b9420e8b47168a10cc7618de91ea2185c59f8d6f16923d0404384ad0aee1e7c7b8860916de0d140248cd10226339459d871702d21b946b780870f3e182420e8b6f068a3dc45a28b4715e62d2418784ad1e82034433c87b1095626d47618f51037621342df83270052294c18e8c53004e16d477f8ac507ba0fa439b841314ca0b5473988b10d12137440787f30fd226f43da8197005625ec472895880932cf46ad814101ae084c0ce85391cfa09046d38915128a31dc02487b115e62cec25589b5168a247c0918695115e200431488c7018a02dc09887a102ce1b1435e868880933bfc2ff8ecb0ffe248c188802505fa36f4161870f06a6222c1d3804882d718743b441698de22cfa0afcb490a72153a06bcde901ad00e659f819d00ae276401c4081967e0bbc040817f04aa243459340159d0e00520a7cb3f1ade017206bc10d01ad05365a48b3f0a72003c315414b9b7a185c360413f8cba204c33884a70c261c8433f40179632005c09f4133967e35bc099404396923d04256838e800b010c002816882832cf459f82131ade2cec38b8ce51ab637a46688da7065d04fe5658b1915e62aea09eced7013d04ee59f8557033a2cec009814082030f04590810102960f0459086a10202051c5e841379ade2cfc59d871701a904ce1098b66825f2c6c48884ab0ef21dec0f5404d9dae0132096caf3090e2c2a025ccd1066a175c5b18dc71dae11e400d85c51756202402585e8825724940d5848e82470b9c017401b955a3b0c73d86bf003503160628b3a801b2ef4006405d80ba2d8c6f480d70e7e3564086c2130219006e747801a815f1eac408874f015d040e5a385f5020504760f181d50a29046616589330521045621a82a508c5044634c878881831ec45788b7f018104366d38b8e801f0674007410593b20b2c3c1410395a219a2080c2bd122102b659d80ad188a0bb455040ff8622056c44540fb8d962ee207ccba908f503de76b8478817b3b7c23d86c3017903c61e283c71266319206fcb210701036e3ba80da81bb094c2b8889081b729ac58885b481b326dc22988aa81ab3344672808712bd020e3828f41169212b4591808281a326d44928602819b1f244938aae819323944fa40439ab233441328042818b1c444e240c3858204cc16340bf874e07a2048c0ef11160f2c06540378bb62c6401b405f923e2bcc3ea4025833a0d0c02f80ef0551008e7a08b49004a008c15f8090814f1dec053401b812e1e7400d40bd95aa3da460d887e8177226412b403b8076192205ac0b51b6233446e38a9b06420dec02140b988a607a2059c22f159a107a050c0d3083901061d28040813f3d447a08b491d9a3b7c23d826b15aa3da41bc88191e8a275461f8c1a813703a422984de812f0c2c01ac4790b8a00d43568808812703a44c0404180821f2a048c2ab0bbd021e6688c4681072ef42ef407d808a1b1a03dc39b1d95005e46289a902e2005c17340798ab60d7a038c6970da901ae173849280d317445da40519ea23b5c23c8cd10e3200ac5d58ad30bba013667e8cfb009604ec09e8809003f09ac00f404b8b0617ec3e040459ce60caa021c1fd0bc500fe5a38433082e106c111401b88f23b0c01a85c51d9620245b2801b0f8100de77f85c4806b3b5c23c8edf08f61712014c91f151100265798008803f3d4427f85e0800f001c5a44009921e2ad2003c01f00120b0c00382a3033a209c11387b100522d145b681e5061e059c5a387c50d9e116a014c01f00120b0c00382a3033a209c11387b114562d1421688930302291c12c8c5d168e1f0c59d81bb123100260148a090011004e59d82cb186500265a48b4700120a74003400980522824004400f841e003a004cb49168e001c0048a46801f0b2c27e40098052004c00489dd15e22d243d88ab7001e2d1c5298a77168a10dc0a2834d059228e404b81a51219004e0148a0916922d1400980090f622d1c187834f0479004e5a480131689009e579848f1449004e5a38027000e0a8c0ce80430a720c3c01a8007003e009c0048521082237a401482131ea20da420d8eff1b4e004c7a0840b094a12b47618f711d0e06ec673812b18b629c4069870114ba13745b78e73005626f46d88d6f049900d60d281ed037208445a384450b961044486809701ee27da009cb47061e14e422287b10026314c5ae4027968a007c00388bb19ca316c6f4834d1b4e034c52e8b6f00521294003801f10de0b4445d8b3b0f6237a476b8a0915e620ec7618b4906d2312401384271dfe06b408c816d05cd009e6728c5b1ade0872004c7b1003e001c2ed88bb167621bc168800917461c3408d848e80132d14014801f000e176c45d8b3b0f622c6443782d110762bcc3c68de919ca00246ad86791442205440789b51dae3bfc5868b13028a0d340138c5b016a1b9452e8b6f0ace)))) (q (q (ReplayFast.packedGroup 6 0x18cc16585db01d20a541528db110ee2d140cf8b191dfe003c7a88b471d8601bc26e8baf1dae26f41ba80f7169212b429c8577061e3dc47a08033004600dc2fb8809089a11544e485cd10523062033cb471766071c2c584bd07c201943ad40499bd233440898ce516761c5c0b486e50092356c0ac860916de00bc20e83450c6623ac59e80050bb62cfc06b8015028239f47438bcd07362c6477f8f5100ce3dc45a484ad1dae025c7a04067968a15dc5a4405d86920d3c5fe4049800a01245a08b3b0b7e303c42684ab136a2bcc33c87b100b62a340ec80d104a60c9c39b844f02921fcc3fd868905ee05d202dcb41140e016c24787370b65016e50387f30826123a024cb41141237a459d871719a233940b4802f1ade021c3cf8b41137a185c6de8da7026e182c73e81130dca31a45b78e87179a2d141cd830b083a0d143198015167e00147a88ec301ee3b2c07c8b491e8212b401b85771ee100fe1848316805f00bc5048b40807703442ce402f800a176c5a28b4916322d1c1888c0f16822cfc2ab803b167a2d141a1809b167612ac21987b101a216fc129825d0826222c21082f909be24a44998399160e00ba01dcb3f0aae2d24188843306860c3c29c8115004a00cc4ff8421066603b407f888b0eb601d403b827704fa2fba019cb4912520ef41d38a070eb6163c178402f967603246314005800a2d02004cacb0f620022002c00514110076319801c803f0f040914019967e2d240748b45069e06cc02d80330a12158425a8085003100160028b41169201245a38b4515e61ec400f8a250ea627ac01d8b3d16822bcc00f8a2503762d1c0248b49000a01746b78b450f621d4c4f5803b03c200bc7398ec319a2044c59f8d6f01621b945a28049000a00ec6ac8ce704e6182420e8de916de0d1431984dd1dfe2d242bb8f71095a3d047a88da7007d01761628447167e30441588311035e2cf40dd815680772cfc5a38b49061e10cc29c800f033e1c3c1d3830c803f00bc77f8cd102262cfc6b780b10dca2d245a285771ee212b45a08f41009203a47618b471bd23d4449480b9003e27ac02e801f13d62d145a3804901d200bc49480b91dfe2d046688113167e35bc05886e5083a2d242bb8f71095a3d047618de91ea206ec673803b1ab20784139860916de0d1431984dd1b4e39cc01f405d967a356c29c800f0426153c2eb8da7057e2d8c06b810d10fa1bb40e08633002a0dd407b87190e3e1014198820106fa3da456a826b1dae202201fce87155a00ac010821e807724a46688113167e35bc05886e516922d142bb8f71000a2d1c18784ad1e8201242198ec31bd23d4429c800f0426369c186887d0dda162c2c68b6f0c66137401d85550a8e143473985dd00ba00aa01dcb3f01d204c446b88931766270200fcb45168e0124074802f125202e47438eff16821ec46688113167e35bc05886e5169215dc7b88005061e3d042198ec31bd2314c03683e9003e2d1c5a28433168224a45a4830f0f620c741ee82d518a601b455f8ac5009203a401780b91d0e249c4928eff19a2044c59f8d6f01621b942bb8f71000a12b47a08ec31bd23d4442683271376369c2da887d0dda293c5328b6f016e39cc4588aad02ce137434488130fe61fbc59182c1089e1ed45de802701fa1cb42df8ecb19ce05b42ee805c803f2cf46ad8539001e084c0ce819f0b4e175c6d382bf08ce2d8c5388255043e2e3c43e86ed08ea3b5c38083ed038221ec61684dd06ea02942e185cb0e0a202414f8719003d00be5a087b115e62cfc0028b45168e2d2418780490866247c01783c1115e1d4c4f589e700d601e448f89e913ce1a6c463899116822afc56289eb118a2cfc0c18b49168a15dc1628b47061e03a4219884d03760c9c01d861d07561c6c30084f70102293c01f8067069210542068893015a2dd203ccb3d0a72003c03c4081967e15642c08a5903fe29e4296403b968e2d2418780e90a72067c2ca82f1016e243430281db00ca0292002cde919a2044c59f8d6f01621b946348b6f1682159c5a48b450aee3dc402482cb0c2e36f45a3830f095a3d0407484331d863d446d38db1137a090426e816f13d602fc6f4804901d22d247a08b41168a2cfc2bb816f05962d1c0dd803b000a155c18880610636004c05c83bd0101001601d8eff1bd201240748b491e822d045a28b3f0aee05bc0dd8ce713d63b0c66881131ade02c43728c6916de159c6d38db1137a090426e8f710c2e36f42568f511d0e0dd407b872d0e323b2c38f839b080a182c198820106fa3da456a826b000a2cfc5a28b47169214e4007854f057e3b5c404400583c2001205fcb3d1ab614e4007819d033e153c09982bf0c1639f463b80791dfe17f476587ff08a61dac05f40798f622bcc5a48b47123e1d4c2ca8415061900ee6f4804901d22d247a08b41168a2cfc2bb816f0376339c42689e913ce27ac7618cd1022635bc05886e518d22dbc2b38da71b6226f412084dd1ee20b2c30b87b115e636f45a3830f095a10cc7a8891f118a26a41e088af0d361d4c0358327158a2afc7398c250756263430e8e7b0d7e18044c8871b01ee13dc01d8e8702e2078410c8ecb01f20cdc38f8405066208041be8f6915aa01e40338415081a01b4357813909ad01e66ac8b4519a229640d88a790c6e183426589d100f1019e5278223018e) (q (ReplayFast.packedGroup 6 0x2d1c504400d8012007c29081450bb6001400e8b3d1ce633440898b3f1ade02c4372841d168a10cc2088b49061e1ee418e83dd0b0a02dc6d3887d0dee36c4422816705aa1a243ba8343050e16ec55f8a3914f203f46298acb00da3b0c743841b1dfe3dc46ac84ad1e823d440978021103e203c4098ce70db6240c28282c10c662ab45ef800d067a1db200fcb3f000a002400e8b3d0f72176c00f89370eb2002c3ba87890755007e5a28433000a1ee400485db063a2b2c7618abf158a2cfc5a48c53003e0c3c422801d167a1dd41478d6f19a235642eb84ad1e82044c05886e5083a3d440978af3005204b46738a531dfe02e413983dd00da3a1c30482d50dfe1d7c05b8a0102ce19043448da70c2a39cc532881316461bdc07e82c10e02008419e84dd0db600aa00fc005167604ba00ec01d168e282200ecb3f003a27ac4f489e7000a24dc011801f028a2d2400485db108a1ee43c48049057a1e94146828904ea20fc00588cd068e07b45a48b3f02b62d140af830f086610444868aed188a2dac40b814c803b2cfc5a48b450a7200143dc80090bb60c7405b816115963b0c1878c530b4e2afc562801f0a423dc466881131ade02c43728da710fa36c40a28213095a3d0420e8f51025e2bcc0148a6f19ce294c0668eff057a1064219834308160d3c486860514ae29541f48059048e29e409380fd00aa17745c781c11ce62bb41a2801d03ba356c19e4023967600ba00fcb45167e2d245048b47061e001429c80090bb621143dc8433003e24dc4f389e90f120af4024883f00160dc42b888cc803f2d1459f8b4914122d1c1878539000a04bc59d819f006610cc00f8b3f169215dc5a2401f9ee233440898d6f01621b94109801f1ab6175c5b18609083a369c5c781c1068a3b0c67384ad1e8200242ed88450f723d44014831d18a63bfc05b83dd0b4e059c16a868910223b5c3198c490c1a1374382833d06ea05e200fc00500121ee459f8b49168a14e42ed812f14122cec5a382cb033e0c3c2198a3106e201440ee81c503a6249c05b8509063a18041f14009800a2c6c00f8b470011007e59f8035167a007c010cb45086600145a4830f0eea2c6c42287b915e62824010869d126e009c6298bf70e6e19341f087f30d91008658d87b90eb21e2400587fb07c61dbc0248571068d007e6688113167e35bc05886e5006e339c01a8d59167a175c1398609083a00145a484ad1e822c6c0118f51168a36f436d86171412371c1a28ec3003e3bfc21985770ae63dc4743863309ba39cc0158aad175600842f4810f0095007e3dc86a1003e002c1b64035800a2c6c01a8b47001101263c482e7004d00d65a28433167e008c0cf800516920c3c29c8b1b108a1ee43d2819d001e1e4c02d806f006a1c3c0c0887b074e02a407082bb03962bcc2fb856105aa285422a88d913d6314c2d383e9096209540e385d5051500d65a284330046016c76b8cd102262cfc6b780b10dca00146d3887d083a084c6d880491ab6175c5c781c1068a15cc3198e871dfe2d242bb8f710f261e940cf830f0a7200dc67384ad1e822c6c7a88dbd0c2e282401981331d8617dc5d584dd06ea115407b80350e320e6c026850280b72cfc0028b451692008c0078433033e0c3c29c891f00a32d2458d8a0900660254508830c80932cfc0ce8b450046067c0028b490a722c6c3dc80490d4224dc037831d016e05840ed824f0c0a01945c14049800a1dd40118b3f001e06745a2819f16920c3c29c8b1b0f721d64005804900de01440c0887b04b602a40e583ab0ac2076c62984b080a32d142198023009215cc7438eff167e00143dc8b1b0eb2002c3ba8b490aee3dc43c987a5033e33440898d6f0162369c6d886e510fa0c3c29c8213006e339c20e84ad1e8221146de86db0c2e282401988410f1221846e383450c663b0c2cc85f71ce60eac26e8287068e1154556802701b604fc028814916462ef2024cb3f000a1ee458d87590016007e48f87b915e6007c3c489e3068d00de002812e805f00140974023800a04bc59d4005800a2d0200dc7b110220bea002c7b114122d147a88de9000a176c0178023167a2d246ac8cd1167e15dc7b88b191dfe3b0c6d383351dae044c372887d16de1bb431984dd1d0e00dc39e801b02a2054c31b80831ce62ab200dc023167a2d147a88de9000a176c0178b491ab233446b785d7167e2c647618da7066a36c408986e510fa2dbc376863309ba2c4c586884d0036087c0358d8080373b5c7a08eff0aee3dc42568e871ce6006a01bc617168a3d446f480050bb600bc0118b3d169212b46ac8cd11ade175c59f85771ee22c6477f8f41168e3b0c0248da7066a36c476b81130dca21f45b786ed0c66137401b8c0f16262c34074884d1d0e016c546807700f205540a88153113618dc631808319ce2f3454d80c3043d01e66d38b3d109a39cc00d806b043d01de5a28f511bd200142ed802f00462d242568d5919a235bc2eb8b3f0aee3dc458c8eff1e823b0c6d383351b623b5c08986e510fa2dbc376863309ba3a1c6c0821f1ce6006a02dc63b140e016c16a892904b201bc61680e1126501ae6c187a317d21ea409f40379d0e36f44de861706ea11e401a85c5073620243058eeb1dda2b4c1fa897704bd008e5048b3f19a2044c6b780b10dca37a40248005033a369c376887d16de) (ReplayFast.packedGroup 6 0x4403740098bb630a2001c017167600145a28b410f622bcc4da8679095600841dd84331692008c01080051692161c5a2830f08e62d0421983bb002e2cec33c89b515e61ec429c87f702ce00246ad884d0c6a31cc425830d05aa000c4dd863b0d1214ac54a88210f4100265a28005169211cc010815f167e084c6688113002e339459d871702d21b946b785dd0f3e18245a086171b4e0064191841d003e02346de80d5175600547438bcd0012001400b8b3b011a11cc1dd85d1095626d43d88b4516361a4c37a885f05ae24443d28791180e2cf40ce86010c5204ac00086e3073e2cac5db40099bd2182c1cd83eb01ee12b47a08433077617447b88f51008a3b3407c83370e3e00bc48b8ec3026a39cc3658a710b4a00243618b77008500be5a484ad0ba23bfc09e4023967a16fc4268b39005e243c011402f98e6212c16a89bb005e2494553832715562a542da8351149e26fa017c0d112ba094c2958737082630c417b402195e6005c59d8b410c2e3dc40028b45168e3b0448789171dfe2d247a084731b4e00bc5a38acb09561ec4422847d0a6200843c8402f80463b5c128802f11520f142e440239596198c2558679136a2bcc3d885bf109a018c3e18661146e27e441182530ae22c3431380231142310c476402f9ea212b46688113002e339459d871702d21b946b785dd0f3e18246f48b6f083a007c00c8a9b002a0dd423c87190e3e00142e88b3f1d0e2cf46ad814104260674371839b179e3b2c6de807d017900660b48d6f0bba1e7c00c8b3e803f0d14319401d96de1bb43194019971e232c1634017809a00740028b4501260134002801d002e2d1462083bb08662ed41a48b41007600640838b490b0e2dcc6de834f08e62edc2568f41109a03a42fb84551dae286430b87b11dfe3a1c7a88cd102262cfc6b782cb01621b94634802f1ab2175c01a8b3f168a0014026801d176a0d241dd834f188210cc0a28107169211cc5db884d01d21ec458d81110eea280c00f8135109631cc16a89bb00922d245558a950ebe26fc1a84049809205741734049967e0b2c5a484730b0e1d7c51c862108ce022443a8a430992014c5168aff0a0d00d66f4822f0232159c5b7827f04b631143198da71b6226f400a8035000a2d24239801d0b0e21343d88af3168a243c5cd801b0c6a1e2c16984f702c500d6761884b06ea0b5402c80f713761c6438f8035167e00145a48473003a161c4268b45020e2a4c0dd82e706a218740b3871b0be2158426084c906d60d9c0298a2d025201fa01ac035151e050c54282c115a6182c73e87ff1ce62d5c02440359e823dc474385b5149e0bac0448ecb009500be59f82cb000a2d24239801d0b0e03a41dd804d168a110c3c1801f005d006600b8005003a0eec0268b4501d217dc2268455176a0d3c1a48b3d08862d242c3830f08e62edc0728591098213241678bee802f2d040288b3d109a00743d88017000a2c641dd8b45169210cc42582d501d211cc1878c73026a247c5798b2d13520f04462804d167e0b2c1928019006a26a41e08af3123e1ec44628b190d421dd41b686ff10822634143800b13220f8c60a4035806a08cc11882db17ae26ec48680011152088c1938c1f11562204143897314f218fc3534035909a0b545a48473052209fc4dd8055000600d202ac9a90a560f544288c1e80a3001400e8b410f622cb45a483bb002e2d142198473026a0494007c00f167d01362e88004809703e476f8c49034d01265a484ad1dfe31047b8809e807708c4119890d00d100e616a89ba806f0d8401c40358ac2187c38d402f96920c3c07284c909822d2418780e509e614e459f800f05960c342208bee80572b2c4878b45163618c442289550f4a2d244f3853914921d2c2f9813a803b00142e8801c805300c41e5841e804725944d1899b0cc900865a38b410cc6221c22b401d99a2044c6d380d31682007452e8dbd168e2b2c3d88005121e028430b86631d823d445a28611002e3bfc00f8de901d22dbc76b8b9b068a0084119857b0ade15e4118890d083e292c74386330aba0eb426e87050046269c42687c3146e18d45f48b491e8212cc59181fd03320ad425687191ce614e401d8f710e3e2ab46ac8ce7177a35bc05a8c5905d20bac04f4023800a2d1c4878b411596198c010857b003e03a41188b450466243452583ad0aba28f43d88017083e15e45cd8b3d167e15140cf885517ae06f422b88a903262c943cd88f4804333440898da701a62d0400e8a5d014200145a3801f1bd22dbc1a287b1002e2d1476b80e91dfe2bcc3088dbd1596243c30b86631d823d4459f8d6f0d221fc4078822f016221547b885f7033a36c40de89b708a62cf46ac89bd1692191c31985d71e820dd425687a709ba2b4c23c88090c161c641358e7d0ffe1c7c56a8ecb0bce010a00fcb410f622bcc565890f0cc6211458d85310c62252434689f9126e066c3bd883f07861fac4ad401d968e001411482c516822b2c3d8890f0cc603a4579801d0f060a5c59e8855189a269c51b87ef102a1fd440787b512b625941e187dd0c3e16040c8852f133a1b4200ecaf316822b2c3d886630c62211458d894913f21a3449b877b15e900364868a4a800b00145a040099dae03aa002c021000a007459e8b3f0012176c3dc801f028a003449b89e90eb2002c1a380488043))) (q (q (ReplayFast.packedGroup 6 0x2584499867d0b1e15c414a88ed115618044158a231376047c5b8864f05aa115404785330a6a199c17f85ec801b001400b801b00122cfc0018b45086615cc4538a7713ba2cf42458b49109a1ec40748afd001a1084212859917d61f640c48a390c022c4c58688fb002a24944938a8d064e16b40a1868d0b6612bc35a88170e7a1e0429582570b6211ac0fd867d0fda099c28387f9003d00563d88b450866000c02780d900720b22004c01b14121ec400189dd002e2bf40028b4508662d241878539002a00842ed85cb0012294c1f4806d167e067400784670b4e134426a876104a900865a28005002e006c5a48539061e03a4219802114321bac1a780328043000c0028b450866005c2b988a700362d2400a8539061e28240748b3f059606740cf878315ca0a540138433028a230c464859906b20efc12e8020804f00cc0018a77114e23b43008b45167e067c29c8425089a115459f85090f9a019a012c145005d00860558252803f1ca4343401b802e03a40028b45086600ec1dd85d100d20064212814500361744074878305962cfa00dcb3d007a21340018a77136e229c0c487d915fa1ec45898aa7161a2a3c06c88fb0e7a16ca00bc00315fa00145a284331676009450489dd0f6212ac5a4830f003e176c0048ab70a46294c1f08ac5157e0b5400b801b000a2d14219834300062bf401289dd0f62007c2ed8b49061e002429c8020802f2cf42458327002e18bc38a8a750e4900865048afd13ba1ec4529806d07d2169c32a401f967626d459d84ab000619e457e8971003e2cf42df89ee803f000c59d8679000a007c1df84a8803f001400d8b4508661e540288488803700145a28b49061e00945048ec30f62000c4ee8cd10226339459d871702d21b9420e867915fa10cc77f8de91d0e046c53b88a7136a2cfc6b783d7010e3d0401085db0b96170c1fb802707d201b42458751037e2cf46ad81410fda00d40a7853909f22dbc0158b5f0b4e369c072801f06ea2f3407c804514e213441358337003603ec0a5809911ad008659d80251e8235bc0438003000a19e445389b507ae2cfc53b811b1d0e2d145a4830f14123b0c25587b113ba33440898ce50e2e05a43728afd08663bfc6f4800d004203140c486970b31008676b8971097e25644f7825d0ea22cf46ad81410fda14e40ce8213008608540a78da716de1e840158b5f003a0dd45e68a21174203e476f8045030601745fe826b066e1ae423a802109b6152c4ea802d057d00960028b4516920eec21985d1167628640268b4508660eec00188a70ba22864012867915fa0234060891312b2095c4bb8c72804b19e40018afd004a2d12028c697136e2d141a18b3b0cf210cc0018399070a0e5c59f850b0606222c12e817f097e033c08b404d9676000c5a2862700e2031201ec00314ee277451c402f946219542b08164805309ac19b8020804b28fc4ac897d18e5006e25184b9095a009200bc84d095616744f88252801b0d3c4f64005968e001400184e6800b2d140148343001a2cfc5a3800313ba2b2c4878aef1572282424580051676107c2bd80b2800b006c0018aef121e21343318c550cbe001444f86970b3a187c4528017090900a60068b47167e28244878acb000627745778ab9114e2d140148b3b01d2122c00d802f0bee15ec078402f94ee00f2014c00315de243c4538a770956046c4da896b0916006c4f78571005e228c12b400d968e28245a3890f1596000c4ee8aef1572003459e8b3f168a00a459d8b470006244a014c343033a31941188028801b2cfc59e8b471412174400188a714ee06743318b451596243c3d8800d0006243c4538c62801b2cec16580e911fa319400683630f7e08c42bd83c9037a064c4868a3d18390126001848b132a1a6c0b589ee807b26dc06c88e30ae100ae743807a801b03a42e88b4511fa1e0c2bd823100190096024803d03e1008625184b900920cec10084ad0079005e21e86e0800b197c02a4003967e0094002800308e62d22001cb450042001400183610ba200ac1dd8433002e2cec59f867915e62d245a080f310961ec459e82d5109a01445a08005000600ac01083bb168a03cc59e884d08662d2442582d50f6231cc5798017167619e434a891f1002017c4d6897d13760132028c6b70f2a26dc34b80ef11160b6c24e89bb02ce0d443448a9510260764026c2570aea05dc19c402b800a00841dd8b450866005c59d890f16822b2c2e8800306c22d242c3830f08e619e4579865f00561adc3ca89b70d2e222c0ec8055167a14e4178402b8a7a2c6459880528043008459f8025968a15dc5a44021800a005c59d8b410ba22d1c3318acb121e2d1459f802106862bcc32f8025167a006c426802b009a2d1c00b8b3b12ce0474288404d80aa095c34b861f090a292c1e3857b078a24cc5df402b802e00845a38af3009900965a28005169211cc00b8b3b168217440288343168e198c3d8890f005600940ce85390dc602441e58a4b15ca032c2ae82db0d220a4c152848511b228bc27884f3085d0156426801b0175014e58c8695132a1bcc04540459dae0112028c2cd0b2e114413c404d967619e44fa88e5174d012e59f81af00ad00f67b4803c80933dc420240458cf611e2021c1590c1100d65b18608805f146c06e402395fa02ba00cc5d1012500562e181148023) (ReplayFast.packedGroup 5 0x2d1c5a28b3d0022001400488c516421a844ca834302022cec4e189b7108a198c0238b3f033a2d2429c87a50026319c1b980a280232d245a28539000a0024462800300e62e7406f8651168e11cc187858708660ecc186400f800600143ba8009164228745ca8a650ac61a844228b470cc6265448586d713860a0c4db89ab1342040c59f872918cd00364228b450cc6011c187853915ee1ce2004c00d000a002458d80030f72029c4ee8aef019a2cf41ae848a801b002400280030fca2d1c5a289dd15de1ee458d8bf708662d24528830f00da0fa406685230a722d2458d802511a100260028003168a1e942e88b3f001a10cc1dd8ba50f2a17dc0a289b714ee229c0c488ed0fb2002400587ab15fa003c008808d16910046105878d01b2095c0eb81fb0cee0044090814710d100460018afd0a36284c3a8848e801f000c57e89b7167618e433c802303ae15d2006c00500061f945a3400980061a7434c851b107100160018a77001a00240018073078200140078b3d0916287400889df163228e2008c0090782000c002800d00e6003c59e848b143a0c9c172400f969211cc2c38b45061e2cfc1658003033a14e400780e5106a30242628af8801f2cfc0308b450062067422182cb00062f1c1b0804b006e03d400784e10dce142408289d90716311412a84cd041a08442e3803e801b0024002800300e60eec0048b3b000600341e08109064e122c50e801113ba1ad2008c00d00120f040018b3b021201244f7800500e62d240088b0f0c3a21340d08587168a0c3c0018afd0d2a10cc4c386af18e61f54389897a80232cec0048003001a0f0408489ef168a18741938049000a2d242458a1d109a01cc57e81a10d2a10cc1dd8b9518e6212c5358a6505aa1b4c2d0897b12fe1f52006c0050012000c0398b3d16922cec0068b3b0cf226b40018afd0d2a2d144538913086603141dd8ac118e604d41fa852b04c209541a18040801b000c5a285390b0e0c3c4d688c5122610cc1dd87d918e604d423983b311810026001801b13ba002459e848b001a176c50d89270bd5003600480030036277459e8f41169233440898d59066a1b940028b45020e282476187b1002e03a457e84331dfe185c6f4857300223a1c76b8a77114e2cfc6b785d7001a26cc4d18a190dd60efc1de8a53069e2434027827b126604645868c2d021601d42c789d11b4e36f463485f9096a1d7400e8ad316de0d9c27b8a231536182c7398e9b18920dd40158b5717e2202407d8028801b005c002801b00122cfc1658003168a10cc2b988a714ee00444ee8b3d09162d2408387b101d22bf400683bf077a0f5c027809d0156)) (q (ReplayFast.packedGroup 2 0x122c1b68b3b0016302400c800e800300140048b3f07822d240018073168a2cf429c819d0022004c1878587090600543bc877b057a2294000899f000626b404e400196760b2c0308b3b00022d1407383a70866038c229824f001a31d200ac003001201cc0098b45167a00440028b21108a1aac00c8b3a8027) (ReplayFast.packedGroup 1 0xb410002001c59f4001968a000459f8577169100065a08003168a001400480730f560f0459f800117e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8081000809000008040002000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8081000809000008040002000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8081000809000008040002000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 174, 183, 204, 207, 215, 228, 235, 243] 0x8081000809000008040002000000000000080084000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
