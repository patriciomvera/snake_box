import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcbd9031e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469893)) (.fork (leaf 0xea19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x85)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbcd722e2)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0xda19431845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11a804)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123896)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x114197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122814)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12689c)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234466851)) (.fork (leaf 0xda1a432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc32835) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x124898)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba354668c5)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe35bf37c)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba15422815) (leaf 0x11d88a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233464851)) (.fork (leaf 0xca18c22825) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5d64234)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4778ed)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd5da4246)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2e45a895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219431845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x104169) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35469855)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239464869)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc778df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd95ab248)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1288a0)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121892)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1be2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b124a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xea19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2844e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4d62234)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd4da2246)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11f80e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c43786d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762cc49833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12781e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x107163) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb0d5a2b2)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb8d6a236)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd85a9248)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c678c7)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe45c124e)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3ac728e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19431825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746689d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd65a5348)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d638c658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c428831) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a25449815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f2fc)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda13425845) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12589a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba1540e815)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10817b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe65c5250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac678cb)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x121812)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d439865) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4561234)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd45a1246)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc4d82302)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x202384688a1)) (.fork (leaf 0x108a0f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x103163) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb8569236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744680d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd7da8248)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394668c5)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe3dc037e)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61cc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6785f)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb2362)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb255d2b8)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd259d338)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba56d236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10714b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a899)) (.fork (leaf 0xd219c32849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe5dc4250)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c4784f)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11d80a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0xea19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5563234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd55a3246)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce19c23827) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12789e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb155b2b4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x105e04406))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15226444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235469855)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb956b236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128820)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18628c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11218f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e234466891)) (.fork (leaf 0xea1b434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xea1cc32855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11b806)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x124818)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23646b859)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66851)) (.fork (leaf 0xea1b432863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61b43584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15623445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x123816)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b9370)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1a1) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcb58f240)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5388)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107642981e288371e944bc42f985f2294220cc6d914a9105628c8a5488271db43ec4411948e228c31a43e9853e0a640f042a9888e113c053847b03c90a8e15482a287c71a5c0f143db86f60ddc0f241838306292a1d5c80d15ee20421d0c9011206078a1cfc81d102e079a1ccc3ef0a410e4e31c8a46872322dc4618a60867b21ac1c8433b86760cf40f0439190da079a1c1c63d148d0a8e15181e086e7154c37f4339906e20ec0f1433786720cdc0f04365901e29421b1ca4707a60d2604180d68123291c1e9809101ad0d06196832b03c10cce17f830503c90c6676c8ee8847b08f4697430b847a34b2184c23d1a550bbe11e8d2885d708f469341fd83fa310a174c1fd18810b9e0fe8c3e85c707f461e42db83fa30ea102c20518690b661028c328577081461842b9840a30ba14ac205185908261048c168527082460a42918412304a147c20918210a361048c0e8517002c603423184622ee2144c231176d0a1e1188bb4850b08c45d94207840e2e62106c20d17110a0e1068b86841f083c5bd4203841e2de20ffcb6b03fe080c5ae427d83fe2d6212bca450b91094e52285c684a329142e2424f948216d2126c88b1602223a125c8a91196223a124c33303c1091e52884cd048b09ec17842438ce219cc530409981320782120cd411a8608fe3c5827d14a108f669180011a4908ee38287070e121c2c0f3882b105e29820bfc17f149508e6482890703c508465c880931725082e3048a4c8413302c0f68c0c840b30a461581279496049c526869914a5080660c8a8d183507f661b81f1187107ee5fc8bf7179e2a1c5e8400b80162f945fa400b847208ec1188bbb044a2eb41088b9d041a2e3c10581fd0402081410481fb00163b9c7728b1e8017002c59641fb83f62cea104c209168908161028b52840308045b141fd83fa2dca105c20b170108ee5de8bcc847308c4112820717c22f8c5e78bd1177a2f245dc8bab17322e4453f8b9283ff07fc5a381e9169107fe0ff8b4a84632ebc0f78bb0844b081c1088b9a840f08941188207040607fc5b68b6f16ce2d6c5ae8b57169604c45a44231841e2df2112c20d17150846108820f04162dfa108c20d1719083e5ba800316ed08365c181eb1709082e0fe820716e107f610081fd16c10806102820116a10816104820516850826104820b1dca3b8c58e420b80162caa104c1fb1671081e0fe820316bd07f610081fd169d080610282011681081610282071dc63b8458d420780162ca2102c1fb166d080e0fe81ff169907f610081fd167d080610082031dc23b7c58c420380162c9a100c1fb166907fe0fe8b3d03fe080476e8edb162908060058b2283ff07ec59841fd83fa07fc76f8edd162d07fe0058b2483fb2ccc0fdca43165d002e51f8b2080130024567800a83f30024566800a83ef0024565800a83eb0024564800a83e7002455f800a800f0024551800a800b0014538800683e30014537800683df0014536800680070014535800680030004534800283db0004533800283d70004532800283d30004531800283cf29145208a5c83cb290c51f8a5a83c729045228a5883c328fc5218a5683bf28ec00541dd9472002a0edca3500150766518800a83af28a400541d5944e002a0e9c9ab00150746470800a839f237400541bf91b6002a0dec795000d06de3c9800683671e4400341b18f1e001a0d5c78d000d06a63b28002834f1d8c00141a58eba002a0c5c75b001505f6350800682f71a7c00341798d3a001a0bbc69b000d05d6340800282e7187400341718c36001a0aec619000d056e30b800682af185400341558c26001a0a9c5dd000505462ed8006829f1764003414d8bae001a09dc5d5000d04e62e98006826f168c00141358b42000a099c59f000504c62ce8002825f001c2cd8004825b001c2cc80048257001c2cb80048253001c2ca8004824b001c2c980048247001c2c880048243000c2c78000823b000c2c680008237000c2c58000822f000c2c4800081fb000c2c3800081f7000c2c2800081f3160400440f78aca002207ac563001103ce2b0800881e313a400440ef89ca0022075c3e90011038e14a800481a70a4c00240d185220012067c28f000903361468004818f0a2c00240c585120012061c287000903061428004817f0a0c00240bd84a2000205dc247000102e612280008167090c00040b1847e0022057c23d001102b609d8004815704e400240a9826e0012053c135000902960998004814704c400240a1825e001204fc12d000902760958004813704a4002409981fa000204ac0f9000101fe07b800080fb03cc00040798162001203bc0af000901d6056800480e702ac002407181520012037c0a7000901b6052800480d7028c002406781420012032c09f0009018e03c800080c301dc000405f80ea000202ec0730001016e038800080b301bc000405780d6000202ac0670009013603280048093018c002404780c2001201dc05f000900ce02e80048063016c002402f80b20012016c057000900ae02a8004805300cc000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x28aa381c0050f2d1be64958a528def24cc52946f5901229422bfc1f90afd036e06d8a468c6b18d452346e58c6e291a369c72d149d1b463948a4e8c3f07bc30f4255800209521d5c3ab14a11afe4098a5087d7203452840ff83da03fa0f9c1f307d51ad60f5807a81ab035452340df81be291a06bc0d7148d036606c8a4681bb0374523403583d200d20c2c185149511ae2358a5288e711cc529447188e2294a237c46f14a51abe0f8813c830306045254069800601a2341c1ed0d050bce1798a508d5b07e451942fb85f62942178c2f114a11a9e4ea8a548d47002451e46a1939e295234fc9d714a91a764e98a548d37274452a45178a2e295232cc65914911a660f585de8cbb197452446558caa292232bc65714910a463958a4e850f1c9c527420f85220a1c6008c0303f62f945f58bd5177a083a143c2870d321a6c1438bbd041e2f5c5df82850bc6084414182030c2609f45aa8a7516ad1a6e1438bd117aa2ef41074699979e2f545de820e8d27227c126468f855a0acc0f0468b94aa283c36c85ce8d13222457e888e8d0b0c6c1ed835a87f70fec0f0468192f62bfc4ba46138c262da2248c4911d5919fe2488eaa850f0a1c5f8421184222e522f1c5e3174519f64cc897a84ff294413f84d9052d19ee0e38a8f039519e674389a11d1119ce08780ad039119c66ca83071b2d196e665870d199919466658711199919364628a488c8f228c2c1888b0f4e078a322c7b9055e222a321cd090c32341a31fcd95103e365a31ec6f9149918ee13d84728b87170c52446399312174a316c31b077e0d62314c3c307ae10741264187830e292a311c74f1491188608f8a4a8bdb27944ef8a608bcf17b42f38a470786035a30ec2670a7e111a30dc4d5028612c22dbca2d0b6d186652787551491185e30386548993132452a42f785ee294230ac6b10d66078a2d2c3f70966111a236c46d14a50dd626c85ba851707a42d2422588f210c2104c79d130e1f82103c841107a078a102c37906ea297a100cd95062e365a0fec88d160a2222005c2010c2a07f4102820d184e08240058bbd040e2f1414581fb17b1002e14581fb044a2f745f9800b181118563048c508403318c63086150402314a30ac20d18460b6417482938c12313a106c2930c2a0a1c5f9820d044a2f7a30acc05050e2f945f74287841a2f6c5de820f83fe2f02106c1ff040e2f1a0ffc2870c2a185c106820f0c2607fa30bc211172d18562f18ba48c27184c5248b650b862d9a309ca5114962d9c0298b64800f34540038d168c23353c0028d508c1f35743dc8d5e8c1b292470b83e71c31182e73e898f1cfd0a2676481f91d9508c676880091da508961038bcb0462178c1128ba8840f0a243058211040d182e2f18ba68c13311452786b5188d09066a1824114a60a046a045f787da0aa22f9c119031a061a110cccb044233322f7ca5508b210744e745e3973e082c5d045e197ee2fe433d867903cd17763d388a30b561f62166c2cd05960d622edc1ef03c9176613a82ad04a9175e3848707073d175600082a104ba09522e9c97b160625da2e8c94d1269173e52a89cf160e2752124c32f04911726032806b0389171e03c80730389146e28d8a548b8b295450688f9139d16ee13d84688b6b23c447981e28b531ab452741579492195c0ab85a78cc6079a2d1c63b148d16860a1859f821606340b4459d8f5a1ecc0f1459b896a0fe422341d988f611f40f241a583a206940ec8a60881b103c20681e0852f294417d83e7149103de414883303cd03d600280f701ea0a5a0abca490cae055c32a459994a6027c056846e8b2f023c06b45959cba250472f43f58b2a0fd44ba459592ea23fc5294593838a29ec0e44591821a10c22c7ca5304e611ec2c6c473152611b22c5c8b9118e29822c4c5e90c69107642a841c8b0f1b5c36a85858f42078a2c1c8530f42222a2c0c855111515f6389870f14c115ee527874f0db21cb22bcc7410e5115de3d1890512ed159e29f83508acb23f447d81e285eb0bd4528456398fe32522b0c8c91129157e2fd86fe8abb2b5c32e44d187de134222dc9ff08b510b62f0842c8ab3292c0c48a930305155e4978af71265155626c82f682bb1a2c341415582aa057432c45539d2207d474944eb914613aa2a8cde306fa37922a6ce5d1cbe25344a781e68a931d045274547863e146229dc9ff14161102105c20b149114d66dc8dca8a47388c0f98e2489cb3acc27244ef8e062932276c3f70a2d13ae3cd844a89d31cb452744e794a2135417a448989123af2272c4891d75138e49d893914c10f9e46c83e714a1136e50389fb14c1134e3d287d889a314bc28f44c98a3e2a7428a44639262294a230ca4b08c611840c244c58e0e1c0a25ec6230cb112ee5038753147912ae52884d505ed129e299851a89470d5455483568933292c26a8182892f397423f8e5e89233a9c2a08ea889171f6457d87d689133adc0fb8eb88903228c4678480890f26343ce86ab12f1121637186e103c5120e1d089ce89031e94446445390a2114a22fca490c56196222dca0b14c1116636f86dd03c5115e31a8a4688ab291c3a0863488a7213c0f141898312292a225c8c91119110640c881b14c110ee11f8a528863112c554844c885f291c3a08410885b215436f85de884b11bc5578470883f293436c8a0f0df1) (ReplayFast.packedGroup 6 0x1c024a4c9a30d45251e4cd8943930625f24a0ca47007e03b406c45418a5e150249ac165151605aa499c26506ee0d62498c28715c61b4a497c1af035a0ad2496c5ab051524ae11786d2924f051c0f045578aae294a491c6a90d4a078a490c5ad05150fce1f983f103c1242601c859691ff242452a840b881623fc529491991de239c264854f14a5245e0828915823e03fa43cca47016a21e2481c105027e03fa0aec6a502b923de52385f10cc20e4a262ca4d0d2a1312472c1e7073e1dfc35f48e391d623b40f148e18ede1c4a46fc73911bb1aac39848db8bf61c242f2c4ef15c21bfa1fdc76d0bc9067647583fa832f065c0ce83da91b324f449f81e6919f27a434d48cb8322010428e48c78a6615062a0869a91871aac4c4897e87f71dcc2f243f987f20fea2cbca470456165a45fca53141e293245cc87310c6022425148af82221304133861d15821112455c25b04a922a601c80b7028200d2443c27904a913462688a54910b04340b4487f8a6602141a8487b94aa14c40d6851690f3291c115808101ad21de12f825490eb1d3439986d290e706340c883da90df05141434237846e1b4a436c409080e0782435c4c10222219e0b08a9502c521960b58863831a06440f24839811e0d422c6c58d14a520be117857a905701040c881668c731aac31c4819845604140b1481594aa279c477869a856b0ad415b81e0902723d447b81e290231e0c389480f8352069c37c480d8aa237c2045c08b043e070206fca4701be29f406c480b948e039c404c08901b5201671e8e4e85df38cc70782ee8fef37a46fd47719b7e37623afcdbf1ba51d766cd8db0800f001c6c2475b9ade3612307cd6f1b150bae175860e8eb33344673475599a233b22a9c55319751d266528cba8e6b329466042db85b63252146c28d18e11cbe62b8c708e5b0a34635472b98ae31aa394c6430ebe37f2321c6110eba37aa308c2b90eb6375215cc2b90eb2370215cc2830eaa36ca141c2410c863672120c0070c22361a003c24105060ae40038d38848309046b842838c160a0c3a48cfe8c17182439a8ce88c1317343978cd28b9b154c3968cbc8aa7154c3958ca68aa70b6c3948c9685b70a543048c80852b0a3416d8c6c851b0a541468c58885b07ac2fc842c863328bc2e641ff83fe1dc2108c1ff17d608443058bfe852b07fc14a831917d912462a984908ecb154c3b247618ec21d923face5b1cd91f5e72c8e6c8f9f396c73547cd9cb239aa3e5ce391c911f2671c8e468f8f381c18547c39bbe37da3e0cde11be91efe6ef8df48f7b36e46e647bb9b22369a3d9cd931b4d1eae6c88da88f2f364c6d4479585ce35ea11eccf304791e4e67a823c8f23331c66e478f9992337a3c6cc9d1961002e0058c8c8f17002c645477197d60a520ffc77103fe2f0a3b8cbbf17ad08c6760823085d33afc11842d99d823b12149cebf1d8908361068c7484fb0834639400b841a002c63b420f84fa316a106c77105260ba416c820f041a30923b8c27d18bd1d9e13e8c5c84633b0c11844899d6a1222248cea509211d9675184908cff3a8433f47639d3e19fa2a9ce7b0aa51d8673c85528c2739dc309460d9cea184a2f1ce710bc50c2e70a830a8613384c18445239c22148c3068e1c8a47148c714475f9bce1d766e8875b9b7a1d666d787559b32190e6c18611848235b2173cd3f05cd0b8e69e82e2857734ec15d460f9a6e0ae2120c0070c1e184469a82411a8918463088d528c1f183c6b0423d9a0a08f2147cd03051d0a16680828485d733f414140078e920bac0038cfb0c86342a003c0071a311d266728735999e1cbe65c872d99461cae649872998fa182663482db851a315214acbfd04210a36305860905b60a5460e8bfb051918263048c488c172fa418ccbbf17a5080e5ab820285132d541014231863208c41448ece846308c476b43198632182c1448ecc8c1708c476a45538aa63a3c3058e848aa7154c74c46138c263a343058e828c27154c74b45e38bc63a2c3058e808bc7154c74a430b86161834710430b8a4638b2184c3090c1a387a184c5231c550bbe177860d1c350bbe2918e2685cf0b9c17782411a990bbe3088d5a85cf183c6b442e385c60b9c1208d4a85cf18446ac42e38c1e359a15dc2bb05c609046a442e38c22355a15dc60f1ac90ae615c82bb0482351a15dc6111aa90ae63078d62847b08f415c86431a250ae60038d20851f0c2c14786431a210a3e0038d1e850b0c2414286431a1d0a160038d1c85070bbc14186431a190a0e0038d1a84fb09f4173820f18420aea13ec6091899084610882e305720a3c60f42118c12312a101c2850bc60844141820304fa184a392c045148d0f9e1f38a488ba3294c3bf85d08bcb00043d587850ecd177e0f585e50bbd07e60fc8a3280f707ac040807a8c77294c2a7863a8bb300042ec47238e4e293a0aec1ed02b9164623e85908013002451e45898b12291a390c1eb0bbd12f625e8a488977002425d471f86da2abc1b7471d80ce01dc1b54383948e18dc56d8382827b07c423e8119031a043409e451d82ca2a240b3451994aa147455e851882ab0554524471b8a3a295228ac51514a9147e28f8a5488d311a452947018e02293237ec6fd14991bfe37f8a4c8df71bec526471380021d9a0fac1f513611c4649a8a528e1f24bc52941f783ee))) (q (q (ReplayFast.packedGroup 6 0x7922e1c7af136113b652a852f09d9014e02985c314a12b6672687cd0ec2122472a8e670c1a1d8c2728ad8969301d403781c0890729545078482968f0f0c1eb879b11212d165f281fa96871aa459fc5bf12410d3e59f834e9683023c591853f167f2ae41a84a698a660d424d8c8c911110e5e45283e7072e224a456ca4b023206340c247c7915a22cc530479984d21e643894289851229a2107c11318ce292c6298a41041e31bc641470b851226c233cc70b0f8d0bbe33c870b05dd178e14485e28a471c2c291476782261d9a175c9fd05d50aee4fe82ba8c13044c101860919d90b8e4fe82e28f2b27f43ca427d822609f259ec113041d0a36101811305190836089820c8573080c4fe81130572374a120c11313fa080c12040078406044c4fe80068aa7044c10185528b9b044c10185cc8c23080c4fe81130c210a0e101811313fa0a0c6d8472d8406044c396460b8226080c3054b3b8406044c3048ce6852b044c101829483f7044c10181fa8f1b002c3c6476185121d82248c28909211d9614487648c270a24309460d851218323e5c6790f951f2633c87c886131c2c184430b8e1638241854b398cf238d259bc6791c6d2cd645986ac96670784124827906cd00ee0b1803b02d12cc613383bf06360d42597c981130a2982596c3e711922314528827b06cd10ee52981e711b21dfc2314281850210ea06ec0dd14e6036a595c845108e078a594c0cd03c92c9e021822b10d52c9618d83db09450e1e36b8a4c8703332c10f8ccc854f0e041c38a5e85430a8415381e09647023c29f834e9643295436c8a110d412c7e4ad86d914992c761e184a296372fe43348bf68baf36ec2a885d69633293c36c8a4f0af61d3c571872685b7080c0898c6705b52c5e180830314bd2c563d88b1391822252583c33304e20bea582c7a71607226c4454b01948e010c1e9859694cb14fc5324aff8ce2362457ecd6b1ae52bee33c870b1c7636045288d751b1236946db8dc71bb637c470183091c6e390c57a8e3f1c6a148c6ff8ded1bae370c6da8af79b3e36843388d6b0eb52bd61448e5714ce1fd43b2860d15cf12243b184e515b11bee37d8ae70c7907fe3a786d703fd2bc630a89748f331e643cf81e295bb0f9c46482f094af135427087a5136b261c4be478b8e82023c523427f852e09fc21d400b82261e2c0058a4118c9002e13e800a8cf338bc47f8e30822730640898c1a851319e452989b51495080e1018a57148e16cc144470b9c1a382c3858adb916a291a56ccec704612b563008698899b294c13d84cd08d12b3e01c84b5159b04440b14acb9392270c37c437586ea294a268ca550a9e134226ec4dd099e25e2442c18d11092b2645283c311151556528827b0aa92afe521893303c92ad650788f913b12abe1f388c506e12ab626e84cf12f91da63b4877b0e2506c60d886f69553014452488c914a12a8e13d83df06e117fe2ff8a4c954323bc4ec4a9f807200d254dc1310ca904ee32c813b0ca92a5e508855b06e12a46332866714c126864d08a46951f292433085fb0cb9055e52481e70b7a055a546ca490cc217ec32c404b806e012c01a4a87899e12c2535ca4d14a623e4507899f0d2a29ac37b4a3b930e28ea542c7df0fc216cc4c781628e431804390400994160022541c9710d4124de3c4893683f3262c0fc4a7f84be29ee13b82548cdb00f401a41b183621be2335c66d0cd629824e3c39f138e079a53ac0ab03c929c61cf81e70eea1f82537ca4d141e27b24f8c9f10fc129b618681e494d705f43804a0994120022534ce570fea26c4533ce671cd2125c7258e508ed71dac3894a65811e28aa531ce511cc5068663c81a118f52976529811908fa109252dcccb0e2a333229cc5390afd175e6e1855f9bae37b2108ca4d073e175c2af41ff8c0218f20fdc1ff03f6084252cc08910c5295e144804504051c766b98d888067036c06b871d00660792522c0db0066035a521c08906f6128a520cc79032a31ea1c4cde30712379251fc1e510c600fc49a49b993722942236ca5308da2ab42384a3d9c7e394251dc98f144928e604382150cf528de14982e8946b156c2a7869c946732846544a3184f6153c1b84a2f847e0dc2516c039126928ae08881c2945307d45304a2799961c5c6664a2582221132511c6ff02f218f2004c9a3001128864c68976943f1db43894a1389ba292a503c2b1055607821f5c5bd07d528064d781e293fb34c41348d3293f7097c0f049af80020782385ce0b07ae383223cc479135d1c16382870a93ab275452949f195aa1f7a4f6ca4d0e0e25624ebc7790411039e5fc8bf701ce03b40f249d584f216323bec77d10d11c2e3858a6093a7376c6f849d180a222a24e7ca51073e079c3be86be938f1dd43ee49c59c86395473349c18c0e29224dcc789133e1afa4dace8709ba3a224d8c7610c1a12243b1829309ca0ba24d7c47714bd1e0e3c1876f11e21c4a384c70903cd26b66548cbe93571f6c57887dc93530e7c0f38775041117fe38485ff0dfd269e0be817b0e0105463bc87d902a21f824d0c5af0cc6168a2feca490cc217f432c49978a66145a4cac4b50c3526462d889950fb1180e30186988e8f291c45885b1148e17d43a3863491b7236c5264967816a02dc0f04965933626044be495d816a02dc436495b8a9e156c35049598d2a) (ReplayFast.packedGroup 6 0x399c30645f38be6292a484c03f032205b23c5c5330a41031623480c508e102de52383c3148e02dc4844745909221340f14647909a181434c45f799963334328871914c116a6195825b053229ea252c53f04ca17da24cccdb196a32fa23fca5105ee2aac17a4391907e2c0a126ca5b144e079a11fc83f0467227c44541ed808e013406a409d88fe124c52981e5129a027209bc9eb16fd040659b8e4280fb04243a2850b0a1213c42ba8a4f00fa04dc1c881010a1a08cc09b810100fa15d4278850909fa1434285824d0932293c1c8814701fe18840f6841d16f6294c09387a7109626ec527888d07ce0dc411f8acb03ba292445d88750862138a24cc08f0e7d08ce2528a4f0466293c36889230b52292c24c88bf01fd12960a384b5089a124c24a81e5007e2062119c78b046510c639e89930d590936218850909e204dc286824d13d2023c39f424d894a294c1268a4a894b293c2638a4c8863142428681090c8e143428484f1026e042425284b5088e113406784308c8f23a43238a528e8b142c278857500fa04dc3108582872327341c88621811e092a1c8c58311161e9c24241df84c2079209bc50909e215d4080850b0a1a13f403e8137149e1b6452641d7954a0d5209bc107026e293c5238b75137a03fc39d87450e82072404f84b5089a2d8c24981e4826f291c45189bd148e041449c8a4f16ea03fc48a81ed0e761cdc3a287430386024c09b862103be294c20e893d127e075c2d38a4883af291c2d585a2826f2dd407f812703da0a1c52588bf0e0227640eb841d072204dc4464939949e2dd407f89bb13c2228c44589bd0e6e077c4b9828687230f9c126863d14a6082c49c839106d9077e447862103be294c27188bb149126f6526857b1491245652389c912de068a323c24d149513a61328628894b272c4df84f10a1214345278a4b049a294c480849912461b4404782328933292c0a580ff024e293452781ff149109360a589148497229444d835482030424080814b1495040608085090a1a129447c8a5282071b6450889d88203040c523857516f201f427884fd0a1a142c1258103148e07b42ba8b79083a01f4278850909fa143428581090202293c3a08b6d149104065278b65028e03fc09389bd136e040424c814703da27a434486471146068c1f3824d0f7229f411781c301261a64105836d0c0a293224cc4b5089a033c0f2803b045e13a430c86211496155c431849896cb2d9436c8a4c96cb051c07f89d9117e292a125c10903da10745278b8116ca08bc39d81c3012629343238699041618141b68b7314a21a4c125835897031b645264b7386da2aac1b5449994a2013c24c4a7d94a20f9c09384e90c3218845258b730e1e13540f280c704fd040e084810316f207b420e85090a1a29f40a58a4a94fb293c2528a53098e2932314c35914fa0d4a081c57516f201f427885090a1a142c4de8b81020627ac4f381090b2618a45268b19149118a60a384b5045603fc226803b013e18a25c0c50d09e2142c284857500fa2de44de810313ce042425a84468c53033c0f2410383da107434483e7170229f4452862906a6222c3dc873f14a2293c4f48265086224c439c86190da2292c2d484d516e6040c0f24b81811e0d52517c787145d10c60a384b5020e10c407f80a103ca00fc0b3886314952de603e81ed0aea13c428580fb16f226ec5c08b79137615d45824b818f4e191c4458a47114a023c1aa4b7f87a6023c1aa4b7980fa13f4286850b0a122de452786d914992dbe08b80fb16de293a5bcca4f028e041407f812716f2212c4e18b7b14a61c3c11f836b1492082c5268b7d8e9e18f25bdc11f14952de607f89d9117e292a5bbc8a5111521f643e81f696eb052c5254b7394a2292c02784d505ea015424c4b718e7617d431a4b6f8e72248c3684b698d9a27ac4ec44c78db2283c4ec44a58c4203fa114c11f08d1027600181e680fb01f425284b50ad215bc284850d16d2292c2638a4d040a027458c8a48813b293404e82290af629225b4c10701fd2d863c3871296bb27a44ec407d896a2d842ba85690ade13c4284850d00f908ce39c8109046523d647a80b082072d7408180ff013e07125aeca4f0d9a2da407f80a316de24c239fc105062708ac0e141a39146222a058c7a111c101fe1898a5e80fb01f40a58a4a80fb01f408480fe80fb293c03e873f0e722dd203ec07f00fa07140e1809f016208bc1ed820516ea08ac0d18a4702ce00ac5ae87a511462dc239fca4f0d9a01fc03e8377013a1cfc36986191496218c08a816716e6060a5baca4f0d561b4436c8a4c813b01fc03e803b02d202741ed42338466070a5b9c02b07b52dc64e6888a96df18640c34b6d8af629325b5c8a511360d425b4c115149522fe08f88be96c312845b04b67815e08125b2ca490af629325b0c5090a1a2d9c2ba8a4f16c21e2c0a38b6296c3293c0f68b610126023c52384110b6216cc3688a4b028a2d925b3c10107b510be52385b1085d2d8e1178b6296cb064428e4b63820a00ea5b0c6e3139a023c3238a4696bf1ce439f816496bb13a430c81828203051c08080ff022a292a5adc35506b2021412d81e08b8f171c046835496b3294431f8d9e96af283c3504b5581ae01bc06c45a78cc2169a5a9c163014605925a8c79b169f228c4464b4d838602940e34b4b81c6)) (q (ReplayFast.packedGroup 6 0x4446114c699afe2adc6c04c65949a31945298eaf143a3ac2632ceaf0ab63ac224cccc50931066652a88f90d4d065e0cb81990409318e10f821b03c931860a28a4a98bf323c64886db949e1b6c5264c4194aa15d419384ec958731045e948299b2a20a46cb451594aa2b0c28a404980920792493c1011ca9169613385a48293052449347598eb20baa62ec2670a5e113a62dc75f0fed31661ed831f06b5315e29881c898ab0fdc2988a2497c70f4c5f14c51821a059a14acbbd14922f9458d8294968b2ef45a24c4f91363136103888a98972ce46c64c49975a24e2512c4b51449311e3d187a903c52b0e561851a988b1b2436581e298870fdc5e94c418db6293a552c60710d1171e18f8533011a171c1bd8aa506a530fe529886d04f608a2341c6b10d052be62318af90ded2f8e1338b4087770eec5f14c3d850a33546754c3b863a078261cc0a903c927f61b38ab906d11c963ef8a850e49190e2eb8b988a4701b40f2420386a201cc1ac41139812148c08989fd0406190c700428598120a12173cc0905cd0bae60482ea851f3024147479398121e4a11ecc09047909066048240800f3024003428398120a0a560c53f022211145608446986f0c6c1b3836b07c2081261ac9db152130ce451889484db09b412a4a5991f21c2e4cf897c8513392c52987291caa0a243fa8e3f0e1638ec2ca8e668a570d641aa826114b11496292852b17f50286529827b0c7602842344c318a5615fa617ca47007e037a2c3c3e7155e01b44de40618f4e161a02dc05b00c20d9a036c37100da0d9a616c54f0ab61a9a615c3bf06360eda614ca5510961a82613c73b0e6128ce66c84990cb628ca612c3310a3d308e29f81c29217263c48588ff088d208e6ca88231b2d14b6296857e900b398c73285951c76201204ece5d1cbe253c04e4c219b2a365c1008a6c983f00140f34c1d814211ca60dc0a7089d12ae5288333095530666ca80f71b2d305e34b8682982b1e941c84c13931e1e944bb46c78d8e2ad2608c4d914a1303e19186a0981b150c29786a6981729544778bd6981333e41178cf6841b08346338c6e942736b41918daa813b397404e8e5e89c313845098c0794a2267c5294c058a86279c1aa4c0394a209bc1b880d105f13006337867503cd2ffe022822b02d52dde1e18b76877b0edc1e483bd14bd2ff644d88a5049603341a84349948e07844b3834886af022406a807706ad2fee0c9818f14bd2fd62f4869895cb25f4572897497e7294c1ba84d904f62b042354bf198a61cbc6418c85148231943954233840e08ca50bca170d452fbe50786c713d22a8237cca1d0a9e1be25f6c76d040e1c4a5f5c74f0cb123763a788dc97c318543a787308de31bcc52486950de22f825f4c08f038517062e085bf05e12f8e1e28a5e97c3169c32e4bdf8126168a540ca470be219842d141cb83922a040e54bd7907e2f5a0cfc08d03c906660cc819f07b52f7642588c511112f6e665821b19992f661ab8a8106b12f5e4f3869e97ab1d3c1434bd394aa14c438d440b94a6153c20583748f1f1e3c6618cb4979b0c8c18d8688974b226c41f8894966f1edc4bb469f94aa1a6c577869e8f9736544188d968f932e9452a430b86161f2a15dc30b0f910a1614282ba84fb09f4643420d841a32223e5cb370f951ca659b8e4485df148c6f48e0085cf0bbc4fe820302261ca2171c2e313fa0b9c6be4b7b85c635e259cc2e31aed148e2918b388613381418444e189c2292a472c8e514a11b3e36786ab0e721b4253dc01514f529fe08e8b7a923323fc48c432585560c9453f4b69907e2da241cc53f107104de2a18136867f02ec059833f06e12f2e1f88a7e8f071e8c3c14bc98d82293243ac875149d245e09f891687f720f41fd45a987e209e443b4407880e16a2504c84d0c0523d642988f4813b125404e41ff83fe2932468c8d1141117561f8832f04f21752498c931149d067641e819c8e5f1d9c3974bc78e9e293a5e2c31b07be09ec1b748099012291a5e1c31b15451bee37d8a4c97831edc3da81e2977f283434f4bbb8ef2261c3ec4bb993d61a725dbca110d39100e201840503c12ed6366869a976716bc3ef4bb1881a09525d7c11103812eb67018308975723fc47c8516975308e43504a7b90da29ea346c68d0d052e9e47c8a54974b145c35a8ba387fa0ffc0f049918ef2264233cc6790f912e062ca8a5296eb2dd45c08a5e80a7014c5254ba180ca01ac0e34b9f8f6e1ed45c74b9d91ce267c4614b9b9bda2e6659c8dff0a452e5e3a08aec972b254c72f4b93913619125c8c07300f2071a037c06f00ea071a568ca4707262b442d14b8f8dae1b540f14b8d8042007c0738a47163629225c5c74f14912e264fa86ac970f293c1178aed85222bb43684b858f5e22225c1c4970a9a294a5c0cd9516ca365a5bfcd81100635fa5bdc5b516f31dcc3894b759b2e36541888b6d8c7e294255bcd95156e365a18ac311062a297a5b2c81f062a29423fbc7f705dd2b2e52786d715952d8e3da86149607068c2c2c7a70b092b2e52786d30e9e292238dca550a2e2aec38d4aab949e1d2c39b86d294fb2924464865491fb1ac447e897494ef232444f889493971e744c7897c938b05ac53b816881bb037452349bd81a207924ddc1c300e2072249eca4d196a196c65f8cd49273183459b89c4922b) (ReplayFast.packedGroup 6 0x19fc272465d9aea36222fac20b0cb903c66cf8cd11b8503be07780f102d10c366ca830d1b2d148e46a8cd08a03136c4ec448d807a14721fdca5104de0bfc17c43bb99a60014126438399560e0a1d6c0ab05a503e60808e9d01f10e1e1428cab19d60e0e65a893d197e32521bfcdd717350b5e675828485a70dc40368b4a854f2f3c5238a4917ca2c6c2a94035806a291c3d28cb081f33954079ce6701d718345734035948e294c0758a4f054e0b4c27087a51a261acc5238035131e25f447d85650bd229345c78ad5149100d627087a51a26292c2658a790d66318468e85310ad6044447e8a4701f20eb41d383b1076a3294663844511fe13e407982d705022fb40f181eb0bd22e8c01a8cbd045e148c52642d785f229dc52442d394a229dc52442a7949e294c52a88f90d162932079c2d706e203cc69340eb94a603ac52a88f9149e1a2c52641f38322011c28e40eb948e294c2708a4f0f4a344c35980eb131e25f42b283870bd2293456a8a4881d713845298a4f0f4a347408885311a261acc47e8d0b149629e426f84cb148e346419883df194a23fc1ff8445198e25f407581af09fe29345038523045a34a469040eb949a04446638531088a32941ff88ff0d661e9453c84df0996291c19883df113e294c27080eb0222331c2988445194a23fc3d2833107be0a6c46587d1091a0eec5248a770e2621ac28e82cf045a347a075c5f5045e08b4690876d07f62fb43b4828101e6297c0758a0705620e6c1d982d3054e1c9447f853114a6287428081f3148e16cc65e838301261f241af8d25149107ce28e886306fe124c1b781f30dee082c34a8a4918021d3c47b865d19f20e0a392c51b105e2922075c3df05f2034c1ef831101d61f7c1b785b3149214743a788630da61b042e445f58d661e9453c8a4707be227c2cf803b02c634843b683fb17da1c9414085f5137607240e181e518da0c341b78d2305f1300e13a82548a471acc3d2859f007634841fd8bed18060a042914d2987f62fb41408a2f01e60be4693c0eb14bd349633481f2854f0a9c04b836e81e7151407983709a47015c50345f5948e1cec2fa4d218d662e3c30a87211491347e1808bfa8e2700f41638d1b05f207ac14087130c29347647389b48a5b1514293851a891f08b4296448d8a8a123c24680f30a2a07941b686c70b91346e298811109822e8c2234d1994a6138463087a51a25182e30582ea9a2f23fc4738d1589823292689c97512f20fd4473898f19493446249849503c9343e2d787da9a1b239c4cf89b49a1729445238a771491342652a8ba317a5341e6e28dd70aa237b2682ca4b09aa29444f988c91491340e46489f28d1b1a5c346428b83c616fc14549f9863216e22ecc5d903c11b1e4f586c693e7226c3d288948ebb27e44f98a60800f001c120875d1a0319c46b54cff8eb61d7267ec76d16c133ee410836499f304e40f34bb594aa27ac5da47098b3a1c2267bca4f0d561b343684cf39492234c30386588ef700142d340ff821203fa3b5c77b0ed5237636c88dc99bf337c6794ced8dae33b267aca4f0d561b42659cae1196533ce659815699db18145fa48118c2a32723b9c773102133a63098ae699cf22c43bc87d8900b124433f8804870b0e240f28de3070a379264ec9870f3a25fa57bc1ad193923566c08a511aea362457b46a391aa1a8a2fec8350bf932ce094812d1965055e546815699cb162c44a4cdf824a04ac65947218bd21c8266ec22f0e82327a66dc12d0256169c32e8ad71519334e6658c63199932ee5e088c5112932ce52988d90e22155c3bf869503cd327608280fe98cb0cc42644ad18d2a155a4cbca55064e265a53bc7af14ed168e56885a30b66058a62fccbb03cd3026003875c8d7f25144a58a6086cb29441b28ad70d7d2ef62df892c946f15443fb48058912139451b45d9866e17623b1ca531c96394440247478ec613922fac5f50e8e32f40b14a13845e1b42144cc650511044e5098c5f177a044a173ca13177a317c1734ad998ca2b6257acc6515e92bee6328a1315f50b6e62f8bbd05b51d76509875c8c132ef462f86088f7b284c3de4535942614d2146cbbd05190ae65098bbd18be302415c4007977a317c0034553977a317c2a945cd977a317c2e646119426317c5de8c090c211cb65de872c8c172ef462f860a96772ef462f8b3a83f72ef40fd456398be158a3c6cc5f0f19002e62f800b193a32ca244cc650911139663284e499a3284c6da4c9b98be326a64ccc5f1931333e5098db69993150c298869a998f088c0c78168998318544bf4cbd916216cc31a45fd8f5e17f2228c1110a62114265dca510efe239456b8364997329243a785a70abb157432c470994a2234c2df86f48e0f1c1c3844cb1913e222a653c10701fd32960888531088d17f644f8b128507292446985fd02ad090662f8a13177a09043ae8c6905052b9e632876515cd328e47f88f9150e294a64fc10b138a02a40e44c978a86023c1a74c9599ae32843a44c93863e303a015c02b05f9324631887d8991f26243558976902b295441f8814991b2324645c7af11191d563aa8284991323e43454c87931e25da640ca5513d22ed263fc1d908e931f608c847498ef041c63ac4c102c531ce4c388ef12ed31c613c836a98db038c05681e491bf1d3c36088de98d702ac053816a9847)))) (q (q (q (ReplayFast.packedGroup 6 0x35665bd8d8c9a23344460c4d578ebe0bba6aac20b13f9354e675816295bf2b7c27748e391c602c40f14d5198c607026a7c1f101ed35364f38cf0996736045288d7517da36246b5867107590ba6682826a85270a4c174443b94a632cc21d4d4b807a1032253c31f094d352652488c5151924f649e82d69537292430388d315360a2a6a3c997158a320a3b9c8f10ee535160fd872a9a8736346a0cda31909320e19384a683eb07d46e1469180860f1c06b46879906399a341c8f30daa1a1c34886828e271b0461345e39c823944734860d09220b6411887130bc6125c7314d3f9ad62fb2581c5e9160533c647484c6999f176c73349ef93de27d42c54c9b9bba37c261fca190d452fb630783ad182218fc6c0875a977b328465a82ea929328644a440eb8e52395424b8e670fea03aa295c3d30a552376009800f187d0d5e1ab8a468e4b1c9452447a18f4204845f6479f8e8223723a6c0fb0e991e4e3cf8bbc85c71e4c171423d847a0b8a3cac7930f29122611e879485b3122416c429389120a4a3decccf0f7932666678dc8990b333c6e3427d84fa326a106c20d19350a3e678828e943b321464c455b8ab6294c50e8a4c8b47168c523407b878601ea2c3c8c50b0d2f565ea8a4e9a3f347c527487b90f6293a247c48f149d33ee67d8a508e4f1c9c527452d8a5a29522a3c54714a92fae2478a4e97af20fc53b4773906e1dca545cbeb149129fe08b8a7e94f7004453d48ed97ae2952252c021003a12923ccc11d02421e62346c3ed028612d454344cb9516293a261c841099508d62b5823487e323b434643c589860f12192c3f1064910962128a5296871e7c5a1415d8daa23b434b815c8b530c742d4425380a6094a128c05304a131b603c8c6c9a7b226c5894d3b8c2a311c4bc4d398d2e2df269bc1af0102070a35fc6bf1cbd2df6526860716f934d6298851684d700d46918a4884ab09ac12a4d339512399a40cc13f10312cee0a0813f03c10bae59d82ea9a63088c4dd4a89951239724a2c9451cbd34be7338e9d01d534b63d789748eab1b04398470399aa1d52304c33d11b21c0c0f342858c120a125b8cb71148d34ae2988d299746145a57cc8c113711c2652887890e112a36524860714a6286c54686590276236457c87110d2a1e042d34d27826a078a692c52f0e352e164608b849a4723144f94a2b8a6228aa668cba319491cd62b1873499771e944628894900b18342f188048eef227c65d44e58c1a1392381c7810eee1c0a2afc55f06112ed65da85ea82cf05a45398166841f083c64c4bf197e23262608cda119a12ed64c386b10d66311c6084a8b8e9e123a4a9ca5504722ed2336c8ff07de2ed20facd7318e9015602a8370832b06544a981f485430a84336467f8f4a23bc4da44e58922178c244867f05b21394118474d823608ca227c44f15161122294c74d0da50f2630a8d1e846b12fc29483c9046a15fa690c3ff1746281c4544d1f8d822f5268cc19100d1287e3588615188e287a689c8db13da079a28aca5506621452688c1f11841176e72e8e5f0a9a125424985da9a1b17840034cfb8efe33ea21dc12f025204b421d40f39caa2bd43fa8e3f1c7616540794d0b80b2035a677c7af0bd51c9e3a787268d871ca472a425780a6095a346c6c30d19320e72a830902012d662a28414839b314c5258c671482073255bccd1156e2d6201ac035149613645288d03149131d66c483ac98cb2e2c143468589c223bc4da879d0d09315e4318934982316d44be4c0191361e944454bc7808631d25d5ca550a9e3192586c21b0d5d240e48284590e4208e2448ccef051d123e360873b0da50f162b583c5091d221e30a887b971e1d3c14346c587de0764228468b8222315a342cc11149501560368055137917e66418c988bd725e458689748bbf0a8444345478a66151a265c5eb0d890ef619b8a7b03c100d6529803514aa23e4527868b14990eb66cf8cd0806b00d46818a4885c317e42ef41cd8e56158a03dc08f0d0900d652984e1006a31843d28d12806b2944527803514a613841d682dd05c201ec1d687b911360ec4445407b8f7214c41de889b11220cc41d982ab00f623fc47c8bab10f6132a03dc3311a3a04442988a4b045625f4600898f1746167c01d8445035e020403d82d303860734526820b14921b043868a1d178e1bfa26fc1ad099706bc0f043bd8f720ac444d888a875b294452780350456294c27083ad0f4a226c08885311496137c53c84cb1a16224468683df0f4a344c52581110d66151455d890303d602d42b283bd12fa263c6634d0d8662240c0d780810a2a070c3638a4c920714c45d18c01180623e443d81e091231e94445450580d601e45b943ad806a293c5288a4b14f2342c1158a5309c21e9444d8d1d11fa344c35981110a6222441d688ff11f215940f5888b0662300c0f081ad120610545268127143a07fc52443ad8d661e944be8c01131e14145d1803b02d20eb40f5828117da1852448c3e7074e2242685c8a90f4a226c4454cf9821605aa675c04500861f621d6c447088a13e41d646c58d8a2b5266dc6d70e4132f63ce8d0c9513344472f41c78db20a1a0e2c1c51512071a64ac563195532264858978980326d44be898f088d23562b187488fa336546cb87cb105a29823e4cc8914a9155e34a894f0aad1c962fd8cda8e27) (ReplayFast.packedGroup 6 0x8ee20d81bd962225da0d5c1ab037a1c3a072c2ad104a08ea039ca4701120f3c07280d480cb01cc032836c80cf01dc033836c989b2f046264dc18f4a2d3c4468a471b7b022412541d783ae0d4a038c07903ae01c26d3c7671496319c6378da6998b32a45268cc514652d3e3d28b4e9b53294446087af0f121bd2038c07900e20d4a490c92103c5364625a811110c6050c0b34d3d896a221269ac98f131a05a265dc59d051532de1ef853784f601b210cc537043132ce169858c95cf18345734c518d961a62548ca4915222a2a614c191007e24d25d9c81d17650bae65b82ea8d7f1afc72e431381020c4a2c4ca47116216225e4c3ed03b228920d8cd6b03612b6e18f883f0a9e147a1e5c3cb15b523863c288e0975f295420e869a8d6b1b0443741a1801a0d0404286b4833731e463d8a4b0342066a5c9c73b0a7e02341178bae96af295436c8b5682c708bc088816297131b643504049926a2d4c0244b6594aa212c2e24b179146212c65d4b0594aa28346144b0386460ddc3144acf87b618a2536c36d07ce1bd251cc22b159d26ae1ed887318a107e63a189e103f10fce52983f30b1914e625f8538913b0c9c60745638f3a263c25a8a5881d739340758a52870722745c44285968a1d9c63785f90e56158c1c18ca1050a32d2418c6db1261209e6238a7f03c50ab638288270475018603082af0f720e4452a83f700c20ab415982af0f720e4452a8b93108612b469a482d83b209c4239481387be013c028824905a51a96087847d08910c4652a89e7062101860308a488b831e6c69e45ad8b0a30ca217c82d106101860308a5516322932189c11106250c46409869a80c3018452383110e8210bc5768a4c885f1aa43528207085d0c461fb8575132901860308a4882970c5c5364061863e2c0c5e48a4d160636a46c883e709aa0fdc4c6889b0a621b6c36c8b0500c21b5436b84150a2e126c41e82070a9615a44918cb30b5a24845c385c104de0c442598dbd162e052c51c8332862335a44d5831706222d9452f8a3903ca12840a54d919136223c6c84da98a621b6c1fb85750a2e1b645264c1b9836111a6ccc67308912c0e5818a4881a3034417e43a18742305a581c9310e9e2932060c2f501820bc2217ca47160610ba3fec2810ffa0bc23aac6191b510cbe3a7875485570cbc1554691948e08ac3484d4d85fe36624d3c83f1a990ede29a87be861f1b6c368422187be0cc41db42178b0a222a03fcccb199a08846698217061e01fa0bec17d15be269a6dfc8351b5536f665985ad060e300a6ccc26f05f532ce5a18d98861b0eb4659830d0402334c3ac4d3589be34d24c8c8b1132136e65268b8f16f936de3a086d09b6b047c1244db38e821cc25dbca550db22eda0cdc19b03c936c602782f4977329543668bb89b5f029c0e04219843207026d6c1e50666013c17e43b792ce0f1c1db4dab918a1a226d4c12702fd086610e821903c9245e0d689169b4f29042fc40a194a6153c0504831906229826d0ca5310061ff42314b9585e20bf43cd881f0fc121a65ca8e5c867b181c19e8781143621a26cfcbc1112936763d78b9c9b37152c52f4d999242014c23f48dd91920f9c26a8a5311ba091a6c8ca4d108220f449181fd00c21c9a6b2c0530ca9350e0d681af0d1d311639c8c450da123765298051009e23242a7827b11ba028414b83370b0d031e05f80c7052d2c1636a8b0500c2313a30dc4b90c35185e3a786168297043c2c980ad089903fe0a581ad023e03fa69cca530a9e2372682ca53023211f42364945928a397266ac04f060a11fa660c3df076d324636687390da1307e3ce8823930e239c66048218e761b423d5cd7f14a21eec3d58d951b2e208c6c68821167209345acccd5051d2b8638a8c1f18c525ee4588c908bbf177c0f0452791fe25d224dc52716b1118e3888ae108c509ae5268a1b1a7100d601a849b106a09aa2f5cb391a8500d63d2849b006a17ac4c784e1149e25f40d488410c2a3592488c9870f3a25f221dca5311ce10ea1fac83d108218541fa47b7948e16bc33186e48bd7292c52682e909361384527883d108218546c884d914a634142f588e70f6e2f044bd8b8f1222305a682c7a51a09364e4dd81e49a0b138452782e9107a126c42086151a0a0fd46524d9189c2293c174883d0936210430a8d0514a2361c3d783f51949362e30a88f30b6a2a6e524874f1535361e41e88411b0b185467745e58bca2932408c6070dfd126e24d88109b0729243a781569023341429883f70222111c52582e9149e135452884cf14a61384473883d10822042472ca510f36293436088e486cb0a0439e844106c9341652a883f1a09066652a86d9141e06626bec01b1af7006400e8a3e9af3368c3de4a8d951a29226bbcbcf148e29245f282a7163635c63ac865b177928de15c8a369a0b34141354d6f94aa0fbc2a784149adb2ef42a9865b0eb1322664489749ad31de43ec4c038ef21f8a0adc63d02b61c02155c2ab180506c65288d7f0c7e33fa0adc15b0361359e61081ef183121865288d810ce231d216cc86106360b62566c22b159906c637b81b1134e079a001c00319a50b661be871e84630b641184d658f4a25e26b1c73b0e612a364698a8c9ac3180432a48e591921d3c46d8a51073e23942de83aa9abf37b41844d5d9a0e0c226adc7370725)) (q (ReplayFast.packedGroup 6 0xc7c52a8a8306420c7401c81e1117e0fe46308ca712e2156c0cb8a5117d22fca532c22b14c931ee3558c61096a2b322e2c6ab1496318425a81670b8a0f6c4b8896312e61acc3588be1157e18a4452826919d62b3263cc5451b352f862a1852f175d17163558a4b003200746c84167821a06340b3404b809607822bfca5508a61712123c57f048d2a665138a4c84fb09f463c820d167a314c54c8c7a849f291c022824e81cb1cec0724b8994aa0dc42ad8b8914992de64788d8a92432d8c5bc46b58e9e1ad22efc5851241088614d8220849309242ef4777906a1dda542c6d917c127c64f88a849977185465d43a181fa0e82581c73b19b90c361868a50925b36dc52748eb9a562952332c665148d1c2607d870891c303ec49641a1835e0682459c8eb11c1058e3a0816283f323ac581417d916607e20bdc17b02f933566a68a509923324452745c1906a170224dc49b14a9185e30b8a489043208452740ff881203fa30dc29d0c35320e66a8a509617320c52a45e39a8e2952253c4a714a913962f184e48e271d3c3894837906e33f2353ca550d4e2c2c34d4aed95d2293a46ec85511b92b7e5268adf0e011ff61f387fc95c32bb452749d18562274238bc71715c130fe3ab8c3e907720ec67647a1822e1e826f2cb911bc702340eb4bbf977e29526f0c01d0032066a5ecc023003e066a54dca9b03c52de635986150d62081c5bc42df84c20ddc5ec42dd94960b7c16e826f10c606126adc8cd133a12ea332c6651ab5355e4c781bc928726644a145a390ea02f21c9c393045e168a681c2071a052cce1058b32983f218c0b34a759aae0a222f6c99f1939162e4cf8c1e8a03113453a8168817b17b4280409994a211042c583aa805302f4014809880630bec01882f08c3b044430e4c8191de320230ec4c10c39377e5c48a54986b278461a4be989be2fa26ecc33305f130e609d81e6805f061c0178c3885f3294417c8a7905f5375652a84df132d166e29f825f0b3533a67318e9b19d1349e1fb89948ec7392c72087631ca239a4674417582ea349a1dcc3c107722fea6e9c265089d189e313865681cb1d0466e80e494eb00ec53a4dd184ce20e21a8c25b06a115fe1578a50886f013c0c14435886e043421a862904062d2a0e3c1c7149d15b62b6857e81070f0c04183509b9b318c08581c093530e7c3ce8d0f13512b4e56987dc925b1ea430a892c8e1329444cf87089b97097c2244d2383ce03dc6874b5f906a348a0bfc8f916bd00be0c3802f02fd372646481fc95d30a445748286952b08ac0888acd152a05820dec1bd12f11d563aa8a95030136f60468d7b86f60d5269ec3e707be1a22622c8ef191d2dbe52786cd16de311260eca5510962edc5878b2097632ec40f04be996ae2932123ca5107be091a5b4ca4d0e0a1b042f24a218d5628825b0c84d17092d7e4cf87af15c92d762a185330d4d2c4652883e7052e29e417c4469983a11a2581c76f16c1237636f8ad491070a043c4836a905b294c41681e48c970e040cd46458d9a2d722ecc09306a113c652283da893f078412f844683bf20fc1328b0280e3023403881c480fb22941ed81d706b202340ef40658f4a1434032857500fa068c523822b14c9092e1bb826f155d01f65248575139a2154429806509e214345278a4b0286092c24f850d09e20194088807c893f291c451888d0222070c25a80930b4618543258286849720bc526407d84562fa2032c4b5149201945288a4f0d9a142c27885751192292c2e184eb0f36291c446824b045e1ce424f8039007e01f41bd8dbc80fb0194528857509d6291c52581430bb2142c278807d03c2020c5fe888503c9127e5278739045e229441f814316be2d4c0c88abe8497293c2ba86d1032f170c099c6b10d661072072c8cb03c90196525806510a62154072406580ca15d434440e5949e29243668a4d0c2a1c9a032c065118a2922032c4d51b92142c27e8575158e01944e48dcb1492374c6e8822f11f2237469c80a10c8a22941f38a5311ba09ec596868f00b6015c01940659b9a3724527850b09e213f452480651ba208bc39c80e509fa142c6e48dd311920f9c0a18dcd09e215a42b78133011228fa032ca4f1ba208bc39c80e5149e1ce411781431af60192099c8a3114a13540a1824b032e0f6c01f804f03da059424f82f481cb050c69e40659ba609a452786cd03ca29343938a4d0e9e1cf446683e70d9a01b4032827b14a6283c5b483db03ae0db41058b110dfe05d437580e5098e220c099841c9ba7033405f8aae826704cc3ef4dd18af629326e6ca4f0d9a15d452388211b96214c42a86149b97228c52786cd104225cc4454dc99b92372c6e488a50a1613c444d808f06a1372e4518a4697df10745f74dc9949237244298a4f0d9a215430a8727149937262ba87a51115371e529818d0322218c1398cb2974b160430a474b949e1ccc3a586d2962329343a786fa8bb3142c27e85751622023c52385d901660d0c5d28a488bb3005c0088015158e17642ba8b11011e291c2758a488bb317645284ba591462abc3d2888c96232c4428584f10aea2b1c12f8351114a371c3cd8ba49b8f005c00880150bb229425d2c88d11922922588c57518292ac611181c88b3704442cd44e59c96390472887631cd21392387c79b1749134e55882f288371de4156c98709a5) (ReplayFast.packedGroup 6 0x319c13e800b041e32bc3c78a4b148e2d140e68cab0932224417187bb0f7a368c6c68b39164e35aa567c31f159d30466e785d68b77153c2dd439986620e6246dca4d0d821d3c46d4ab79482292a430c861156e0eb2459c79b10a622ca290c5330a36019420085208eb70eb46088c690eb537461e98dd09a3738c426f4aa589b209123efca550a6235ba12ec01504b91c860d784df04bb097468d46df949e1aac4c1456d8dbe1c822b3ca1b15490f2e0428566871f0d541a983cb04d21f7a04bc09706d50e2e1c7838b17f514f629e822d078215b271bca4f171e1c9a5cbc2a50aea12c24c1cb97149d13365298403099925fe4cc898312fd19f639b867d17e12d561ed81e516aa0dc23c5c31f0f1538d645a83bf191934066c08a510f2e1eec6808b38838712d408881c301260e4a719c26303c91c2e3d7870a9c630f4c1a84483883a120a122ca5107be0912408ca111021328e0a184b5194538be38f8a528ba723bc2e94e2d90aa2252715c20f0e82293a703ccc51121236646c8a528a37146c56384149313045c07d898892931c1470389489c5300e41a041c991461602052c10b014a07226f1c3db1bc60792713c54313d21c6a4c8c6b3046522f66008841107a22f22c4ca470b621d044c88589188d2fc639b874314c12c360298a8e90ff0b4c239432d865a21fa48bc409122d1ece0c6810b16191e5e3cb87b318d236321c3cbe503f62fc40e6838699b3336465a8cc29a1f22ec5b44bb38456334c01f81b48e572d14395465f8c0e234c32f4af38db61b4a52dc8a30f36289e52d8a2714e30e7c6878a7090cb09ac3a242e9840e0ba20ddcbb3103a16bc57941b599960e040da8864817f02fc0668370837306ec0dc88669c4b31bc2fc4d61949235840f14e2399c222421c3cce1070d2c164748b049c0f1d443824c9794a607941ed827306b2033c2c64c2f92ee06f42054c0794a200840118e069087210c198888a96ab09cc1378c068c6f0084011801d0a5e351a113ca470b4e18da102c3d3192d03a63cd856081b308141ed822701d230ba024c0d916aa0122710ca4f0e9e1b4a69cca5309b234e270fccc319b1255601882d292a325444aa8a609c3b1e9450a4e1b940a28640d24c7594a235fc31f8c7489a3295418f84d086db01ac03c836c9b0700d41784c9793ce325a206c40d0c351dfe3bf8d829c0f0f7c6ec4db380a61ee413d83df09b21fec1784b9f991e2e7c6d94b358e862cd252fcc671496314c70344db89b629844ecc9db13b10f761ee8a5e91b323642314e198f8e1eda70bc99f0f5e25f270ac4c307e22f02709c7a51a391e2e2a7878a9c23156c09381fe9c1f038c6d648ab84ea22aa706c8410e410eae2de83aa9c1701040c88164814b029405481688f631ec452a4e098ede22fa6d8c775117d30e652486070e9e374c46281731871288e526874f0c0e288a643c0ed01a9127647f849d190d2c26528833309b236c45834271866609c417b49898c2a34b245ec6150ea5229e4c78989119519f6597867c86a3023c29983508d5b26143a188a713c21ab2333ca550dc22c1232cca490cce22f432c4a15911a2c2444549c79146271a3a9c7a5130e06f21f8c6b107e11a8e50a8753133a1a8a353c6a714a9381e52082849a5b267c69644558b6211526ecca510536376258ac7af162936ce3558db29c0b04445e3490187b6075a209c8b108251e6648087850f31380e18f8dea9a4b349452a4211931a0842700c41d03452a1e2978398896712cc54347938d661e4a301c8510c05241e483823908a6180a6ffce3b020110de5258191086d18b6133862c8557097c1554959863624ca12cc79b0895095612c82548e2b293438a89588ef71dec0f24dfd8d6231325ddc5ab177509b612c826c9bf726ec2804dc98f5e37226fbcbad173203ae18580ea9beb13844cf847e8af3293c35585789bd714bc55f4d7b811235ea579caf30fb52dbe45087048feb1e9463944e58fea1392491c85310aa293c4918b6e9bd3291c117804301ad37365828a5298bf12e40c6851c94f3319c13e8da7195e12645268cab163207324e3c585111919d61bb8dcd07b519be3378675138d0426084801709be14c44dd49ed9492234c30b43998a9e0e62212c11f084920de47d883684231e946f3418994a2236c4f6821118bd061e525818714f206226f3c6ab03791ed647d87b512f9309652a85711849374e5248607118a1d3c32c4db7949e1aac393446388c6294a353c8ef0d4d00be017811903c9366e464879b1865273e2298102908b0c7c34d431194aa211418846a793d21a9a2ffc5ff139d362e2da8c9c9a9b164469543ab903a0eaa607c39f117d13c62788354977f0cc460743eb94a220741f54b43913635a2583cb0703c92c5647c8975933e25d2578c31b1b792bae08b80fb11f2267c57847b1941a2efc57586a08517293c3d8884b162a228c52386b31492045c07d80fd16860a2c0228563152a292a3d6c6db0d9a29923b9c7ad0ee5351e1f78d2b83ca07646e94cfd824e18f2676cc61126a21cc52549f5916227d44c987430d59337611c8a2098f7241411c85bf11c1269606680e3088912ee4d284ba8e1f23243874ad394aa10042ba8baa91af014c45644bb91ae12ea45fcad30fc1171620e8a5487f30fe436d8a650d8229321fcca4918f6292c2e2831b0646))) (q (q (ReplayFast.packedGroup 6 0x283c11b8e971a2635f41f88deb0eea107445281310559145e2998516972f04d439841759b562df4393884d02e927e630286470dd21bf247ac14d11e919164b286450ac122060a18b968c8b225c440845b0c8910262df8d028543291c021874f0d82257420486b5046e0d8c150425782a21f6412b89f9049d0a86150886c954b2a945284db38f3a36cc5284e7b883a222a6b1c2071d09349e10389f29a1f014c093818498df23343278d0e8eb71d6c6e14c1b98de39ea1c5c7d5071502c647380b10ea52d2e0a28aec816304d405847d38d9a295231ac6c90d62358a2ecc2af0aea349a1c5c7d3077e099c2ec8634859f0efc1c542038a5e130413383bf1d4e080c14d8c1b06662d2c02082ce9d7f038c227457f8d6215fa35dc6bb0fb12dc63ea8b709d7b09a413388be9d770eb464c4eb991463ade3d28e769c330eb429188291c3139263d28e4880ef01dc2514b859a0a20b25b0cb8516c221246c2420384ce14bc1014eb59ab22bfa4f4cd7313d10e2e133852f1d4e080c1c54eb3992a1cd2758cb8d16d938662f08d6c85570ff415546c7907e1b1a5c1c54f07de147a4f4ccad1bfd251672e8e5f128a2e0c4a58e18924727a44918cf096271d145894eaf933e23f23f2c7e50fd62232756ca550a9e100428f4eab949a1d3c5244ea9828a2082753c2670a5e0d62752c5331bc53a8e529854f10da11ca449c8a50786224a750c8a3130e26a2074c8a3083a03a2642c84b162505260f0814914712bfe6a08aff19093a7e6508e809d33099c16740eb9be637b4177830901d5373647f83ed1b9929a60478a689d2f12d40b34da9933e36a274aca5307de163a749c5c314913a461e188a519193a3e358897687471ee41f383a311113a363dc88a50736222a55dce6d19423312058c1e30e8a1e1c05849098456044425a836f828624221b4c36915760dba60bc1e30c2a305a723c90f12261f82317c0930c5e391a3ccc4b502ce37aa1ccc5310966294c0328399125e294c52580650d190ad615a868c896712cc1fb8a5110a61e6425a8ca49627228c5894daf9aea183a47ac1390fb912ce528878511e90a8e15184b2958b12d465244e58e523954272446f94a611ac562846e98770c8461d40ad815a36ba50bc99d142d233e4678a548eab12d401d46fd8dfe1d5437e4d07828612e446549579cba255c72f4b9789722e5a610cdcf1a0d14de2a7853696db30845b64e8b9af231a43de47378286292a294c7370a510e365fd83b9071a0d52744c7bf1ae619e46568ad902022eb46f88ddb1bff35046428c6998d23622559cdff15b10bde17b8ab305e53a1e42e8dba9d0b16143b581e28057011c015492d8dc624b22cbca470786165a3fcc4b502c505663fc87f10fc1034e431815904ca034c2224a1d8db61864143472f8e5e2874633872a87170e2c4314e83949e3a0c526874f14913a0e52786ab149a1b641434e818e6a0b5c5534e7f878620e273eca4917ca2c6c3964e7b948217e2079c72901e539ce45d8897112909d613a82f897970c6c55f464d86822f2a0dbc64d1ac906ce0d981b70fb9151e52a854f0a8d381e4488d009bd3014c53e4de58e5623526d2c2070d25368e3bc889b0fc1363e460884d11112a9e65a88d4889b1134553844898bb293c36c82869697317460d8b4a85532a243e7876104621d1c3068e671caa392c1f782a89a17017c6854ab7956e325266bc78d1c0d32be3a487670f1e39b473944db91d2136a574c28705222ba436d822f1bc9036606c8a46851b07ec1464c859b4a321264ccda519311ef66d287bc96f7368c64c479796f61e5a656cb7b1b1d2ce659c8796968b2ce46c7428f99ae0a3a16bccd705ad09f613e8cac801709f4005420d841a32b23b3c20d195d1d26106800a85b70b6c3a4472f968a1cba1c7cb450ecd075e0eb838e99db1aac6764b07960e2942017c02f149533de5498a51048a047c50344b387da12ca609c4b5182516ee2dd8a52960b2c1452a45578aae294a621c73b1bd12a1e18f8a8693ef23e4263443193ee10c236ecc4314a90c4608e83108bdb239c2f643a18dba0e82640cc8114a928ce5198a54908f33dc527455d8aba292232bc0530c32195a2b6c8470ad9146e28d8a5484bb004412e4e798c021b5c34c4109801e042241bc7a3106d1c2607e870891c3045c470417b82f6293273bc8c50e8a225272dc79b1136369e103856099871d146d541f9909207e2589c79b162529e65a28a4918ce09f46d38cc319c229e473948ab99c2319c13e8a4d196a396c5a2823d1b4e22aa700c7a51c0139d6528829b0489381e3c78e069ce7224411e4e079c0e08f2455c8ab112139c63d2897683f707ec3b34e6d949a32d432d8e1e9987002c657878e946723e45ab48ab995e330c519431d863a22aa735ca4f1ccb1d3c5f54e6184fa32840058cad0f1d396e65a8a4d00161e443c7865b194232b272cc32512cd394e06785009c9f08bc4334d1d845e1b422e6c99f1a390bae2e682ea8cef2fe433b8bf69c93228c50a4cf78e7233da723ca4707ae036a0d0c01303411d565258619024e1d52722c265134a0d4a6b8c08f0a661cfe0d6873e8627311c51042eb9ae20baa00ac015001a137c189449f8a5e059c0a08ba3093d390e05685929c7b0ddc2744b6b8fba1f6c1348b6a9c7314046c6c0cf088d32ae18d82de839b) (ReplayFast.packedGroup 6 0x380a0a6c63f1a81016602c8a49149a2954366874f1902214c42a86150e4504c652a86cd0d4d03b66b58d3f0c1e3262058c1ad0682346a039cc211731017e6dd855118b501660dc80b10bb21e945248a4d00e60ab436d8059143607e40ba40599bf201646b58bd1071e293432d8a4911be01cc1078195070e291c0dc83f1130e236c3d280b1026236ec4f483571ae632b43a48cb50f221d9c66c82e316723a2c63386b518a616545208dcf063e15446ed87c11be22eb4185805f07f217b202fcd811b122f9418c8c1117321ca43e783e504a61fdc3af805f149a1d3c46d87cb06a231bc0a6405f99fe017c5fc8bf70c9203b444688a50f310536452888c82632d0c09885d9189d02c602c83571ad60ab45248a4d11be0e1c6b9838f0cb601cc1078195195a1d2465a87910ece33641718b391d16239c0dc8a570f4a1d3c46d898707e21b6c7378cbd1c2613b44a18d81133a2fbc6c480b111ce1e944a1898709da29343a783f1070631bc69340b19b7627a40588409029a181c2068e76829b291c1e1832717a20e3c526865b041e06541c38dbb13d235cc6c08d89195a1d2465a87910ece33641718b391d16319c6298a411b9e15441a88ddb0f8237c41d68c1117ca0c2402f8250816329343a788db1986373c2a88ddb0f8237c405883ad1b2e20a41008c19029a344c0f884c50ab60a22206c89716d109461858cff04a11026526874f17f219dc3208b6886af228421843519486344218cc523075a017c174cb8d1a210a26105813484a7390472b8e9d09a21d8a128ce9d1b76373c268855114e902c67378a4d00a637e45d6830b0442286c058874504a5088674e8c1117321344144405f8aa633843ac4059949a06e415686db148e292412889d1078e0884206805f00b2310c7104221948e0ab40dc8a4904a2088452688df0db61d3c11b86b50589088652684c30a560882128c2ad149a29245238251149a237c36d874f046e1ad4162c31f07a6010c2608ea71afa26aa128c073148e094417442538c0a222444586fd116e2dba0dcc1b900e629444cf8a471c260fe42f641b994a2293403983f1055a291c1298a510982367402181b884a71024129425180e60ab45238dc91b3a094c2608043037106563b38cd91c45054651185fe80e701cc5264135863e0f6c5b94073855a292436d8727055a2924039815100a604d43588a530d6a294426c88ad0d9e1b6c523874f046e06542688a52832b294c18f854f0f4a144427b841d159235f41284073855a292436d872714a601cc267868509a2294a039c07314a61004524854f063e065402982ad1492054435a8a53115a2b4c18f8a530a9e10045238e910db61d3c11b86b50d9e13dc6bd8c29192d09466bd8c96832b065c2644073855a1b6c5248e210d6a014c3588ad70b7e1d3c03987a5130e05441628e770e8a374c1288783128e266c40d861511fe28244fc86e90ab62b7c0938d0f032a11c2162c2ad0db6388439e88750b7e36ec1c787490d9e314c39787670f1e35ac32d8cd90f2a388c59c8535070e27a46b98a531b9e15446ed87c1049e201c33f84d0849f15446f88e6f0d6218fc5298d7f1b120eb4608824f09a2095e3d288ef083a1912127cdf9032e3a746fb4073949a0ab452486db0e4e054412782ad00a6291c5288a490d9e010c1e986db0e9e08dc68586b514a6136409a86b1115a01cc73a8cc280e7294c52884d9148e0f4c2a7831f1a7209ec1f4847f05fe0ccc03982c506ad093e1568a4904ae05445298351049d095e36d8727149909460e886070e9e1b6c710873d1292386c37f424f9492294c0cb84d082a30ab40a88a4d149216d4029852514a505464c3889b0f4a1de45a187e102a204c412986cf049e16e418c82511a0623cc68187ef0d623272129c7a5130e2d0c098889b02a2095c12985cb0b6e093c39c86ab061d095e3d28987168604c43bc889b0fc21fbc3f5825711e6349a12bc7a5130e2d0c09887791136230c12b45b58d2229242df84c30b691a46529877502ca1a423bacdc914910e0e39e898507051a464c387af122213b474788011a4d0ba647380530d82130c3a786b511be0fc470a8237044207f4393813512420a042698bc708860ba2110c6c10e9e08dc46f86b50986294402187270c2a000463b82208a571ebc40387ff1b0a361c53f452594a2136473a827b09a607f42618b630d821c9a269ca5107ce134c56e451795f229421f2c6cd07e22fbc09a872686a30c9c52383d3122e023c1a88a4712ce1a420b2c4cf08022202039c31f148e1b043a786b5046e2d4c705816507b607941b8852b00e60f9429244ed826a2cda183c7fb100e25f2156c7750ef22a1c52982ad197a2944473898700a6226c10887a51c261d4c7478135040e13b412885cb0b6e093c6b48517060e37d414d8c008eeb2a1c52982ad11ce261c52382110f4a1d4c7478135028a292452686c117de1d3c2978d25046e108c21588851afa2b3a276c77911361dd2156ca87055a293452989a7063e13b23bac14d0272261c28bc7a50fc50ab61fb82ad149a2a1c5298e270a2e22cc67888550b15145e299871a855b0fdc1568139029a0c7c5288a470c36261c3d288f50fb609a44528a68855b2a1c15683f7063e293452989230a2d0ab61fb8a491c4e050c528861b063e29343608a8714a6291c3a78d2519e2)) (q (ReplayFast.packedGroup 6 0x1c9c524409998a62cf452686c1041e1d9c7368e23070e22ac3cb81cd1afe012452a83871ab215440a286b30d6237e45288e9d1cde373c117873b148e02641038c00813336ec162814d0a6a35ac6ed87bf0c7e02620e6ce21149103be1378c06817b29444418a6c813337c46b98df71b120eb42eb4049908e293402484cb1491012e503804a8093293402488f90d9a1e944a18a491ab61c9c2bd874b0d621acc39e841d017a225c45d889480932934524874f01de291c0e683c3063601244e88a5309b21b341928a4301321b340248a49149a291c077831b01b20f7c529827b0e4e15ec35886b3028a08bc20e8d7d12b62e241ed811917e507360778a4d037229220b3ca5307de18ea077c0ef1b02314c59e872f0ece39b45238a41149a1b346708caf1122340452487270af6319c117872b192a24f46ac86b10d6610740a28df90092294c26c8e6f1b9e125c6be8c151b76154429a8aff0f7e1e946ed8b771be205d45d68e9b19020c2c559410786462112077c04914a613645238a4d0d9a041c18d89d107860c94524874f02ce290c04c8a4d0092294c13d810706360f7c07786cd0399026647f809914ba1ad411b81eb147e078423d8424839b29243a787270d621acc53e841d0416256c1b340d994a60c9452389d107be09ec26c8d3907de08d42a780a10c7639640f08bc313fa11dc02e80d90ae22a1a0b3ca49020e06e45264107949a1b3419a8a48813324141e4404994a2012447c899f01321ebc5724099949a01240b38a5117d61b3447c8751155603bc3d78107098e27944ef89430131059e52680490d8e073418f8a4714a21b342b18a490e9e1ad419a823702ce0f0c6be8dea839b29340248a511466041e47c8b1513121ac420e4049949a012452880ef0d9a2384524874f184e1ac40744049949a292446f838f18a61cbc3b38e6d14820ab42a88dbb149a29243a78d7f14a21b346e78ce1195e224402489051a3e18547108c670c021cac64a893d0f2e35640a685351bb61efc6f881f91ad618fc6b98d89075a175c0838e9b139226fc34c86e90dfd01265248a4d009208bc2bd4049855a29345288a49009215446e78ce11afe18fc0e687bf1b760e3c629872f0ece39b44488d6b189635046ed8df11482319c3958c95127a35cc6c483ad0bae041c74d86cd066a291c35a8d7d04a5041e184830b14a6125c3668e6f15b2040439381071c75094e1e1831b14a637ac1f7816704a62972083c6b30d621b3419a835710ea095a024c2ad0d9a29345288a49066a0124117857a8093291c0218a530baa130418d8867020e259c1b18048866b065c39342ad9492293446f82ac86330cc419a869e855b29245288dc9149a06e636681b90e4d06ae6ba8d8910c104de31f8c0881df1b340778eab0e761b4a077c0ef0d563242077ca4901de1ad452640ef80a60e0c09b81ab06a2292407786cd149a0d2447c8a0f14a2291c1e1831b1486303471e8319051228fc0b38c13131e011446d88f9149a283c3668c0d0e9e29bc35886b3078e0c6c1e18e3d1172274447c82ab0f4a25f42708df5030a03dc08a82ad0fb90f1e20e8a32855b0784134808283570d441a480ef11f229345078a490e9e0e0c5288a47026e1b3418c831b0786303471e88b914861ee40298a3f055a0a240b38045131e25f427081851a1e0454503808304d223d43ee81ab1a250e0e07788f9149216fc4cf879d11fa29644a1898b0f3a12ec47c86cd083a158444b85a286a303bc3638a4c869304dc0778a49149a0d24117857a869329343668727149a1b1c47c86cd141e2efc5238043078e014c0a28349028a29343a785bd1a260014144434994a20f7c14d83fb051322e449a40ef81de1aac648425b948e0f1c12d83488473138448840ef94921b34526872714922934523813705120f0c18d8a5300a61b3435881450d6636cc18c8351047203bc04988dc86c7291c2ea804306c62cea077cd7d07860c6c59284a3031a04340b388ad027a156407784bf09ae2d9a1a8ca5317c20ab218cc22f0af50ab66be8a431c7a2afc431810d115a34d45564289949a1b3452481370e4e29340dcc6b3028a294c36689eb107e28d43368a470e9e130c11b89531afa0cc43878a51196e13640ec863a826f04dc3558c90826f292414481b9026e291c47c87a51ce2250c4c58a4d11f2304c19186cd1a3a1d3c50786b5181a35f40b381df07b607946e08c6e837304dc1448a4911f2356c36681b885131ac4359841d026e23e43668a491ab61e94344888b128622ec4508875017904de52686cd14920a2442988550c2a1c9a024ca471afa059c1ed8a5300860f4c5e3813700922afc21a8c2d04e6109c2c64289949229343a78aed00a6292460a85511b762f441c78c530e5e1d9c5208c670e56325424c814514a62f942e18a5104f613643a4878f1bf2291c3668e6f1b9e196c3a78237051225b44778ac9111238ec65a84d30c92125c6be8cbf1ad62fe40ba8b590f2a154c74d8d010e0614d4744428994a61b344ad8a4714921d3c11b8c15028a170c52884d90d661ac45f98d7d0f4a1a240938ac90c9e13bc0ba86ef175d094e27089ca84a305141434125804600845b641238246049460c412d825a04bc60c42018032006c5b641f9964e291a0dcc7a50d1239c44a188bb0ca6262c05e87330e6105d652983ef0142) (ReplayFast.packedGroup 6 0x231452984d907ca0f0c45686171ba601641d883a7076a03041844131949a04ec47f8a4914a6024426c83e50786012409882370d6a27b402c83b5018904ee0488a4d06e601244f68987060d02465268a491cca292452686b5046e0124303874f0d8229443d788c107ca0f0c52981311c421c9c124874b0e7a1ac473b86171ba6014c02c81d107620ed454f813b07ca0f0c0248a4d14a629241b982370d6a2944460861700b20ed409880530d821ebc02182a1012203145048b79047104ee4c3838303d6191c43685e70dd218bc06280450dfe2b7c270866f143228140bb817b088228a2062ca4d0c0e1d3c3608a5311a627b4679813b11ae250440581e5000a1c1c062440d89823a62156cd6b055910266d48a5086e70f9402484090aea04c2062cadf06e6049c062417b949a05ec3a88950881329340248a490e9e231430b8beb00b10fee029861687cb012452686c114920f1e6d5884d078e36aa1e4c74f12610d8e1b18726878f212430a872687071d143c181e2830706140c181270c321bea1b1c8c50d6225cc359874511110d5e7328a4c86a31d4446843498b7a198c32f43358e7623847558b968523012475c873b0d663aac14843099282202c0f241898e9e0622174c26908910aa635986b1175d073645283c304b101260e68847009106e66b58a511afe18fc2f54049949a01240e682a90372292460a82e88373012415481cd037229241748a4c858b0794139887e837329340e68a4909960b140dc42e98d9a1d3c1fc8722858b07343668a4d14921d3c02482a9058a0fe439142c5839a1b1c52642ad9ae631d20e6ca49009207341548a4d0d820fe439342378d821d3c11b41cd949a29240e6889b09861b0439382491bf90736524804914aa176452886c103990aa65248a4709962932024ca4d00921b0439c8cf484b722ec44b888c82cf373c12d40d9887a108c28c40cb87ce0f7c0fe409994a60464635846e80932934524874f0d8221bc04c804914aa032c529854f07de341474a84d902ce09ec18f852f1cca388452380d9045e35f451f82d307b60f9c6e042898852108460f425b901a094c6ed42579b9e15443df425396f631a464c42498d66347a079c54f07de095c69540cb99c2314c59e8a49149a39945e8872f0ece39b44488caf14821b04633872b192a24f43cb874f1696291c11b8d7d0e4e1acc710873d10ea2f9446d8cb50132012474e8a551cde373c3d282531b760b142a8831f0a5e14d46b587bf1ae627a46568ddb1be203cc18f852f1c7a0b143d28d7d1482314c6e789d107860aac5e58a4311720a240f8810d110a344469a80cb075a175c184830b049238ec21f8e7e849339bc124825b1cde046408a8e4b03c209240f58d890aca1c2c6c0425b9c96136413d854f07de31fa079cdf9175a0c2c079801f171a290c5678d6d114a3a441348afb130e10fc2218d5281e70c7c2978e3d058a1e946be8a4118a6373c6888863147e24d40f8810d1a6a032c1d685d7173203cc72584d904f6153c1f7825783b231f2065c0451ad632d45268d890c1e36046b6839f17ee032c5b542538f4a1acc3588a4d0e9e1b0426182071a4e15947398a1f1a7a23344a1875d14c21c141408b691406082c3808369123621f2095ccb5149a148c1d68e191ada04ac17442499b9e02746888248849f21a44ab8a6084931f341d68ae70bae1a1a0e6c1cd0d621c9a075c6c90d62208204cca4d01321ce43608cf48133293404c8e65149102660248a5514a202642978a4d01d60cc44cf86c1148e0f0c1278a510132293436082491491093e4998d7b045629243a788e510de07c451f42498f3a3abc0e6ce5b0d661c9a075ca4d0d8203ac39c8cf481d7314c59e8a4114a202646fc8d7f00923a747378dcf19c2319c10788ab0aa21d9c7368891049233846298b3d14a2293404c820f0ece39b444885511156319c52087af1d5e37e43608cb51afe012474e8a551cde373c26080eb14a232f404c40eb9c7614bc133824f1cca3aa40758be71b76351464a893d0f2e053429a8ddb0f7e37c433c8bad02022bd471f8b990bae06ac4658b2705522f3c0e6424f964e291a124cd6b197a18fc59c8c4b1c7635e43df8679167a1d9c73688911afe35ac6258a510c7e37e46e7872b192a24f46b98d89075a2dec6ed8df1175a040457a8e3f1732175c6e48a48839b2e346b640eb904232c435982068133293404c86c10e7233d204cca4d013239945244099949a1b0404c8727149102666298b3d0e5e1d9c7368049196a293432d87490f2229047268a531afe294474e8e6f1b9e1ac43598c670e56325465f8b5905c615440e68d6b0c7e1eac6258d790f7e094c7378049149a32d432d8c5301320734528879d0aa2373c59e8bd10e5e1d9c7368a4118ce1cac64a8cbf16b235fc6b58c4b0e921e4417187ab0c7e35e43df82491b7635046ed8be51492261c52383c30d66295419886c11d3a338461e8d731b120d5c71083ad045e1ccc6e18dd701d61d7c0d88d6d17f22fdc1278533011e0ed427880d703e2011433742539c76125c1c38d731b120eb464c8ddb1be20aec3e68ae71cce395408083090bae340c524424994a21acc3588d03149107e64ea84de839b012452a8a530132291c02183c3160208ac48b80b710f2257412d8248829b35fc5288d590299026652686c10132))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295429885a3084e07bc11885b509e116de52388b10be219841c945b5813a15344dd822f0f6d159e117874102d11036182840c84832fb41d682410ace2ef22d1ce3b029a35cc4e98d89175a020c4938e3f0fae2e6c2138dd70462370c21083ad0c1a080469942419ad635cc6c482408007359c0018cfe896f0efc19440038eb2000c25b4599822237ea120cd3f075a3ac4175412d99422f3c5238cff048204b40f88bdb1a19159e0f8812d0bc109066508cff024a08045b68cd30481154e6a08aff024a08046698c3c881b01042064241971a0902294cbcf1cfa291a272c2e709c9145e29f88ae89ef23347398bf0896f32842ed854d1bc212da277cd791d1619c457e44ed8aea3692147caa7051d12ee71d84ba8227044c71f44c39cce130a274c8e916ad12de46a8a990eb1124625b8490826f35fc09b8a5089bb10043c544d7892e2e02194c329079512ee3e082bb1abe12ea269c8f9083a1a82268c1e1187631c20e8c1d114a5130e0808ce880b3016452744bb9c9a294c71d84970985123e1328b4088ef295442588f90f610f1e214823086cb2a245b687cd075a109c0b384d686c718646b2435f823211f423a41579192055a1adce3b1b86375c6af8089124e0bbc3eb875f084e33fc1498759084223543068de1199d0d5e1af835a867b231441a833c866b1d5c4668a16865f19242ef40779c761f046af82bb00ed090e12181e6851b013c0f682f2847339bc30642378f5e25d20e7ce670c2506ce2978d288313184c2128528830735646b982571b1219e41d687cd02ce13a20bdc63f16f504f631f8d78818b109c5cd80c4821b09a453440dd975a1b0c18587d71a5d031636184ec811338ec2694059809201645af8a48810738ec23b40779c76294c726849709dd0166024805900ee0eac1fb87d280ef022402480c50a5e29244628083063e037452480490112031418f808300b20ffc1fe83c312ce01dc4518a4d0e9e1b040248635066a3ada06ec37b1b81020e52480490112031427b805901ba1e9418f88ff12861a8c526874f0c0e1ad40db8239021a14bc0418d20821b096c50a88a116d1037647f8a510e121e6c7578e171cee1f1428b40c594aa1b345b24059818a293452480590d8202240248b650bb20d8a02cca4d14921d3c0248607036e022450d86c10dfe288c13588c500b21e9429f8b65063e037461c810d0aa621344248615050d043604480490f0213dc11b86b5027a1e9430388c51436218c0f28183126a04342708043008a34d43da81b31a7621342b341758c32061a0a8c4d91159037613281ce818b2924044804914a21ebc4cf8188811301245298a4901120fbc52a884b02a1022652484f7018a1e94024808910962b2452984d9149a054409e8174811329340248a490c0e0314462874f1aca1ad427b82370d8201645298a550c6e136424783c7115a0f0c1938a3f011201da062c0491492031442580dd02a31b345268a110e9e181c5908bb70dfe1bb4375832f0d66241a06eca4909ee037409e8a4c81bb29240628049109629442e180dc827b08dc35a8d7c81bb0c9c02c852f018a1b340248a4914a62934508874f0c0e1bfc0bd870d027a34aa062ca4906ae294c528804914921ebc06280891362363c424861515da1d3c52640c594a2292474880c5009229346e982371281031602c8a550a5e29440248a4914a63a443d780c5011226c46c7831f1092185452184bb09ba3532062ca51018a138452887af14923a4402488c514a62934360874f0c0e08dc61f8151051a156c50281d90b1a1d2c1b28e2081130ed42684077811201dc06e40c594923a4452a80490b32293411b80c48b331ad4526456391fe0fbc59045539126290a25dca5d157d124621884ba88ef11dc533860d08421244118453d94823892295c421046114a621082928a4b191c5e044dd931e137227bc739149a1b0467a413b948204ea07cc7bf1a8219e44e987cd175a03e2269ce3f09a513b673384ed052513a62138bad09d20a4a278c915084113be08080f889db183421044d789ae08c2274c9390841135e624842089a738ec23b8a670c1a108414984918922132e3eb8101092e392a263ce3f08ed13166bf8a510c7e1eea25dc2311cce12ea261c7cd124e10c473382930977183421441138c2237bc08942ef9bda0bba25bc7290f9d128e3948e56820304043e744778202395a224cddd1be5110e6ed87c288831d243c8443d8f1a1e4221ac7490f1d002e005878e88633a6c3b044299d361d1a213ce9d0ec1109674e876488433a743a343f181261a621f5c945148d0b16473867c82bf0b1452940d382be034a1f2cae9149d02f65b980bc87570fdc6e643a1970629521b9c92d149d03be0778a5081d703ac527434990822fd218ec529149d0c4625b853c86130a6418e42a1822e0c42148c11b0741053675a814c851b202c2ae42898e9e0d22124ca5309b22e1211cc265051107462cc813c839f3afc274418994a2234c1d58a4d0d82286c0c4417b8786290a0bbc25f167505461f5815082770a342fc40598f4a29340248a4900b20dcc1f888e70262293412486c10c0e1d3c2f286a3118a388473b88650e7a1ba43738c510e0a305c0e787870acd04c64738981133225f2048c5350f81016602c8a4901d60a4202cca4d14921d3c04880490c0e06dc35a82370262) (ReplayFast.packedGroup 6 0x1acc35884d30a1a1a2c51580930725022604480251d0612842548a4b095e15cc1888a471492293c18d8a4d022214fc2238265105e15ec0b48501011a0e3410e8b9281830c6c29f8dbd12b20792044ca471492293c45185830f4a072430a85ff1499000e72e8e5f092612544a7800280ff291c2d888a30b0614fc61181c30126237422b86b70d7a0a4419789c6804b29245288a4b004a1b6c03f8a55149e29343a785e1050e051408880890182056a044cd6b004a01fc6708cb51942291c5248a4b14a2293c2f08e2b195232fc526874f1062290462986db050e0514633872b11aa0c346dd8dc3070e0e3c1068cc5112235cc65682530b86122468084ef0d621acc71d85510f82326c15d80c11cde3ae46e78dd71abe0224177812d0ebd056e5288a47149e1b6c526874f050e1ac452986b31162060c1ef81af035a281c0a2822f1c1a1e9419a8d270c2a159445d80010eda1e844a184df13e20a045f8805105f20bc4501883309c225f40ad898f0d2a16dc07b41839c1a3132089c08d06f6075a060c4d5096a12c203fca4b14a6009403f8a4714921b6c2bc8c15063629441ef88f9149e29343a787c90ada071c0d681af0a060aac41f8a1f0c2a281c26f8281145e01441a28d8280ff36ec1c78ca10b8635ac6708489041a291c5248a4f1496294401286db00fe15e4629872f198a224468085351b02312c654831d0aa229047258a531c76293465a874f1c42071c65f8c670d661ac42a9872b0f8223541868dc319360aec5238743149a283c3a78cb514a223e45208b1b1b022f3c58b87a51ab610746e789f716ae39cc6198dd70bb21afc6af8e6f12861f3449384f70bee399c0ea88050bca1c0473185fb0d2a39445f28c19022501fe5238a49149e228c2c187a5039218542ff8a4c806f32841d6852304020eec3054025948e00dc4588d6b071e32842e1820d1496293c52985e70c1e1b745e988ff18ce14f46628795195229541ff83fd0a6229040888a491c9636045288e3b063e129c2968a4d196a152c65f80251942292c1c78a4f14a6179c30786dd17a623fc633853d195229542988cb5197e2924526874f094e152c18f852d0aa2291c01b88b11ad6170c1068cc50f2a39bc52081111b9e392c6c08a511c7608bc1168223170e24ac47b87b719c2172c5ba86b30d621b5c2da889118a61eec6268c4b0e5601fc46a8e810f7e0c346b9816705760ca2012cc231376024c1a5834d010a115429c80351a122cec62984170baa07a4028872b0f760b1c46a8c4b1af2060c1ef8a07198203040128c56830739bc6fc8b4f18021e9419a81831176081c4a187030bee262c74743299ac61f3412684270eb208c467f84211aba24e201bcd6b071e32842e1820d1496293c52985e70c1e1b745e98c670a7a33143ca8ca914aa0ff47378531148204445238a491b9e392c6c08e3b1b76154418f84a70a5a293465a854b197e00dc6508a4b071e293c52985e70c1e1b74633853d1952295465a8cbf094e152c526831f0a5a15446dd8d6b0b86083466287951cde29045238a491b9e392c6c08a511c7608bc116822319c2172c5ba889118a61eec625872b0a6a154c46a87bf13a60c3415d8dc31bae357c4518335124e1edc3eb835b084e194454c823107d613c201bcc231376024c0428d09065212fc2ea88a30f7611544d0853518a61efc39582c711aa312c6a089d305763384186835b0776064401b8b3b02d50ca6650838f18ce14f46548cbf0aa236ec2e1820d198a1e547378a411b0238ec6fc821118a61cac16388d51a0214d43df86790652338416b460f949a293c307811114921d3c4178c230396024c2bd81c707271ac43598a53141e29243a786d911f2291c38a88a30f4a356c46e841d1342250c30a8e7317e21da438c81e70bf61792052c9bb148e029401d877b0725183e5248a4f1496294430783df055e1844523879f14991846069882f1499183e52388a30b061e940e486150bfe29320f9ca51009e07cc27340d38a7e050c25a811114a226ec2d0875510ce05a40f280d304de0be22ffc6d90e4d17e60498a2a88ab115452345e7948e29242f38121022e3ae22f3ca490bce291c5278a4d0f4a17c452a8327118a30cc42686151c6e2e1c0f48a2b010a06ca2f8c8c5169d17ae41b856d0db21d3c30a82868aff1acc2bf45e7948e2c5c524412d97ca36045288d77025901fe6bc84ef1b2a049461e84bf00fd105e52388b1149639742da8417150223dc2d98e4e897f08b425f83c11861178636d8e211499104e3d18412861b360416b871d0619177e45888b515e10d4e18f808d06f60d4a2edc2b90aa20bba1b2c7a5034639bc6258df91b9e392c5298e3b1ae6095c6c4867906ca0ca469a874d107a185411d45d79146295410885b10e820fdc5628ae10f4a09a435d45d596da2dd41098ab08b971d043558ae08b4713040888041105621ac0a28b86896329541fb86dd1a8612c21b2c191031a0d9207ccdbb0aa203e2194cdbb0aa2168a101c20304ce0efc1948ba2858f328416341a194aa0d040d088ea85eb0c7c6f142c78e6a0a3a161c68109c20b1c16182f486b326941328358821f38cc08786730899170e10684348b7b27744f18a608b730c7c62a8ac5019e12d408885310db613ec5798737125614042828b9283df392c71d814d13a62eb449387d714a6)) (q (ReplayFast.packedGroup 6 0x29320f7c1ef18c2292410e8a4c83df006400e8863022229240f78d35105e29320f7ca5109b2013c00c801d10c6080c5248111149a20bc0b585b303dd08763a781c68407047c0c241ef94a20c9402784d904f60c6c0ad8aa505ee07843dc83170fb63af445a83ca83af291c4518a4f0b061e940e48615149217fc526417782ee2b02079c0030a2e03ca0eaca5104e20792079ca49000629445258a4701e629541f781d503ae0c940e141d794aa3924240831f0a6d07565258a51000603cc52a83ef0a7e13640ec8d470232069a0e1ca550a8e056c26f41a784f6153c23a40f3948e2924527800314a2069c0798a4d0db21d3c2bd8b93043e01ac03c8811178903ce29f8003179239bc5258a51149e29046dd838f1942170c6b58ce1091208345248025198a224468085351b02312c6548a4d196a2c643a78cbf18a6319c0e38553054e04b435986b1061a370c3b8844901e629343a786d903b214fc3038a1108a633f437f85630f6634aa079cdcf0ebe136424b8e3b04f615446af87c106160bbc71f84a301e612420d3ca49149e291c45185830f4a072430a85ff1499056e52884d900a20ac4122413385820cb2072ca4f163220bc36c874f018f21bc4e24025871e319c29e4003800600945248a530c3a23fc5268083949e29545078ddf026617fa012ca4d14a6292c5238a490006020c2d18025116229440ad80d30776031c2ec84c1022214c41ef80ef01ca319c0d38cb514a2000c3388d81071e3284106808318a61cbc6708cc5112232a45258a410e563a046ac8dcf018e17647378a49004a392c52988d50eb2148c6ba81671c762f3c1c78ca1041a314c3978cd70f7633144488ca9149629043958e811ab235e45bd8443057604442988a471636187420b87cd084e08c4210860d1cce249c6ae8be51811069e5278111107620dc30a887b170e1ea4470886b037a014c165890b05850396527874f0af61b644178251137603920adca4f0e9e130436d87211c4221bc01e816281a71edc4d0822f0bf1031e0128a471492227c5278c01169e20f44208615149a02265238a4f10f61c9c5c385ab01a5020e00181110a62294c2d28211149d00960128a4b1492000c6708a4f14a219c47258a531b020c7c04180891b760e3c650820d18a61cbc66b87bb0a6a33144488ca91bf2099c2988353148e04442d28e6f0982111468b8a4b148238ec3d288a30be22d3c4a1825b18ce373c466872b1d02356407c8e5f013a2a244a5866110562fc437281450faa08ea041ca4f0a6204442d28210804b000c30e85110a1e29245258531022216942608267088a294c0128531149a20bc2d1886b0ce6020a044c4c10a620a6c1df82030c5a10340a0803d1355020e1ed82cc804b084452740038006022452a80251492292c52680c70aea293c3a781110106056c5794083811229540638a4d149e0444528808307be000c2988a53034e0dec2e481c31375069e0448a55004a031c2ba87a50762020c52882ab148e29345278a490b9604441ef8abd000614c45298a4b034e28ac049834d068e021401a8b3b03aa1e94458853114a21acc3588d27040e39e430a85650eda1e844f88a2f04fe13e46cc814a83ab08ec644898f110a00ec65284f916a9070e1b4822f170e2b2c14086b30c2a15943d041a79c76020c0448a55004a031c670838f194208345238a4d0aea293c52485cb18a61cbc662889114a2170c6b584891a0236046258a4b148232a40018c670e563a0427782571ae632d465f88d5061a059c15d81110e9e39bc6e788b10a62392c529822f170e24ac47b87b70d661ac436b85b51a22159419440c7949a291c00188b1011229540128a4914a6292c5278b4f0f4a30043a6883d0222175c30a8b87034e14c452884d5158e128425684af158a1c9c06386db0b31069e11d898f10ce16cc3938e3701a71b6c4708a2b0c922f7a041c00316be2922001cdbb011229540128d6b1c96294c6c08a51149638ec1c78ca10b8608345238a4d196a034c2ba8a4f19c239bc24485cb18a629043978ca9198a32fc4488d01189614d42a98003148e022452a802501a629345248a4b034e294a001cdcf0aa2110c4e982bb18ce1cac46a830d1b86375c6af892701061f5c71f842705de08c43af84210c1a000c73341a7949e04443a783270aea14c4451839d0f4a231444a8849109a18541438e3704762e1c36d81e9131e28ac4dd8359010a218c66881771a69034e526808914aa00946b58a4914a636045288a4b071e32842e1820d148e17c424088a30f4a0c7c4458111149e1d3c2eb8c530e5e33143ca80d3034e1b6c27d8e23070e2bcc437892b1a02312c277836506da2e4a0d3ca47149629240128089149a17c424087a514aa0c7c451888b1bf2373c5278a530bae034c7378d6b071e32842e1820d18a61cbc66287951952290408885511b76360471d8ce11122340429a87bf0cf207bc7408c670e55034e3a7811114aa14c45298a51158e12842568569095e15bc62a8ac50b72331c28d80d30936156c5c3892b12d6258c3598971171e3af40d3880f062a1c44273894d00a61bc20c1c5b3082502265298025148e29240448c1511f22944526856d149e1f243a7882f0a1a13f4285883f18ba28ac2f58a1f05020f7c1a383708113294c0128a4f0112292452686d90e9e20bc507857b050e) (ReplayFast.packedGroup 6 0x29246468d81008e00ec5278a531492011c36e403b9cde084445e8c531b761cac2a882c70e6a32d459c8c4b11aa14d46708d8114a2373c16b830d0aa635cc0b3803a808f000c52588e7130e291c45185830f4a072430a8e71028625fc0d189cd1426270c0be8b4f119a22ec526874f008e1a542be8700806f0eb4091803680ff22c447888f303c6311c5dd40778322013c0c2404b948e292458d8be5179e32a409d8a4a808f29342998a471146044451584b500fe024c052403b9b86375c5d687c106161f34062402594a6392c2ca8a628007291c525803b00962954260825d1492293c00186db035e1c845268b3b007a058c7104003949a01dc5238a4b000600ec0258a551492043c07c8a4f004a0c7c2b885a30182294c4cf85750112011a060ca53133e1d3c52a81110a62146422680c10ab62e1c49586b3171e23ec3c285d10aae1be42d386f30ab903e65238a4b000600ec025807714922954527802514a6267c18f810f0a621b7438d85150a96011c044c7af07ea29da023c3c504ba13040238089059e03e2087c25d098204442988dc9191a22d418f82670b8e0cb41ac886319a203e659d848c8183044429889bb021e3452044c4c1008e099c6684077949a291c2e58a4e80ab2d146ff404b948e292c001803b14922f5c27581110a7e18b443980e51499011e13384b68077000c52380471492030452a8531149e29343a7879300760c7c6b786db050e1ac4681403b948e29240018a4b008e03045278a4d01f21e4c3ce8a55122e04443a783ef1ad60e3c65085c3041a36ec67084890b96314c3978cc511222ce429a80891cde06046e78bab0a8e15c436d8387125621bc6b989e90096070c4c78d350b22089401d8054809715444e98a5507de151c0d7854f175636ec29880771bae370c1da839d076231d457885a9009609220e1c99f12fa247448f81ff0ac906060608a55148e000c0238a49149e29343c9874f07de151c36d82870d622c4a044c08914a903e645188c91915030652480030e1e35ac1c78ca10b8608345238a4b0006011c5248a4f0302075c629872f198a1e5465484eb0f3a2904088853f1b76125c5268cb50e9e1b644178cbf04a207bc6e7855101820fbc633872b058e235459c85350406263c69a8ac1110a00ec439826519a60794381808d1ae603e40e08c7500d62f12060ca4b0006292452384eb008e293c52686d90e9e0944417818103ae044429f823b131e28ec442803b08f603041e081c28477000c5248a47149e0604101c7930f3a03b40748c7b1d1d07be0018c85148d075e3c9879d0d560dcc66e4181949e292c0018a49148e13ac02383ed028612d418884a50302070e08882250a7e29343a786d9105e14040b4808d038201ac10f807903060c6c1c683e10e3d060e4088a4c83031e7c5264113906e18540de40f99c761efc4f489d305761b647378dc31bae357c0808431046210a43068e67124e39345078aeb1d5e134a044cc410aea24bc34640478006291c5298a490112011c5278793013b1e747578d02808f291c5248003149e011c0a08a4c808f36ec6508a4b179e291c5248b1b17ca04ec654838f041a33140018a53008e022407c8a4f0302314c14a8a41058e35ac52a8ce11d0227a46b9879d1d5e170c3ca8b390a6a1e4c19385311cde392c71d8551013a1f046338bbd17da370c64d82bb0f9a109c11884210c1a399c4938d5f1bae2c4c6e7409d8a9a027440e85af022506064cf848681f3000c5238a4901121e745298a4f0f263abc0744089808e03e452a8a4d1492293c0018089149505063a7872481f329345258a471492294c0018a4f008e03e447c808281f31e4c3ce83f7158a17641cc8a4d04d2116443d874f0e4a29ac4b18c0e81db21546cd40898e9e291c2ba83f7158638841178741028612d43fc85b3050e044429883f718aa258c5628269019e122c2ef850080ab0ee406040478006291c52488c9169d009652a8531063e35ba001c0030a2e292c528800309b2009452a853107de245c02a827b0a9e011c1ef815b0a3206bc503824500620602023c02514aa291c5278a49008e22c45a78c01107a210430a8089149901560238b5f149100960a08dcf148e292c0018047149232840128ca919c22f3c1c7820d198a22442e18d6b091234045f28d811896293c58d8a5101f229040888a4d196a2c6410e86d9105e15b465f8c5318ce297c35986b1028a185416d812d177a35cc2778b2b12060c346e280ed19922c7c0b38dd7030606440c6815b14a20f7c13d84d9070a01540c0816f0f922fca02ac247154a0bdc737805506621f241d884ba830734d40c1893483030f7c13d84d907de245c19b835f102614dc5518b29089d05065248b17148d03e641f8c00808f000c28b8a5103ae2954525804700060c941f781c281e72cec02540478006075c52a83ef1ad6292c52880f3009e080400e80190a7e36ec26c84971b0238ec1c78ca10b8608345238df903de314c08888630e5e33143ca87bb0a6a011c0a281430282338473788911c92312c6e7854701f2287426f8e4d04060602023c019003a218c0888a5507de294402784d9169e0f9c2a3827b0db60bcc21b80470c3224ac0b5420388ba372a0f7c00303ae29541f78a47149e1d04355830f0a8d075e52580f30006291c0eb8a4f03de293c5238a490f3e))) (q (q (ReplayFast.packedGroup 6 0x221c524407387be1de44c388ff11ce23c4205807f14a634e4549811903d603ec526854f04f614dc31d8a0710f6057c409896d00620bf440f88be808f0564488403b8256293a017c02f0f4a291c4518a4b007629442258a488077293c524802f148e228c6468d8116362d3c1f3803b0006075c5208df9063e373c5e7838f1942170c1068d6b149a32d40238065158e12bc25685690ade12842a3849b19c21b7c0f98a531c96122462985950e5e319c6548cc50e5632fc44888d51d022ce4625830d1ae613bc12b8167175a0c2c3e68be5025a01cc3618e67084a08c42108613004a390408880d3198e0eec5ba8a36808f32d40178a47114632346c0800303ae089452087a51bf215446e78987071e32842e1820d1ad639bc64782411d1e319c629820f1cf608cc3958ca9198a36ec16388d50f2a2ce462585350f7e011c18f85331add011e5298e4b0b2a338439a8dcf1d020c346b981670c860372017ca490076000c4c381d7044a15d45278241071e32842e18d6b19c2122473785511b9e08340238a4b0076000c2ba802f14a61d4c057404794a235fc525863f0f3a32f431c8911128e29043dd8e8f18ce3934629820f13461cac6548cc5058e3a046258d73055a04f4129825717ca29443ce863f1afe291c58d89871ad62f3c5268cb51aee06c406c80471a0636ea06ccccb199a194451387190f8d02be3d2803b000608944c38575149e00bc5298a4d0d62291c12080af02fa1b6418e80c4815f00bc529803b149e000c4c3857503ae08946b58ca1071e319c29e8ca919c229043558c530e563a046b98cbd1b020834662889118961cd465a88d5061a059c52685c309122ce427782570d6231842ca8e4b07be0904737831f0aa2373c52380d9005e294c01d8a4f0006261c2ba81d7044a25f44ce81311ad632845e7838f18ce14f46548ce114821aac629872b1d0235cc65e8d81041a33144488c4b0e6a32d446a830d02ce29342e18489167213bc12b85951c96291c58d8e6f0ad615c42a88dcf0a6615145f2812d1b8a35746eb830b0f9a109c11884210c1a399c36182ef02221d7c4518dbb01a627d46d180af057217546988b7481b304b46e28d5d1bae0c2c3e68427046210843068e670d860bbc06c875f1b76081c0878cdb143e21cc5178614815f093441285f6805f075c2a7803b149e15d40018225005e02bc3a78a4c815f0f7c13d89fd0416261c488830710061952017c03b0006261c1128575149e090401d8a47149e29343a781d7063e153c551837707be09ec29b84d9122e14cc001815b005e1ee43d18031171e221c0f2892b03d62d341a183bc805f293c526874f0a9e0f7c13d89fd04160c7c551837906ee14dc48b8575044a261c4be8977005e142436c831d047606fa017c987044a15d44bb8c6102b609ec2a784d907be293c2b585710a66146443681eb010a18540e2876f117e0ec417d8031062a02bc01742418d661ea44bb423b9252107a0dfc6d902fa09ec2a784d9130e02842dd863b19fa204c50589ff19ee0bdc21781eb037d089647f88ef11ce151c52941d7948e3924299800303ae23fc47788e70a32153c52941ef81ee36c469141d7949200ec5238a4f0006261c2ba87a512ee1acc7478eb88367154464d412b9076221a052c5510f81022674782068077000c4c380890076293c52385e3014a04ac528820314910686524874f139e30d4679412b814a293c01d80890bc6000c4778987148e04ac3ce85d31222200c3f888bf0ede18544518e2c8257291c0018a4f007602242f180a514961a1447783270a6629344c38a49105e04ac523803b0112178c58b8a488257153c3c583df02b609ec65b886d0f4a07ac042897d18e618545a68b550ede013c45f831705ed029604484010f15022601d8a53014a29443ce8003149e239c4c38a47149a04ac585855b011229240a088a314e104ae5238003014a29445268a4f14a632f4259858b11ce283c044842d1d410296526800300760294095832705622c2c4cb839b076614cc1ff842b03660684042835683031acc73b412b8006294c5278181197a291c01d80a51492292c58588e7130e1e9452b875318c204ac027807708fe384418b81be8257293c001818114a61d4c35987a5148e2924451898711ce3a3c73b85511b9e35ac5e7838f1942170c106804b09321e5401d80a5149629046338529058e2ce45f28b1b0422297c6b98cad09de1efc1938cb51616152c2968cbd1b0236246308c531cde265c2ca8e4b19c204ac09681671b8a35746eb830b0f9a109c1498111097e034c2118421198e0eec3068b751cce176c36141bf9c1218520c0c03b0bb2292a087c987148e043c67385b30a39058e52988e7133e2a32091c8b10ef2261c3d28a570bba2e5474782070502336c413410f82ba162207ccd6b1ae636246508bcf0482291a052ca4f014a0302062c7a51ab610740988e7309b503060018a530db2291c555817d11ce261c45187a51c261fd47478131133a1acc20e89f709b622540df8e46814b00ec2ec8a4a8113294c49f8ad080ef01dc52540479b86375c2248d5f06161d7c17784e48077000c5238a4f0076261c18f854f1232129c2a787a5063e228c2c181c90c2a1484738403b948e293c4518df91ad6000c1c78ca10b8608345298e4b0b2a39245258c67148214f46548cc50f2a) (ReplayFast.packedGroup 6 0x29342e583871ae6261c73785511b7633846e78cbd14b639343ac8bed1b8604ac6eb830b0096190c1778df90ebe06c452a8a4f197a294c2a78a4d14961e944c3831f035e06b454e88a304f613641ef8a07178632dc43980470a0e0ed41ce846908e6325c4098b9504d229ec079404794aa32f4529854f1496261c0988919099225dc1838241008e25f44368c610ede200c02885590c323582025c6c30fae095c12e4025949600945288249009603146fc80d918a629041c78ca1041a1cbc6628e23070e35ac6b98cad0b8633842448b3909de373c6dd8055088615444e98bad1c96000c529859506161f3401b8cb519421cbc6548cbf0006294c2ca8e4b19c229341248dcf1ad609c418686430d86399c6338425025a08c402f80c10841036601786db149e29341e48a48818b00dc52a80250bb22942025c02514a200bc01b8a551a860c7c5238a4f149a2a7436d827b1d5a2b4c2a78a490e9e0f24369822f14a213542408b4f09420be401880d8804b291c45180ed01d200dc52a80c5148215d40018a530b2a392c12485511b9e36ec1c78ca10b8635ac0178ce1091218fc6bf87bb0a6a1efc5278a4d041a1b6c5238a4917ca012c58d83c90932314c1c388911ae60ab462581671b8604ac6eb830b0f9a319c0018a530b2a392c6bf863f049200dc2a88dbb19c232d45268dcf194235ac5e78a471ada06c43af82ef0d86399c0c48025049a0b9c72040ed84b22922074ca47006e228c5698259149103160018a47006e03145298a4d114603a401b85d914a903a65a887ed11ce08244868da0818b228c5698259149100de01b8a51149e291c0018a4d1492050407440c1844a184a01bc003006e279c41f802f0db6291c52480c5000600dc52580c1005d031633f89870f4a2a844f98da303a629345278e2113fe13da060c6db182a176440a4037849215446dd8d6b179e0e3c65085c3041a292c633853d198a1e546548dcf000600bc36d8a4714922f942948b1b006e1434527823b19c2224459c85350f7e290474f80c5149e29240608a471146160c01786db0f4a072430a872714990316737867f0fea261c3d288ef04820c742bc86b104060314629841d175e360472682eb01f239cc0ee89db03b61f44127824681830abc12483df148e00dc525802f0db6050c527850d1492000c47784a10af203040f98a4d105e17fc04185a10d621acc52983db083a2c7c5e140c19b3603b43c98853110e293201bca471492292c4518249000600bc36d829103de19fc4c387a511de138452782410262380420e853f112a29343a7882f006e06b40d785030a2203045038292806f2f3c52581ef149e29046338291148e292458d8be500061e946228a5f18a629346c08d6b1ae63624017824911de261c1208131196a00dc1c78ca10b86083429e8cc50f2a32a429482c7167232b42778dcf1b76015422188a3083a22544668e73047639bc2a886db146639346708aab037d07be5238a491146293c0f785830f4a29345d285fe83df291c525802f0db6293c001823b09aa0a4452488a304920abc4c38ca3052a2a740d681af0a0614443d28a4d0bfe2aac3a7882f0d621acc4b5841d112a39cc466829314a6283c27186f708c61a543fe827f161a07ba14aca4d14960abc6518a4901061a3452942938636092c1ef827b02b614dc5518b2d00620ef40f283430cea082c2f280a08523291c0018a49149e29340a080e884e32f3c5238a4917ca2c6c16d425d884e1834295425b94823a7a12bc4d71ccd094e5208de480bf373c02f424d8f3a261c4518a268493293c3d28a47114600bc36d8a4d1492060639386b10301091652a8b171491075e52a81d70d41077652a88ef0d4100be523802f149e077412280491495091652a8b17149107760178a55149e09145238003130e094c523802f149e09140018a5511de261c12087a5026209345e7838f194208345258c670a7a33146548a41188a314c39582c717ca292458d82851ad6170c3ca8b390cfe228c20e889516fe312c27782571ae63624739880303ba08ec7378551149a1b6460582491b76393465a803719c20c740df425394a2080c52441bf825a093c0df424d94aa2c5c524424989d22952123ccff037f37146e789e913a606fa122c2451496293c0178a55048e1b345b28048848f000c0178245149a292452a88e9010506fe6ae875f0ee20c2c0df42459496293c122802f148e292452a8b17009109161228a4d14a2000c527802f148e2954524814101d10916527802f149a291c5248a55048a228c2c186d90f4a160430a8726848b000c527802f149a30741ef82af14aa291c524882f0e9e294c13d8a4b099e09140018a4f005e291c5248a55028203a2122c2fb05e2056c0188053151e0c6c1ef8a5304f61b6445187a511de261c12382450242214c3b785ad12b61f846a78586848f0c6c1ef874f14a609ec36c88ef048a1854143424594a607ac42a88dd080614fc4ad8093169a32ca074c8a3130e1e4c4d4868301d108ee4f08993166906fe17781be844b390401241d7961e1a720dfc6c3092105f62418a5482b3294c13d84d908d504c64798e8e8257373c2a8855e821f1e742e640dd8092292a017ca4f005e03740248a4a81bb00bc5238a49149a1c4c35886b31d7103662d08586815f1e743a68b4f1b4a1fa43588d8a80ff)) (q (ReplayFast.packedGroup 6 0x1c2c11b831f131e318446580f9043b14cc71a81ef85be378a0bdcdcf0aa207bc338817a8407319c29440ed98ce074a06ec203149e037435886b3148e3ae452440dd8406291c0768203001211dc527821d0d921b2c5e081bd0a5e0c9c06e421d9042291a0abc3050082346206eca470e7603740ab4203949e012452541fb93a607720f7ca510c7e05ea097c04701e204ba0eec679175a0402097cbad1bae0c2c5cd81fb025d06866d7875a825f38ec0974167975a04ba080c9270202059a097c4c709960684097823082cf06240da83c6825f10840da81bf092e392c51e40e9804a291c3dc829b047d00260048a4c81233aec0788091036607ba04ac55102cd01de6fc8bad03f62e6c6eb80f1011236ea025c98704390026004812f148e292452781db0d661ac47004009804a002404a8a5302ca292a004c0e9012a0c9c0978a4914a600945238a4f1cd600243a786d90f3e3884001829b149608bc29984d904a207743038a11009633f403b82030a2201c464f81d506662c1c17282971ac9080e5088a5309b229243038cfd0b750776525829b03ba294a074ca49148e39ac001812f012a294c0128a4f001203a414d8a4b03bb07741ef8509040630aa048c551012108e6759828e83bb0cc40ee4225906a2924462889f1ba620ec6cf86830b4d08863a78b9e83df19e45d681ee843b09043d28e8f1d7104be04a8a53063e1f7c529812f148e292404a8a4f02821d3c01284070db6137c4958a4b007a21aa044c98718021e9412080888413227c52786db09be1c9c70681e91bf9080e26c83df053609ec18f854f080e2a8c65b805b06ee21b459d8dad00a204f20f9ca4b18ce07ca0fdc6c30fae0684118842109ae06d207eca4f10761ddc07e81210d6238da0f9ca41177907be4938101037606d429541dd94a613641ef827b0a9e18ec05084d905362a8c65b8e0e825f291c524812f14a223245a8412f94a6025400484010aea2eaa094c129025e0cf20edc5ff149d074e1c7853d1495072652581fb183506fe73482388377399c21241b59cce08e20d8ce411ca106ae6ba8cac834339bc21341899cde10c20c0c535088505ee6bc87be82cf1ef43e041378a86244c1744007800e04da0abc38b00490316062825a82a3055c52441418b96293a09ec151149504ee3d38b3e825b0f24527412392f60092081c141149103ce17b8a50818b02bc55b4009948e29247358009149d012e52489ed0b7e0d443a786d90c0e234c477821d0af61ac425e81a10c0616744b24009948e2924025800314a21d3c36c88ef043a15ec18e86b10d661d0c46487af083a225400489651132298422d89d8814b02bc633872d156e292c5208734809735fc5e7838f17ca291c5248b1b015e1d9c633872d156e126467088911cd603146ac8a51004a293c2e58c531942292c52082eb035605ec07c8dbb1b8606cc21a82e3098a04f40528e3500061d3c04a831f0f5e232473780f30db6012c57940f3812a0c7c3ef8a52809724ac437804b0c0e117c0c0404b812a32d42998dbb149629046298c67148e292458d8be51c9a294c0128bcf1b9e04ac2a882df1b7a375c185804b01e60bbc020875f036a04da07cca49149e1d3c4648a77108220f430a888715c203f42df8627197503ce13384c10d8903b64518e1c81d7012452540e9907e23bc4f3810281bb009452388b116e102565238245012903666558de2818b3284525838f18ce14f4654852904b5030652584d9115a0d8c2f940af8276292a04aca4b149e01245238a49000602545268a550db215b410e82a10c2902565278a491496295401280af012a2932057c1110a7e18b443980e514990256523821d0d621acc700407f91de1fd44c387a5114609043588e7a80e71a5450d893f133e239c49b402f9496319c12940259496291c5278025009200bc36d88210d6629240758eb880ab03745274037856600dc34740479b9e15444e94037812a1332012c02f0db6291c0018249114600dc52a81ad035e293452780250ef201cc0128003149a011c523898700a901ce4c387a5026217746d18aab040e349c11983e700e6294465e881b0fd2294c4f78bb5069217a410582d880e7293c3d28779130e1774098823314960c7c03f8073149101fe5248a4f0f4a1de44c385dd026208cc5038d2707ce292c7068123110e01444d740558ef2177452787a519621d3441e807e808f292c01b804714aa17645284047948e293c023802500061de4451898713ae17740574047948e0094001802f006e29545278ad30aea0cc452686db14a606743cd88a303761de44c389d7123217b44cf88230bba1ac442082e11a4e1f9c46c4025871e32842e18d6b005e00dc52a8ce10912291c5278cb5149a09246e7820d00061b6c6dd8551063e009473785cb1496319c1078c53070e29046548cc51c461cac46a8cbf167227a429a844313a6011c528830d1b8604ac1858055049215446e7802f006e29545238a4f004a29342e583871ad636ec1c78ca1041a083c6628e2313d2274c2e18ce109122ce429a844318ce314c3958cb51496290446a8ca9197e000c023830d1b8604ac1858dd71cde06bc0d680c114a2281c0ad81e104be0ef2060ce4b00960bbc096875e80ab37e45a7864304420f9c02584fb1c96393413d8e1306ce24a4492820b171618f2023cd6b149e) (ReplayFast.packedGroup 6 0x147c2ad807080e70c7c2998025000a294414e84d519060bd448082ff04de0984042847f00a22ec2038ca4919be1d3c527404b800a009430d8a511492001401284b91a0e291c5eb831f105e168410e401b89ae38ea005c27d0015001606e801b14aa000c52680050f7200244738a4f1466066442a88530c2a243c4bb401b804a00140258a510536292400d88c5148e1ee45268a15111221344248a4f1ba618543158ae080970024526801b01ba000c0398a49118a181c50d8a47066a00143dc88e70e1625944c28a4f1d5e262465c8a910e8a21c43be401b8096373c5e7838f01ba32841068a4714922c6c5f280af198a001452680090006239c2e180250aa20c7c5258a4100e229446c0867105360a7c14c84df00ee36ec52782210406297c052828f05c634040a683b7008e33840f9801b0fbe392a03bc0dd004a00140388a51053e0a6426f829b148e29240048a4d066a1ee400188e7113e293c65881fd0e9a20f442c885710b622ec30a8665170e25dc5978a03127607dc38c868a80e3292c18f80dd0a662924004800311ce01c452780c11a5a3184523800901ba000c47380250e1638d445381ee80e3292400287b90012037400188e7148e227c5278eaf1312369a025c0dd000a291c524804b14a203a42998025053e0a6426f829b0f720c7c52680090006239c4178071149e088436c874f1496094406c807707d204144e28863018e0f4416f40c78a66064c0c8818f10c601f416f888d079a31e412540778a66021448088cb057a04ca025ca47063e293400480dd0006239c012817f17ae1c2c11b898f18c2292c41785331c6a229c2cf81ee800b03740028a55000629340048a4f1466215442986150ea5006e6fc819e800b001400f8023149a293c5238a4b0dbe218c085802514921d3c00d86db1256031a00dca4f00360374004800311ce291c0258a488037002406e80031496006c0a28752803703bc7258bcf071e0374650820d149e03b4662800519c222445ec80090006239c5268a4718ce1b7c629872b0082292458d8be5177a06ac01281f10216007c0118a4b10c603640728671018236040f98ebb008e154466b879702f6373c3a7853300362714581822d04462e1c49586b30dae2e3c03b8a4f0d622f043598005018207c45238a4d0dbe002406e800311ce042c00f80231496218c52480d901ca1d3c012889f0466081c490876b019623dc14082270b4e0be40f38301060604e463c85f5186d01de6dd80f102560c2c03b8b310c5a130404989ab0b661042077c0051492292c06c831f0fbd03060f88a47149a1b7c00480dd0006239c085801f0046292c4318a4901b203943a7899f1a5a23240a88c61087604f4060827b0a9e0bb46aa40e5949a29243a78a470012037400188e7004a29444cf87af1a5a23240a88c610efe10ec4e286f51256014c36d84610a8d0366011801f149a0094085886301c9022665a802e80d315446e7871d029a04ba020ceb300772a9c16b4005811200140778a4e800b291c5248a4d0112010472580250076231407e8533000a293c6e980690c2e19a4525805302ae13640ea802105e9001607e8025077e00ec00285330082392c1ef8af101b103f60448a49148e03745268009000604a41128a4e81b32c2452540058112291c5268a4b1492234c00480dd000601cc30380250662293c3a789ed0512040c5458cb91aca1fcc33480050c12055c752403b94a20224525803b01fa0c7c06e85330012000c4738025077e385c06c8d2c81fb01a452740d981b2318445340898112293436f8a468113022406e8003149a00244738083149103e6092820119a502265238a4901ba01047258a4d004a153c04480f904f6292c26c810f1906293c3a78533063e101c09a83db04162abc6b2855503aa0bfc04685051bc608240e240f9948e2924526800901ba000c473802514a2292c07c8c8d1a5a0c7c26088a518c2232c29981ee81130104725854f149229340128331011209ec1ef8cb706660d9c1058a4b149e13646ec874f1bd20bf2044c331149a002406e800311ce00945238a511496267c3d7897d19de318445380f90a660efc06c40418112010452780ef94aa2924526860701ba000c0048a470e9e1a8c51981990db21964428884f13b615fc1628a848083022452380411c9101a606e80030012267c5b040418112293c0208a511492293452380fd1492291c526874f064e00941df85330c0e03644628dd31496359433481568083022419380dd0a66291c5248a4d0c0e0024001807311a6292c0778a4f0e9e27b41418a8b00a619a40028009133e00941df8af101b2218c020815700d21ebc67d40ef8bfa291a01dca471492293400480dd0006294438487730075022652480dd01122934004800311ce020a044ca47149a1b7c2a88025047e19c46e78bcf071e0374650820d17ca291c5248b1b015e3314004800311ce170c0878d81149e02246dd8ce1112208f452f81f31a02053407883b7008e04ac18580ef011208fc012831f0a660efc20680d881df01fc03b4089949e0374004800311ce03bc044419f975a0c2c03b40ef847e043c2998025077e292c0778267081a067c62c410f80120374087800283e7291c5e78c5301ba2f945248b1b14be07cc32e423f948e293436f80dd149629445248a4d0012000c4738025148e)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac28e810b020a12e41ed807b0f5e23bc35986b1063a1ab43198965083a339203dc03f0786023c1158597016e01ec43c83a916661572057ca0f001201d404783c306362bbc5278a490e9e1c8c0138c05010723bc1544075949e338450780091496016463380a1041e08ac0138a11141627fc577855b164e04443cd807501061c3c5244083811e0f0c18d853f168236f41aa8959038209a41be887314921d3c464886f1afa28fc5ff8d3518c607c45b587d9102e206c1cf88a1010617ec0aa861e80eb002402c8ca104fa335c6628891164e35ac59c879b1c7629046298df90e5601041c8800900b204445298497148208ac6508dcf1c9a36ec2a889e9076e32d4023867911aa2eb403a892707da12d41b784c30b1e334c51e87590342012a050caef025a2922040c441086a196c650820c80f700fc643406f896a2b32028c53f179100ae29d87da804f00ac01387af14a100ae18f8a49141e00245258059137e2bbc4e18cc914a60fbc527802b004e2944508855b163226c43a78c65046a21bc4958917022235f44b3800104f2275430a847d03b218041f882d303820f641f0821508f100ae5078009011e2bbc4e189bf118e284418f822b0056009c5288a530ab6292c02c8051141e002418f802b1386068c1e189871492293c11d802714a2283c0048aef0af62aac31886330a76300c08687e280a329244d883c3016e261c5228aad00a201ec037811104e6033c69b8ea280df291406d81e5006601bc13c84de80a3002402c8b4d015a14440fc402b804e29444df89c31422283c577855b0a82292c015812d149100b62cd81488057294c1f7858f00120164047831f1ae208ac0888015005607041b6837b169201ac1f384d1168e00e4070402b9b220444004822b14a6218c015898f02ee34d2015c00914a625dc556814514ba28fa00ac5310029009e5078a53004e13645254027938600ac1d1855b141e294c13d800900b20304015802713860144004803f0f7208ac0478e8d01020ecc0d180d503da00b4179879b111223245244081801200fc1158e8d01022922028ca0f015e156c028882c813331846be8a4a8103038406b804d005a366c1794027801208ac52984690216026427985110b2621b401480a9004e05aa028ca0f07de294a015c9c31a7a283c5298a1104f6014401580310012030405789b7137e270c577855b1496013c17e804d011e1ebc004822b010222942b08a488103002406a80e10142068a028ca4b149e283c00480590456014404081af145502660d78009010211a42798b4c80a32bbc060855b141e0024524874f10de08ac529827b00a211a404c803910d901462ad8a0f142202bc529827b03ca030c287886d152e014406840c3863e057a060caef025a292205ac0a71c85028618c83df14a609ec00480b512ba293c6328c61149634e426c858d1b8e281c05082d3005624d2057ca0f14a6284413d89c30012156c02c822b01820cc428984f517222e840578368818309ec0368cb7015f0f9c3d288888007025400140a598aa033c56240979496025c00281650049025e5258097000a294401283f70c35025e52380070bfa02540018a4f0a660c9c01283bf000a0a940038a47149229343a7816314a2135404b8881081e009400284b9012a341c0018a47000e293c524874f02c6181c00488e7118a35240db896b12d22b845c3872707ca117c2d086d51cee079425581e901862d6a04bc6df148d02565278a4d0d82291c527873b1d561b4a042c3b703f5016602c8a4a803710a40da801b037d020e335824280fb0edc4f4867913a62eb403aca531c9a125c08040559a820152039c07501a901c66eb8e3b0302112433c816680bf12d40888e391449015604a80f103660772025cdcf0aa20dfa024c37b012d001e004800714aa01540018a4d11d2020c524401b803628f2003ca47149a0504003402f825a2922003c071149600140258ac7004a050c03e8a510612001c0d684df010a01ca003c0050096019456380710a8e392c0048a4f1496012400185950aea37e42a88dcf1b7601f46c08ce1179e0e3c650820d18a61cbc6628891196a26b45238a51004a293401782d7029a274c5d68cd71a020edc18587cd18ce19c45208d0714922f946bb8b1b0cba03c46eb8b9b0d8606ec1188421039e398c0d8805f000e228c06983ba80fb012c5258a4f0092000c038807c810b00f462f407d8012267c0028143004a12e46838065149a0c7c2998a47149e15d45638a490e9e323403e81f1031a042c0a8856708762bcc2a34071800a012c5278a4b0092000c0048a47149a01c4030898302ba294435484ec80e32934002804b149e15d405280710db61c9c5244071800a012c5278a4d0aea292c012808514a202945c384d5053a050c25c80490ad215bc2988111198e01c434589c504c6335417f826f01ea064c1ee40a5800a291c358897313210216002804b149e292c0248009000606742ba8a470d2621042c540718222293c5c38ae1137600140128a47045e2c0c3aa81e48097001401283f70096294414e89951495012e004804b14961ebc5278049173a000a025c025000a0fdc29880091496050c4cf804b035e06b41518a4f149a03ac18f800311ce01c2025ca4b000a0fdc36e804b149901de00280250286186c6a58c5e80e3291c524804b1192) (ReplayFast.packedGroup 6 0x1c3c2ec8a5080ef01dc52a85d914a223040418a4d00620adc1fd88a8810729542ba803107ee176452885c1064e03046ea40779492293436c874f0306212c018801f0456044425a853f06de01dc60e808f0bb228ac0e087a514a2144c6318bfd0ac101de00f822b096a04441b783ab00ee318c2c981c1010e20c46c8407f8f122954582884b05161b8437188e28063291c0048007000601ec52a88e9141a212c52786670062292446285ac80f715d404b4077896a04446c68a2480db2954477803280c70d04718405d8cf607042a186db0d39016e2938a3a80af0334534404990962952023c533063e0d52020c04500862d0a01dc91f125225f201bca4d14360f8c6dc403394aa002c6ef403194aa215437186a0805f295436c800b107e075a015c01b149d00a610981c08037006c5254023813e026c0e0401b8036292200fc0590129006e00d801f0006001c0128005148e1d3c36c8143160a14fc0328023106206bc03b4023960615ea00fc01b11f2008c02c86d9011e1d3c014801b0a7e009c5a6801f021621bc0e0809f043617940c181870416180450e82dd0056214c30a402b96ae0e8c28189fc80471b6402c808f0e9e00a4005801b0a7e009c5a681f111f2008c085886f0382167c0b589c517fe027c10d80390e0217944c781870d2e17ec3008c93143a16145b5839f01ee00ac429861480572fa469e827480471b64096401b8036294c26c86d90046294c4ad88ff14b900a611786d2804f028c057402390aa214c36c86150e4d006e529827b00120164529811909b211a423588ff011e1b640058b5d045602b2005ca4b00ae293c0058a0f14a600ac528827b0ab613645f98a490232047c0ed86b10d661e9420e888907ce2c4456e8aa9006230ec2c3400b8016283c004802914c9002e5078a11005629442ad801b141e294c00584971c76015c6fc8a11005629440138dcf00123934577855b064620fc6dd8be30aa214fc6b581df149632d40428a5304f6002401b8049005e364200dc023003500a650780590011008e529827b006e01740318d3d06cd006e0058a11141e00ac5258cb500462bbc66480270d36294c24b8e3b0f72015c6fc8dcf001239342a8808f149204b44458ac9164e3a1c42e834f1ad60994042400b9496009c524800b15de293c04181da8017015c507800900b2023c508802b14a2002c159855b14a609ec0508c3b0d1e1ee42a189b3018e0ddc69e8a491116228c00d808f13fa016c02e8b4d159200ca00dc22f0af5002e01180270f72283c0158d8100122bbc0148323119e32845258c67008235ac5f2807b0016312c6808a110046015c01388ed0aa2373c6dd83b7008235ac0158a51141e292c6338aef00520c8c4678ca11bf23604726806d18a6083c5208ce10e563acc01d85530e3a011c5d6830b0036012c0d080f101f21d64044406d80461ee45108a4e8083292c0118aef0052041c190802b14a2283c00483e9040a0af415f8a49025a2062014c7b90056283c00480290f72283c0048a4b18ce01646508be500f500a6014800b1a0100a65088023004e23b42a88dcf1b760edc5248023141e0024525802711da2f8c29f8e3d14a6156c0158a5117e604645f28a0f0012039c0158d811ad6312c3dc8023136a261c02b87f5004e23b45258059011e294452984d91b7637e4508827b1c9a156c0148c67149636ec3dc8df905a212046ca8bd11a821cb40238bad0616006c02580f10e3a031452f8a2119c500a64fe8a9700da2d540cd8b6d0052013c02382f3175a0c5c185801b00fe012c02081f48017319c02c8ca104fa002c11e82e319c63314622820e80f709f40e48cc51122338c6228c53148201ea014c00900b2294c26c827b1ad608ac6258d411b2a08045b682d508d204640ac8c6d014e02ac0e5818500ba00a203fcc530d7214fc5b5404198ce07246508d45050a01045e8807f19c5015e525855b141e294c508802b14a209ec1ef80cf06ce002402c80cb00ae017406840d385f200c44de40d1801208ac61140cb94a629445f9811f023213641ef827b0196281c4aa40cf8056283c2ad8a4b14a2294c0ad8db517e5032e5298a5104f6056c1f94023805629445088023149e241447f8a0f14a609ec2ad8a4b0b1a0dd4682811f102633dc0f58a490c2a076a011ca0f14a6033c47784971c76008c01580271422373c0048e4d1bf232d40658a0f00122bbc5258b27025a2922065cd6b182a36ec2a8808580b232846338ce11b0229441c781d314f2032c4d688911a02312c2a98084819f2bbc4b88bd51491008e0678a4a803b0084011801d0a7e34aa067c8ff141e156c2c740cb841a331470f864b1c49006e36187d70312006c11840c79366283c5298c05072e2a5a061c3c3069d030612f8e7e815f02a40e040a194a6133c202822880f7351411c402b95de00ac5248075949e1d3c0cb8722805702845778a4f1492292c3a7857b1422283c004807514a627fc2ad802b018202ba015c0a115de293c5248a4b0e9e21bc2bd872300ea283c00480271422294c50589ff0ab61e6c05788730186042c08283db007e14744c7807b0476228c55586310055030e52588730f3608ac047831b119205ac5ff8169007e263c1ed88ef0d661ac40418aad083a150c2f988ad0ac22dac32b881b034903060218a4f149221bc391822b10e6)) (q (ReplayFast.packedGroup 6 0x8c2278a3b08da09a40de87d918c20312026c00500b22992024c0ad004628ec0de846c807f00ac18f8533000a08ac3d28acf04d202fc67587d903ca29240338e210c62037a019ca4b00560014017832b04be29a2017cb8f000a00ac02c822b011e35c45248727025a318430a81eb03c2011c43983db007233e200eca4d1492292c015852f064e001400f801514ca023c115801d0222030459d86db163a070426f8079007202dc4318e210a9224d2015c009149d00a6004802b005e001455c81af016200a45d180e4805f084400287a5045600e40178011001a2cec5254029835e00a40198b3b149500ce002802909be00e410887a5045600be0028acd19da355a014c35d09fe0164002831f0f4a06bc299822b011e004443b80b9005e00140478533069e0f540618df906c2373c2a78e4b0a960164650821118a62cf410683871ad60de41bd837719c208ac2a88dbb197a1d4c5258d8118c2083c5d9819501160edc0348a3f022200a45ba402f99a2113c4c780ad037a02641ed402b800a0164532401d811e14cc19383c300ad002e02d89788013293420c80090d563192004ca4b149a03f401f80cf177200cc004808f0016294400d8a53005e106434e885f10ba00ac1e1822b0a86173c47f8b27022200743d281c1010a0124369886f12be28fc675812300e500fe5258a4d00162944015801b00660024529853f011e08ac52884d907860f7c13d831b15e20d541ed80d3007e013c1d9804d01c1012620c8085050d00ce5d38033023603ec08e810d149900ce01986b1149a021407540338066000c07a8a4d02fa021435982868067006c5d380490d621acc2e280331499012601887528037006c52680d901ae185407c8a488037007c024802501ce023c6dd822b1ad632846fc800b071e083421a801b07120e0407a853f149a32d407e8a33006601b470f80db1c761e5408881c1043e33844488c671a02074c31189ad0dfe0a1c61e89710c2a01f43028dce8037012434483e7004a1e945bb81a31496002c047822b0a7e29345288a33006601b400d8a5311fe136413d828d1a5501260248075018e034403280750db6007c532406580ca291a03ac07514962934593812d149101d60048b65000d01260678049000e0c8c6e8400b949a1ebc03f8a4b1492232400580ed179a001c0e6808f00ea03f420c874f107214fc4378dbd06aa03344398089011e08ac0888be3147e2ffc0f8839f16d501fe52488c9001603b45e68007039a08ac08880f5091e29343a78a4b117221bc69a407580fe00c404180911492293403a8a548123031c2e280311d25020e355813b149101fe355898d01fe01fc524812d149901fe041813b1491002e00580f500fd002e3d7807f0092292c526800b18c901fe004807f000501ee636845080c701ec2ba8096802f004400b806280cb228c10b405580aa019404840998d560262050c01f0141043607e85ee805b00b4001410795b6033a015c02b14a9040e2a580651849040611a807b80f60012040c0811499022e6628cd71c0d01de633801f1cc10176633801f194209f2005ca5518c2007c1158a4900ca1aac3598a4d0016377c51986d90e9e1a7403b88ff12be294c2a180af03fe39e430081111c0a35f4045817102f2024c2ae81d9073e017409b87dd029e1c5a00dc01b14a903fe2bb8a5481fb002c52a407180ca01c2034c06500d103e60ed8a5481ef01941d040f58f5a2952077c0650fbd03b63878a5481d7071c52a40e980ca2eaa073cc1514a9039603284c881bb019428c40db920a295206cc85314a9035e42a8a5481a31b8c52a40cf907e2952065c0650829031e3708a54818b1ae45ff4089949a29242fd80890dfd02be526874f0c021bfa054cbd51491029e1158a5308fa1a940c6858d0166028459d8a2c813f294c2a78e94810b1d3c524404d809a03ca032ca4f00b20194002801500b2029c526800b0a26144436d87a500ca001404f808f0a62292409687270e9e38f411586b10d66292c4378111083a35f40e08ac918c62afc0548085015700e40b540a780b201945328004814700fc54a409f813e2922050c015122e078204fca4f1496293403287a51136210c41f89f3119a39cc600870f14a20164298800500161b643a78db703b615ec11581450d621acc00a811113a235f45d180850316026c69c88f9156a250c2de409b940e0784000826d0c2a318c30083f10381021638086ff024e180457b8a0080cb29245268a4f0db201945238009000e01ec1358bdd109623146e9888f0c4a1492032ca4f149a292436c8031025a076c03288a50b0618543d2858080cb0c7c5258085003e01944f38003013e2992032c83f149e2934032809b013e13744fb8a52813f000c5268a4f0db229240d781ad025a00b204dc83f149a293c36c800b1541015e02b8354812f007c07f80150569025629883f70212051c02fc0030456017a02cc059012902260b9855c8107121452a407797522952018ca4f149601dc52a857500620fdc2ec8a4d15862944524872707f21c9c35986b11cb501de5268a49006201dc1e1831b010602161158143022212d424788b902d1020e36c812c80ef1b64524812d1492007c36c800b107e020c0eb81110d3a150c01988ff063601dc018822b0286017c043805d0e1e01e40358a511a7a23e471740839492) (ReplayFast.packedGroup 6 0x8c01589d1140e2af452680a1000209dc53d8255087e10e4051801d11ce09045c7802103ca04640d3402b8032002c088898709b208ac3d2804110ce10cc45e863a8047002c07481071801008655e801f022208ac04389bb038213ec10f802f0a09007600f811107e6074427d8d9280371e940204019804600645af8a488033007c01585310036000c11581110a9e0cc407b8019010e2d240e0807900d60db41b583a5072a09e4070803901410066001801f00360064015854f002a0cc407786db07de14c4053809f149a293c1158a3f028a29243a782868033006c00f802b0202000c00a891707de14c45278033003e00ac52685310046293c001822b0222286c41b801d0032008404389bb03821b6c63180a90c2a02bc524401d8046006c001801f106e00ac5268063122e0fbc2988a4f0456044400e802d00761ee43d4879d14a22744050833b04aa29243a7860704d600dc2f2833917aa02641f88d508077018c526802d143600ec5be8a488067153c19880ef02061b6c019801d007e1e741f789170006007c00a854f066214c4080810301de1b6c019803f00c606f435981c3149100fe52884d9140e2a8c13d83df06be034a019ca4d003e08ac08880190042021c5248cb7038208643a78a5100f201ac1b6879d133e0dac05e83d908ca119c0298bfb10de0612017ca4d010a27042f2402d906e2e3c36b87a9022500ae0048a4e8047006c00f800304560444005808f14ca14fc1e18063028612d400683ed00de01440e086db149a111c5a4807901fa09a458e8323113a0ebc541896112de202467586330da1006e527801b0006007c11581110a62245c00a87a50046021c5a481c100f201ac0158323004e20d438f83e703f900ae11581a311160f5c3108e2901a9008e29887a507de005c005889b0046222a013c02d0015008e29883ef002e002c5278323107a2104526861501de1b6c3938a48803b000c4c78a3b0146076200bc14300bd003648480028017293c00280590456002c53280990db629343938a4880172934527802b003a01642998ca11bf200146dd800b14a235fc31f801714ca32d4670802f00560c7c015801d00b214cc0028017196a1e941c78081194208340058a51118233840888e3b0c7e35fc0478df91ba235ac24487bb001a263c4c68e45070e334c38e8e1f1c46312c01189b908121f143f2400d8c7e007402c800514ca338465a87a5071e020424487bb194208346c78df918ce00340e9871d198a388c6258023037a267c013402f9b9e0c7c71e8be319a635ac21e84890f76003438e80f1009601c40dc889100ba387a013c7b50c29008e6dd8a531c9a125c02a40178016294400e87a5130e04c400b8d8f0706045c3598a9a802f00ac00e800b14a20c7c02c8533000a08ac04780230aa2373c015801d0016294418f807700ba319c5258cbd1c9a18fc6bf80591bf200146dd81af19c200bc299822b011e010c1e98017120229a459d802702160b240b6402f9ad6003424487bb076e01a444881d31575008e5a683db0c423234524400d8db60e1c0968a48801700140158059001a002c2998acf002335c400a89fa801b002c01580050456023c3d2800d002200e401183db008e0f3c1ea8b77035228845258b3b005e15142a58bfb126900be01580050016023c1ed804d008d00a6002898f1529008e01181e9171e1c9c5244023800a00e40f4800b0066007401580590a6608ac0478c610d561ac4525831f0046292c00e801103d2002c3d2802b005e229450a888d07ce0f6c518402394a6008c0148047079e0f540888e3d147e24d40e08215032631e4282402399862922005c03300560014011803900b200141158533011e009c08580ad0f4a00fc00584e100ae05844c7849d037a18ea011c02b00920164002808f0a6608ac5a681af0216008c05680271ae20d040f0806518c2185452581870c32016c0158059000a08ac299808f0046009c08580ad0d5e086c5a686db0f4a17940a98b7700520d5202dca5309b2016a032c5330f4a002c270805b037a1d4c525898f0422127c001405b94a609dc237405780b214cc002808f045602b43d28027021600fc00584e1004608445108a5311fe069a024c00500b2023c299822b169a1b6c08580270002137c01c803f0e4e292201fcc610d5605aa019c02b00b214cc002822b011e1e9402480330002015c0138b4d021600fc26f8c610d5602aa02bc02b000a023c02b802b00b2001427d8a6480af0f6c0268046809f0f9c44640498056016429980050456023c3d286b3007e012427d8a648093001402c8a65000a00ac00e80591ae207a41a085330f4a137c02488a5142a22341f3833f159d01260158533000a023c1ed8354807f2d3428384fb009100ce01580590a660014115808f0f4a00cc01f80c9009e009c0568023169a042c28384fb147601242368de718c205aa027c033000a00ac02c804d09f62992026c01d0056001402c8533114a1e9450a8acf111a0f9c5bb83230456023c05f81e506da04440e0403f803a00cc45287a5142a001401983d3114a00ac02c85330456023c3d2831f009a141c27d804f000a0f4c00e88a5171e00ac02c85330456023c3d289870262078c5bb888d1496054c1f3803f004e02b401187b3185e11b42f28c6102e9013e0888e3d038214140f28027015a))) (q (q (ReplayFast.packedGroup 4 0x2cec5d18022801f002c00e87a30eda23ec08e81211496007c002822b0056004c00781ad027e04142988ba3194e042408a8313004628fc593897d04de13844cf802d19d61f8449a814b02de0bcc0798020805b226c005402b949600740008005003e00ac4e8801503c100ae005801d022e0484103889b0f46222a00eca491496007c088801d01f629345c780050456002c420802d0f9214c40f58ad5013a18045ea874f0126294404c85e506621cfc4e88ba30135008e4c789871476394c668401d8012292c00f86150f4a06f44c68005130e00a401c898f002a0044668401b816a364a00cc019149600140158a510a620fbc00e401980b20444002822b0a62008c00583ef0032021c0e0854f0b820cc407483a706d9006600c80050456008c5268531149e0fbc04c854f01ba1b6c3938a488033002c0158111000a08ac29883ef03b228ec5258019197a006c433843f006a153c2c68471023209cc0f2402b949e1aac005889b0f4a293429883ef0a9e00ac52440239496008c298800507de293c01786ab003900be005889b0f4a153c29883ef149200ac526402d80162104600402b8016210c39386db0195008e528800b1b922922010c89b0f4a013a00ec917003e005400e814314720524347864c803b293c00c801f130e005426c89170456) (ReplayFast.packedGroup 3 0x2922003c001000a000c3d28a1480072f8c0034001800a00045238e49000d000652480030002293a001c005000637245284003949e292c001814300c201bc59380451136106a001ca4b1492001402c85310032004c1fb80170222003c0018087038201ac03c80a518aa003400d8015012a009c44d8ac5029202cc05c80bb1b7e09641b58a5109f6265200cc001149d004e5278019149a1b6c0098ae30e4e292200cc05914ca000a009c01300b2299400140138db633d2007c22b0005001652780310003002400c8a53001200743d188fb0002292c00f8005001e29444cf897d131a00a4298803914e6044400a84df1376)) (q (ReplayFast.packedGroup 2 0x94047822b06de0044314807b0381001e02c81110a62001c452800d011a003c4518006801f291c1158b4901a900360068007114a000400584b507ee099422880e311462c8c523400d800e000400584b50222292c0a1886302da08ac4518a46800f001c01280010016292c0a1806f00b2293453286db1b6e) (ReplayFast.packedGroup 1 0x5278009000e000c18f8000800700e401e80248003000400584b500b204441fb85311496003400080051ba2291c7248002801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800200000004000040000000000002000a000000460200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800200000004000040000000000002000a000000460200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800200000004000040000000000002000a000000460200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 54, 58, 85, 87, 101, 154, 174, 205, 219, 235, 250] 0x40008000800200000004000040000000000002000a000000460200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
