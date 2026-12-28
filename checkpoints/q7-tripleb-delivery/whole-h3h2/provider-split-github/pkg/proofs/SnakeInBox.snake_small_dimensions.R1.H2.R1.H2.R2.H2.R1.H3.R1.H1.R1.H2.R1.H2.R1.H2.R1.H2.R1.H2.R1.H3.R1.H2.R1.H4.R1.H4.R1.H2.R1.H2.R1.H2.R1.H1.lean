import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc29833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x151872))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e22442)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x610a212422843084)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xff5f73ec)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc758723e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110619268)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc78881)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf95eb25a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbfd782ee)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13c8c8)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11be3026e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbbd702de)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13b846)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x117e2826c)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1025fd3f8)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13666527e)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c145) (leaf 0xe05b924c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2b44682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1922a444809) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xeddd4254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11fe38270)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x132834)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd259d338)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13b66f280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc39867) (leaf 0x142854))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10c611266)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10f18d) (leaf 0x149862))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12c8a8)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643484)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x104a07) (leaf 0x14585a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1368bc)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x130830)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120810)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdedb624c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11161b268)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12d653278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11de34270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x106605262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12964b276)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc838e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1378be)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1035ff3fc)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121892)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63cc71873)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x6a054)) (.fork (leaf 0x10e195) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfe5f525e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13165b27a)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12b826)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb4d62234)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x141852)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21d439855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xf25dd256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124e42274)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1f61ec3583b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x115623444)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x110197) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc7d8830e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x110e1a268)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x12e25449883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12e8ac)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12c651278)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeadce252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x138840)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1408d0)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12589a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10ea1b)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x128649276)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f879) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c738c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x118e2a26c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x102dfe3fa)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x136e664ca)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5a034)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4581300)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13065927a)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xee5d53a8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11a804)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1398c2)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x123816)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10ce12422)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb9d6c236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x126645274)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11762726c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x101dfc260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x102145) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2b45582d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x111e1c268)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13d84a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x10114b) (leaf 0xecdd2254)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11ee36270)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x107607262)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13ae6e280)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c6786f)) (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1348b8)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf85e925a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11d88a)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a64d276)) (leaf 0x2023846f8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11ae2e26e)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e638c69873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe2dbe37a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfedf63ea)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc658523e)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2444688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x122e3e272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x109e0c416)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13d673282)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239454869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13a8c4)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11562326a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x10d197) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xffdf825e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758730c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x106a0b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619430)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023f478881)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12e82c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x12be50278)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3945a875)) (.fork (leaf 0x18624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11c63126e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x140850)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf5de4258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f87d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba15422815) (leaf 0x102dfe260)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x136e6627e)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b9370)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xee5d5254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb355f2bc)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x139842)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12266)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb956b236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2bf))) (.fork (.fork (leaf 0x10615d) (leaf 0x116e2626c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1308b0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x120890)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdf5b724c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b45588d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b434)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12de54278)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x106e06262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd159b244)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45582b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf7de825a)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11d80a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x129822)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x103e00260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcd593242)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe24e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x72064)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11f88e)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13e84c)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12b8a6)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1418d2)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12c828)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x102a03) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c124e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13683c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13225c4a889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1005f93f0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12689c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110e1a432)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c460881)) (.fork (leaf 0x13625449883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfadee25c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12ce52278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04406)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122894)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x110a1f)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x128e4a276)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc8250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13783e)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1035ff260)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121812)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12789e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12f82e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x130e5a27a)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb4561234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12163b272)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123896)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba56d236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394668c5)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762744c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1025fd260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63dc79873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x105145) (leaf 0xdfdb824c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c436)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x87)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x10314b) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f637270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10760740c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10fe18268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf8dea25a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13c848)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11b62f26e)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e638c59873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe35bf24e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x114e2226a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xff5f725e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2444688b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf0dda256)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13de74282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f42e2446990e2232222ac66f08a9119e45b81a708b111962e7894b0b8d118e2ac893d0ab5118635c86bb1191117e32b88bc88bb22cc29a893d0a6506f658d81bd1639062e45985330d22062c1f9445b8c8221543df41d983b222da0d0c1a1117111660ea88b688af0e2c487838c88ab1bcc3cb877e88a71bec0ff4427843a109a0efc8b70406077a227c1df116d095e12b825103f9113610583f30c921aca224c06f096a22e21dbc25d076d110e42c88b8887f084c2c584df09b110d642c88428863077c48281d8885f0c14180820888572214429881511351096004888b103221b444f44238bbe0fca210c6110c262322209c6af12aa1aca1fec84912c221121fcc7b10f6607fa1f9c6bd0d6e082a1f7c8b7087606b40ae81d487db120c35e869287d31e4c3cc88c887731cdc1dc43c78f121e0c46441a183421c541dcc73b04150ede12c81fc876712cc1d388b8876312d445880cd075b03d407b820887570aec15c81fc834322e438881a10e290ea6458834100d203121d3c8b1068201bc06242ad855e0ab40fe428d851a0a4c10443919a7a353214ec29d16fd0de614e8b7c86cb0a745bd4363853a2de21aac29d16ed037606e8a9286970374548434981ba2a3a1a3c0dd15190cf606e8a8a845f08bc5424337845e2a0a199c22f15010cbe1178a7e865308bc53e42418482299a192c24114c90c861208a62862f090453043158482297a187c27d141d0c2613e8a0c85db09f450542eb84fa2822174c13113d9093612689dc85b309344ed426384c6273a14cc2631399090e4df8299048626c216bc29913590b5645584b6825722b409541179152045a038c8a900e10b4e3bb895b0ef50b3e03f82cd86b2039a165c25507890b1e2b1892d0ac10ad615a81fc858b13cc2b042bf8aca139429d42bd9722195c5c9429d96e600045ba426f8ba2174c2ea85d70416092e36986d71191092610384fd0b8d009e073802701d9091603480668483296c1098a5c845f29e427f8a7a845729a44778a6a844f2a5454b814f829e146c45940dd950e085c544400b801628dc523400b853a037413e8a11048e280c13789f3049a278c117822b0482091412482270016352c6a489728017002c4c04227844e263a124c2491331091612289a6848309044db422b8456271a117c24b13a9037613e8247026209341318a23144a284c50a8a0f13fe28044fa89ef13ba273c06e8243045e26bc4d889ab133e04cc4ce40dd937e03744dc429d944e28d214cc299133608344ce4299845e267a13eca05042a281a123c13104de27c2098c27d0532091c121822f1382270c4dd89af136226ac4cf813113390a6613189d084fb09344ef426f84de098c12589d284df09344f042639392000c4e5424d93ae08444ec424b8456091c4e2422b848208ac4da4241848a09044d24245849209144cb42498492092c6a48d4712e1092e005897e8493089c4c642478456090c4d9422b848208ac4d14241848a09044ca4245848a091c6a38d4512dd091e005897c848b089c4c54243845608bc4d0422b848208ac4c942418482090c6a28d4312d9090e005897a8483089c4c4422f8456264411782411a8234fc4b44241801625da117c227130908ae115822f1a8635044b5422f801625e2115c987044f22b44c1400b915225d2004c0091252002a10fc009124e002a10ec009124a002a10dc0091246002a10cc009123a002a003c0091212002a002c00511b2001a10bc00511ae001a10ac00511aa001a001c00511a6001a000c00111a2000a109c001119e000a108c001119a000a106c0011196000a105c8af11562312104c8ad1152230a0ffc8ab115e23020fec8a9115a22fa0fdc00b114e00220f8c00b114a00220f4c00b114600220e9c00b114200220e8c89d0015073e44c800a839b21fc00541c9904a002a0e3c7a1001507063cf800a837f19a400341bb8cce001a0dcc665000d06a6331800683431984003419b8cbe001a0c8c659000d063e2888006831b143c003418b8a1a001a0bec50b000d05ee283800682f3141400341738a02001a0b7c4d1000d05b6267800682d7133400341698996001a0b3c4c9000d0586263800682b712a40014153894e000a0a3c4a5000504fe24f8006827b1274003413b8936001a09cc499000d04de24b8006826b1254003413388ea000a098c473000504be00384710009048e003846f00090476003846d0009046e003846b0009045600384690009043e00384670009043600184650001042e0018463000104260018461000103fe001845f00010366001845d0001034e0048459001502de0048457001502d6004845500150296004845300150286212800881230d94004408f849a0012046c24b0009022e123800481130914002408784860012042c2410009020e10e800080d70854004406584220022031c13d0009018609d800480bf04dc002405b826a001202cc10f0001015e085800080ab023c002405381120012028c0850009013e03280008097018c000404580c20002015c05f000100a602b8004804f0154002402580520002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29ba16bc22715350a6617585890b260b6414c82d70b7913b627688b486df0dbc45e87ab1175178667683dd19dd15066198c350a821782316c0010cee193c3164585916e053412044f38aca13ca244c8bd0822170a1f5c0010b0901e6108809500f2019a1eac21100fa019a0d8c1a703610afe15f88b284930804124439390ae1eb442142ed835206ec1768488852f0f5410d8393052e0faa321c2f7121e0be22d6c2fb11ca0bd22d5c8b50b5a24bc2d544958f661252049c21501250e161c288bc8b5316a445a45a78b4e22d229ec53d11650b7e16f88b88c630004316462f8436209a315c7c1117518a63eb88bc8c4f1f7c45e4623843a220a310c0050cd5187e3ea88bc8c3b1f7445e444b843e112a064c0c91161186638b88b88c2f1c4c45c44258f361092095c4ff0255088600082208983020445784c08c1f1c5445c44a38006128a109c2190f450446109811085bb0b7445c42e185c222e2171c2e311710b9e17388b886cf08641b342e585ca22e2289c2170a25183610880668187030c45840cd819a22c2062c0c51161031e06388b08197032c458460b841a00b2127c005049d0e1e1c388bc871f0e3c45e438d871a22f21c5c38b1179182610d83ea82ef05dc459405d8006017226cc21309b1181e3e288ba8a7314e445945338a6622ca29dc53b116514d629a88b28b4b1f1c45d44ab8b4a22d2242c7bd1175076e0ed88b683bb077445b4431886222da228c21109550026004845087330e4c1cc88c68643174c23242ed92b21a4a01ec03d090a22ca131c32104c6294c5258a4901fa22c2131c2ed1162289c51582631426027450a44d79866135c61a417582ea22ca302c25f04ca07f2058c0b1015a07f2301c77512b21dea300cac90ada2b2a22dc45b117517fe004843708a111ee1068671092211ea162c565058917f61e18915078116f62de89bc8b33166468845fb8b32343a176c2ed1481164e2c989e88b1316244fc45f9917219043c887108bef22d425988b50baa16a21f1c3e307aa231a2fac6410e310a565f1829517c917ce58d85d9163917c6619873d186917be34b8695101e22cc01e88b08bdb15d40cf820b000a08222f5cb59040e2d5a2f3cb291636241c58e45e397c61afc5f245e18e8e23222efc8b1018a23a406145dd80020a8c2c243dd903a0f7445e45c3847a0e3a2bdc36d07b60c2225ac3f30af6082a1c4c85310a22322184c3c312220eea17fc7390e6a2322174c4b504fb22c406688dd0191091e240868e840f081c45b4241916e079c26441d7916e079c0eb822f835e06b40fe422b89fa1562098c389117903c6106847a81bb13d42e985c881a303ac47280f081730c0c17f88c6801708ac2e180dd045e093453b824106120ba40058131048e09f452b8a59144e03445098a4913ca02e445840d193da28042ee8a13149203444fa45dd941e27f45068a21146228dc52142e985d228745138a2e8613289c1848a31148a002c52c45c3844e2a82115cab51566170c551822b1549170e1268a73066e0d2c192c227153d093619285c305da291412683091465170e52a82ed146e28fa176c24d144e28ba131c2431431093612182e9143d090e17685c30bba093413185bd048517762c989ea8b8716244fd45bd9372124c4dd45b196ca001c5b345a3973e00145d045a1975a19ec5d7459f98de0d74636459b917633944088ce28b3322ec68685251a15165e696821f1a5d0c3e69a80091a6d0c261748a21061e162412389fe85d30c242cb859305d1165e2c489fc8b27279445a89e7089222c2113c227116d0af65c982bd117a08fc5c84591916a215c2c7c4eb0b4916264fa808113ed161e42b85811091161611b825f044113ce279855e832322ec0cd81910f7915ee31d86968ac717542e983f28aa31b042a84557916a13ac45a88570c2a16aa2aac5ab1169154e27585aa8aa31b1c105454f916a21642d3439799860e5c662454d91761f0c4a887c48a97150c2f084608a8f1c3c45c45458b4622d22a1c5e30bce0fca14dc29f053608222a0cc33186a0c1c3a688b8856b0ac415a42cb87b20b2a043c2f1010e0bda29bc8b3029a0f440bb45278a6e22ca0a7c14f116d149643188b48a470f241e688c683ab22dc0d1815d088208040ea4521813e028c0fe451f86ee0dd40fe451d87960f3c463451b8da21b6c1054517917219043c386e710aa144638888b88a1f1efc45d450d99861fac662450b87720bcc284c7490e9e082a283c3c312260ef2282c8b70406050421845038f2a1e6c4644501846a0c3417941c39636070c58e44538dfa114a27dc67303fd00be01788b089f31bec339877689a30f6426844dd917a0f641e044d78e861d0410544d58fda1fc446444d3959e2b92268c23d0515133e1b483d90775133638c88b889970f6c1dd446990d211a2264c1d7116d131e3ec89550fb9131667b821b19f112de48081d6895f0804078430798660c1c61a44a98416129e31d8718894b189c07544a190d221c4230449f980e306a24ecc7b043231f224ccd170931126e32088ba88df11bc690449988de347a24bc7e50fc6232224ac51509f210fa244c1a903761a320d8c1b1116a174c2e744878c8a22ea23cc5670ac111de2b3856b119111d641083ba88e71ad449686b288e31a3c4ab868c88df346c10e8d1c88db13f43ea446b90ea)) (q (ReplayFast.packedGroup 6 0x207e45a85d3020d20765648571159520665c0848717050d1662e834518bd20560f581e5118d136e26d84d88ac304e42b047bd8d4e1bbc3548c550d5a0de43de47d18ba21f423f8c20b096a18ec3f6c92b0d291f7e27487e909091d5e2e987568fbb13ac459455383ce22cc0f6855311691f6e22480c4820f22d40f681e70aaa1394459410194962924080810704111f6626c81fe8faf05f42aa43e587ca00223eac20b0772192439947d18bae23223e7cc2b18811f3645b820302ae11623e3c3d90789119e10084668f8b0fcc10587c38c921ad23e0c5d50b4d04ee29a813b0a751efe49a85268f7b1afc64a87b3194e32ec66647b38dae167c2378665064a12641a54505916e079c2824771834e1e2449887708f57175410547a98a2a14640ff47a395f62c3a3d0c691129a1a4a3cfc4b108a11e761ed87788f3712cc38d47998baa12f42e54791800208ba3c7c50f02fa16923c5c47f01e11e2627885d30b991e060c7817b0b9912a6320813d8d1e04f434b41a1917206841dc84b309511dee45c864110c214423bcc15707750f860ab83e1077507de45b81e503ee076a3b8c4f103611dae45c84b308551da6255816b0aa91d9645d87190e6917e645c88610bf11d86274880309091d5e27a85cc8e5f08fc39782f0839b0734464474d828a132a3a3c3dd07b21aaa323c15d02be0ad2319c6330c8e18c23a2c35101360cc2263c4c711791d0e09281108e8322e42588861085722e4320842a8e7b082c1f9864b0d691cd645d85a50c0e18f4396c4e9041506a630381a90a1d1c963c2878b092d1c8e2b183f305ab13a42d3406f917201bc16a471d8f4e1ea40ff47198fce1fa4105471786de0da445d871590ae210a389c6370c5901be03788b08e2321d445e470f844608821b9c23b04410dc61b9837103f91c260c0818504111c1e05983510661149629288ba8e031e9445d4159806605643054345868a1e4445c46ff84ce09a40fe46f98f5a1ebc0ff46f78b0222d2377cc4118860c1c6138c09182510ae45c87870a21087e3c5821f0c2610aa372c8b1019a238406346df917a107409383848cc701b40644661993e32d21b2cc8f18c60d9232fcc39189919766078c288cb7303c611465997d22ffa32bc2bd17a519465df8bd28b632efc5ec45a18b621682326cb21166d19165908b3c8bdb0ab458545eb95ee2c2a2d1caf71621095e12b8ae4813f027c560459b95522b022ccc09f1575165e5548aba8973111c3318c3a888f0d543308c2486ab0d5432f8c1086ab0ccc32e8c0086670bac2f58bea85d70af42d18bd4857b0af4175833306aa2e2215ec2bd17810bae19e82eb0cb62d3a19ec33d0cb22ce219ec3290cae2c8a194c2ad0ca22c32156c2ad0c9a2be2156c2570c8a2b9a12bc245067a2b42122c09f06522af2113c21100260ab4122409f862a089c555402d801e0034106804904ae00b2033c211013e01a40d2806686c315c40cb85ec85af184c10f878f102a217c44d420f912a12e208cc20f023101ce1b08072845b111c1164243848628ec16b859b14a10c5612183150b2e28f2262c4c50b3116f62de85988ccf131433346d78b7a199a369ccc119a51b4665f8cd28d8f330466846bf997e3342359cc9719591ab664b8caa8d5331642c446a79862311a352cc2f188d1a8e6188c448d4330bc622469f980e307234ecbdf17e91a6e5f08bf48d1b2f845fb468786c62f2a14ecb4305391a165a2829c8d072c645964681962e2cb233fcb19165d19f65768b028017002c56e466b80162b6a121c66b0486286a335ca1714590c3e692830e8697348c18743379a4a34a2192cd231a5109361268ac485b30934561400b849a002c563426385b22ab2126c66b064a0d2c19b8263049a29d2335c2d9156119a616c8aae861f349c187446f9a3211ba2cccd090b31199e68385988bf734142fd46659a0617ea262cce1098916f666f84c48b3f336c2de459399ae164a2c4cc6b0b110de66348378893b319c24e859f18e9127624e8c828cc73084330cc0d0cbf2ff432ecbe70bd72f442d1c2bd17790d8e5c7836286932e341a4434797160d1a2d0cb8706650af61aa85a10b462e1415e8b948b47168c5d145a18b422ec214ecb5505390cbe5a9832e862f2d4418b45b1969a0baa1aac65b06aa16c45a585eb16b516c62d88b688cb72cd432ccb1f0caf2c24328caf50c9b2b8c322cacd067b2ae4194c227154d0c5652782d6844f166c113833d065229b45268314844f089c54c459b9472165e50b8a28853326ac14c439193520a62187c391061e165c699430f861e34ea1c8c3910b36165c698459b861e34e2262c4c519ea166c67544c5898a33fa2dec5bd19e6166c67445bd898a33f22c9c59319e2166c6734593898a33ea2c4c5890b3e31e22c4c49d190d0de61bc859f18ed0de624e8c8486cb0d942cf8c7286cb1274640436386c60d9415e8b9c86cb168c5d543638b422ee21a4c34906c60af45cd43638b462ea21a4c5a1176d0d1e1a38349057a2e621a4c5a3174d0d1e2d08bb486670ccc1a382bd172d0d1e2d18ba4866716845d9429d853a0ccc2f58b62866716c45b8432f86f20cbc2f58b60865f16c45b7431786ca0c5c2f58b5e862f16c45b642eb86c60bac2f58b5c85d716c45b542d985b20d241318a7106650b661138a9c85af0b5c1a3832f062e) (q (ReplayFast.packedGroup 6 0x23ac0614545916a1514255498d916a1854275854511890d4e1a98330931702ac05781fc813b027445848a18d521ab20a1c097028622824c4c2451266134c0c48ab6930f30f44c2c92918a212723fcc7f9198922262b4888893070f6c45e4981831a082a482c8bb1932328c65e86d30dae11bc46a84990cca24142cf491797c6245c5f2465f8cbe0d9227dc67509f51f0e3cb87c292ff172c49d85c89287080407648db91b622c22a2c9430a89243e58385f3161e2c9218ac8bd07b60e2c4878742838722c45138314837b070c0de88c681130e14044838c92fb22ec273850e92f722d42e985a892f31bd425f845092ef057c006825d006625b24bac0f901f60e641d645e79656179c5838b0e92e722d442c84b30a8913e63c386e711de13e40ff497183ba23ac22c496f8e321872474c6e711d10dce1b5837292db07f4290860a92d70e74463447b8a3211ea4b4c0ab0c19067645981e702ed06660cc819d118d183603d860c92bf025404b81fc9217249c65342e392160b8a3f5c8bd07b60e123a1c8bd07b60e321cfc39f0fd622f20aac1550e85257643b884c921b08fc2d648e185ee243417a42e791720b9c47082e088931124458417591660f440ba495b9006000c104495986ba0bc2329c003061a08220bac03b02e9044642c84aa80c322f408f811100c204c2318c6530c61229e45d81ff0df2229a388c45310990b7e3c6878705bd0496092871092af081c2e649558f4a21cc4264149823e052408844ed89da22ea4a9c94d004e021c10449518bc62fb20dcc697027a06e4105494d81ea01dc0764949916e11040538896928f0a84053834f115525165648acb032e067c104494180fe0bc249fc17500be05da49cc0f901f6231a46ec2a304761c3a3dec08f04111ece222843b1085052e0a58174862b22b418a42dd91720b7448c82de8bc31e341ae831b0efd166610b820a853322ec2f08cbd0da624143d9425791b22adc4588299144e166426988cf04ad0d162f0834511ba2fcc6028bed0f7924de2f087b28b7b17842de46a9868a1aa21b2c8dd068a0d922c9c5e10b2512761a2849c8cd3236433445a19032168215ec8d91032235c15e8bd8868f20641a3434990320d22343c8190d0d0b6646c82d884c72364131409f91ae236404f424d91b209321aac8d7103223641aa8c2285d7236440c88d705d5195e46b88d91032195a2f6c8d911ae17b2194c8d911ae0ca2223c8d710322364223433391ae236440c833317fd24d646b88d90b310cf646c88d7067924ce46c88d704ad091646c88d704890c5646c88d70629090e46c88d704850ab646c88d7055a2c4233ec00b0cf91b5e2f086d6898b178426246678bc2199a2cfc5e10b3d1ace46e86b28d5b23743564379868a0de22c4c34518b61622494c8dd1925249e46e8c94924b22c407b80350199248e11d82f0923b05740af81fc8bd30f0447d83c48bcb17a42f2820a81d70d6407680eb00f601240fe445f9166079c0a68174847f08fc22f48db8196236c06446178c9e18d2307c617129a183a447c8750a7b21544474527916614f449b85268893112445a491b90ea13f42e648819172302c183888092131e9438c8606920b3334667850d196232e2481ccc310063312480c8b7040202640ed48f991ae2364122860109a523d61e8814d11e30ef448f83be852322dc0f3814d089d0a3e1478291118d23be33a88e98f0e1dda472c3d1028a0f02471c29517ae2eec5e148d388de199424c88d48b8f171c4a185c48ce319b433881fe8b07160c45a466b8fd60e8445e46399176215431c850e8017236433588e3156e237c469800a91c70b6400548df83122a8a46ecc8906de322a46cca69117613b453548d7853222c21a2c34511612356695830e91a7098c1264825916e0264101882491a322c405181e700620312467c6011549233645e823d11970f641c248c583da0e442554547917212cc3a7854691870b0c16080c49007200c400820a918322d42ea85a902c2172a45fc33f0686231a282c8b7013214123b0c761117522be11a83010b5922b652580fd1491066e0cd861c91570ce419848a78c6e143a452c153026607fa054c0a9014e1dda451c049114300c4305489f8f1a0ce43be47359176082c39a863d03761a5a16ac8b50ba60b5244ec8b50ba613a42aa47e18caa1f82408c8111175226e459880f09d6117211cc2390441066e0cd861e913317642d44897916e079c0a681d8912b159427882c68fe30fcc3f847bd9806306461587bc91270fcc105863d0d2d223e3d28844911b21d43ab47ed8fda1a5a357c3dd0d5d0afe459856509ca0afc495853c9113159410545db9636176c58e4887916a175425985a8910722d430885d10b55220660987dd984e30f22d4c8b50b4e24d42d44243944e090a1c8c1e70fba22d214cc391007a0a6243fcbc317ad21b66618803198900a606480290189062656481891595219e6198313186921966518cb88a9f22d445c816b0966153a2b0c325069508ae11584fd0ac1218e56485751595217e5798afa90bb0d44429c0ef010e0eb2284c20303b105be6198509186905ae0b7816b0c1d213e45a84e50c22155241fc4cd02da144231ac6350c6120d60d181a503f920ae0fc81d8905322ec32088110279209e35789530d61209645b81e702820762411c92d0899) (ReplayFast.packedGroup 6 0xd9615489eb13fa1df41b2881911ae236425c8c4c920b1f5c482434585521f5c1a2425793d627f412b48f993fa27ac47c49378fae24da32cc2a90cb10af64fe89eb0efa0af234fc2a90d3d127e154849e813f27ac04f4355855227ac4fe877d06a9195e4f589fd0cad17b64f589fd0bd90ca64f589fd0651111e15489fd13d61df4223493593d624d219ec9eb13fa0cf2499c9eb13fa24ca121c9eb0485134e4fe84d2855b27f44f582ac8cfb27f433e400b93fa002c5768b0488df1f5c23744998fae1262505c2a9180528264fe8aea8f5727f4574454b85523012211c54b0846118201fc03f0c150cce2e987aa85d727f415489eb05d6196448b833291a71f5c33388d2940f0e7c10a8802940b13fc46647eb883a1faa501c4e3114528062f586458c8a0c5a4d6c84712ca26b21abc23b05e900261ab800893ff19044f249998dce266248bc917179d1f5e3eb88bd1a2621f468a47d79a26107c68a45e7962a179a0c7c18f0fad27f656f858315c127ee45b84410b091d663b38759099919e64858cba8cef19dc33c81fe93f30f1c26649f791761f9c2d2464d916e08044c581da80fb19342d0406780fa0a9c03343d583fa14841d583d493eb196c32f49f38c961ac2473c2f911ce0bea4f8c201029a079c04c843b03c127be1008099052109164f58a37115a09124f6c811077d070e0e189eb9426027450a49b795fa2c3c4db49e98c2a2f6a4f3c5210b09279645c87870999278e1e883be93af01dc4eb414b916600c40a54599861a1d242cc49e1807a00ec34a49df916203dc4e34941883a25024eec30500ee190a4edc07f1231276618b8b2516750a6e5f1829b17c9275e189864287f710041fd84c893ab0a8c0fe49d3854a274248cc2f112320bca4e8c42f115e0bdc03b8208893b1df424e88d91032235c25c8c52862f1df418b45a18efa1682197c77d065d1a163be8684853b1df414e42eb8efa0baa32bc77d0cad0cce3be8332939f08f423949cd91720824217822505c916662cc82088d5f0f6435740fd813203f40764221846608824e5c2f705ea0d7411f86b4889722f411e848900b60e12203c4070895272603f8942938f22c401a86e4938b18ac0d4818f0415014e17d805305e1270e208841f10912706209848f0e7926fe42c86e1108910d63738434937b22cc01d845e91ab304c61686a711421afc36b846f11aa1264332859f199a32ec485895d18821bbc4abc5f1183d217e59485e70be6217a3d0c04d01a11c160ec84b712ad1c0e1f984b509061e820b6c16d0e0a1c0c0dc439f873e19ac10444ef891e13ba2f2c5e5116926ee408854c93730f440a683bc8d972f8c3658be4936f2c9c57885ea936b326465149b3902212124adc66b12b5260609d89810a75258e33c84910d5518a645e861f12c618a22b0c77d195e22f42d18b2516760c5c5e18bd717da300c6098c27187a26143b88cbb0da617ac32685a10ca2196432d865f194a32e4667859f098a11bc2b084990bf6164c6648ccb0a1a326c33045678f8e23dc26744ab916a12c42c684aa8abb123c2b4855c87d3159c2b583e892b70e7c4ad4109917a04241ec88cb80b60e3a3ecc3d1029a141a084c8cb1179036606c81090a2a138427b87d88fd722f409487ea9363162c2c681fe8a372f8c28d8be4935f13942e985650a2526b646e884091ff079c459886113191df65a481f5168d09363be824d0dd62afa126c24d15ad1bae5648acb11fe2ada154cbfb17f20aa437588b8935722d442b84aa8fb31be43ec49a9917613ac32089a7890a26964b1850e93470f741dd49a187ba0f6430e47c786d21f1a0a8c1510cd9267e45883410076177a006c95f001918ae45d862b129e181a4b8c081047e1cc41ac82f09253061c0c188c6924f22d442c85810b512426552859b11662b4c56a8189156e165a25bc8b7096e0762233c467116d241e43a85810eae1eac2e648ed987a30fc2f88c1f0cb5237615486e711711a0e373868283bb22dc26488ed03b91a0e42a87228cff1a0c33f8b1b163a2c4c4838b06914722ec42b850e909722d442b876883a3069c48041cd83a20732391c8431296212a36cc44509911ace5f186d917c91ab639188b48d531aa435945898b121aca1a3c5890d590c5e18b834685b30b6456b477d849a2b62359c9270d651dc64938ca886c7127461c8c5286930d2440c836317991cbe1a48bc88c2b0d245e3449d893a24a21bccc5706f107d630a81f511611856459861511690e4637f877c86e304541b84239802a08e20f6c909117505262c187708227044c0a440df83ce07b41c8853a8047037c01180d70dc919b604b88a28c2f19b430b453583ce07b41c885348e27107c39742278f4e1c4a0acc25d02b1003600682268287011c0a146c584b20dac46e429b8d8a0a6c365859888f7120423d496b998633141cb896a915325c445b415586da0552307c60f117112ee2bf84ad09761142114c487115208a2038c44900e1166e334859a8cc7198c458499d888a211a03ac07501d9266e10382010b8d03a607788ed01d1266642c8846932f0dac1b681fc932b1904430871a93270da445e477d8cf61e1c3be453d8dc221cc29e499190e60ff24aecc5506f10dc64ae88ba84730dc411c498f90b221124aec71909d218aa277c5690abd136e27784da91d716044ae40c38196)))) (q (q (ReplayFast.packedGroup 6 0xd2434e854b0d4225742c488af115a22cc0f38ab7144e095c2f5807d0ca219642a189850ee232ec369874f0cbe0d545648acb0ae2065c35b89e10a1d0cf659988b50be621845788b07154a098c55b8abf0c8230242ca876b144e070c2cb87ab15f6243c50b85e3179e2a94131824d15fe2c4c5948b330b321cbc5ed8bf110fa002c34083490d3a127c45988b703ce19bc62488ad03ba02640d781ad112e0edc1038bbb17862f5c5178c13185a1a9c2d28c1f0dde309c4ae8589146e0cf2099c023116a22cc337891f10c21e1c32089050b2a1d043b58641077a05f423886f9107204cc47445df84f609e42ef450188921a7c06680d50a011cde33787870f2e052438ec0a306cb1cec3cd40a387e6028c3e2433d956e2a9445984b9067a17ac4c2807d0ee2194465d86590da60d943a745a58e6e05241f9820b0147123c41340238046247c48283bc804722cc45888b703ce24143208373014620443378787145207740d781ad045e008c4b6450f813222bc1d685f882fb20441e885a50a1e05f40dc44e383fe1c74271850e94432f5c03e8bc483c308bc0f381e0942b168c3f340ef913a0b540fa84490bbd025604a80ee869724fc1044325864a0d2a365c8bd09fa1b2a498c5cf12621e22509c2430b2d28265ed89e597e221f23a7cca51972333c2cf84c5064a1d3c1a548ed91da304a4bbcbdb17e2152c3508bd710fa28bc6158a3492b722d457885f314411d3e24c85931996326433043658cb60d943a7865e925f0a9405c82f6920b10ec45b45f9819a031c37284490bf103be03d80ee8d9722f443d86550c511a7e49f83b08b43272c2d04619985a31022cac78713ca0d864978618853f326450389cb185631044ae890b1976241436989850dae30f419b8c27061e305433286590b3e2f943658ccd053e1f5a00ac3611591004e661895b19890036009801500190366086859501b11a16008800f12ed0d263428348853b0a741a446878d0a1a1a237c29d0d0d0cde2378336864b11bc192454b8a961a7a4e5c54b183121f62a58c1685b30b64504424d849a2822197cb41065d1eae56a87aa883f107c43e88bc87ab20d41ea416b82d622e2470c8e1139504fe09f88b88c7718ec45c44e789ce22ca4f8ca1511711fae0d389f089371fac45e447187a2204424d847083a3074445b488186de11141e14371823a0dc2135c67b04d51e2e04b8a1289b7145426d445788ae22f2089c36d0225045e27681168a87150c440448b89161e2a3cfc4bf0f3d28e626985a294231b4c52047dd8fba0de2505c9df085d242648487aa940f2fbc505443d887a2842476cbc314711f9e2f98b24862305a438d409181220c423c1c0810c851d3e40e886302dd1d266618cc51206281c4ef876a85770d6415d463b8c761d244f2472d8cb223b2307c7830f2a1dfa09fc4b30e9e183a09bc13f026e156a051c8b7115210c4051822e855326d41544627917a1f9c32586268a9b1cb42a64a4780560312522c771197528461a782531421290e26982a89483333449b4a3f847e246251ec8b70a4209024a8c951141528ee45b80a7048128e65eb8a2e861730cc61a830b06230c444634a359882304c4ae8c270b12261c14c4599967e0cba1cfccc3073e3312189c3130b31248e20881fd0756248a519cad30f5528c6100844e8c1b194c32f45619932307c61586a7114222ec60986ef184e257464c85611216330c662886d120a0e84329898685770aec30642f380ee0c4c179436186c22b2a11cc3ab047207f2517cbed141528b601d819c862f2c9418b4a2b8b2e134a514c03d00761a3a0cccc33186a26d4188830b0331183603d82f0862f2f5c59d8317178513d627a87e909d2174c28940b181621832512c4d315f91b5626985ea8d672f8c5f286b30daa23222fdcc33186a219c2cc44998bf61262511cbc517ad16663a78598944317ac03e4a1f930a2f0c61e8bd7143b309c50dcbed1416304a2b8cac91596251410a8570868b307c589885f167e0cbc30a8b0f164a1a6c5ed8b3b17e20c5c2a58bc30d3e2f5c1a24a19984e261a50bcb3b062d1ef62698afd161d014e17d80530f79234e11b82f08b4330ac35386ef1142257435f890b197633342cf88d2867b2a944598c3d11da219c1868659128a194419e85a0815b02b403d80e6942b190442a883e8faf330c5038cc489cf1594273853886e70ae41b94543982a309c47687d718790566023809702b1108e2a1842292b308fc4ac477d8efa07f2509c03300592846159833b014e0cc2507c35d1285283632b82eb0cb20a545dd49fd8ca219620b5c8b5096605ac2d4457d8afa15fc0ff458f916a21842c749f79636176458e406588b20194264436586ca111c60f85f10cbd02ce10080b308b118be159833b0e89136627b84d889ab135431749eb916a2184275854493132adc4c449c18b0222d24c4c935131126d64338209061b30cc1868c349313134c46784b88ca730cc61a88670ca605ba46cc8bb0c7e27da2b8c5710aea082a46bc8bd0e32189c263864b09ea082a46ac4f5098d00fe42c88b4805f00bc01f482b8cae196240cc3f31381078e45b81e310551f5e1838c088d8717542e987d10d86082a3bec3ab07d5199633284988ac31f5c46a42998fae1dc44da829885531f5c1548560897327f44f58988893b0aa44fe89eb0939) (q (ReplayFast.packedGroup 6 0x19bc51b88ad05a6095c513864110aa178c5528263156e2afc0e185970f562c1c1268b011626217c005867f0b320d2434e809d1166079c6248c1f116a2bc42f98afb121e285c3978bdb17e2152c64c813f178a2f5c51789cb0b4230ac2b08cc50e921a9460487b510c604f44508307068228a432b829f050101ae30e819b0f02082a029c02300a622ec45e89c1111d014e45988b700d6014c47a88b104f622cc1e888b703ce26f404c858500ae0ea41db405380d6014c66a88b100460f6460f830716662eec5528ab70386165c68080cc827f2c1c4ad40cd8bc62f3c5528263049a002c55b8abf0f562c0433f846f0d3a2c1c589885f0b3218545ed8bf10a961a8462488b515e217cc57d890f142e2f0c5eb8a2f139630ac620895d0b120a644c285430cb2194403e85eb115a28dc12b405380a622c2048c235049d014e45d806b05420ce402983a50e89014e01188b3116e05344e0888f07b201ac48f8cd5166634041de88b515e2307c18385e3179e2eec5838aa504c6093400585f30d0211bc34e8aff16262ca42cc861517b62fc42a586a1064632c419c80a71166079c1508ab7157e070c2cb87ab15f6243c50b8bc317ae28bc4e58c2b1882014c4568a3704ad014e2f5807d0ca219642a183790b1232644858cbb0da624dc6668cc3198a0df41bd83a100a60bec168802880d722cc45b806b11ea0244458406b80d622c2048c27b04f222cc1e888b703ce26f404c858500ae0edc01580c480d72eec1ec85e319aa2ccc5e780231a022a941318ab7157e2c1c126800b1166065c40888bb19322154320813f116622ec3208855079e204445b81e707ae0f4c4a480a70f0e19bc28b89ff1452112406280cd06360c74035809101aa190a09fcc490f0e19bc4ff89f1055205f40e185db103a1e942cb8681146622d42378b01027d065e45988b7177633540a68b33123e008c5528263156e2afc1de8337117622cc45b814d014e22d442c89c11292081c48f837303ce19043c38327063e0c8c28b89ff0ed611243ed802913c2065c1f943379892070c2cb87ab007e22d41ec85e3179e340460f8aa504c609340058b010cfe11bc34e8b071626217c2cc861511662bc42f98c09093e2f6c5f8887d18561a945838afb121e285c5e18bd712ee28bc619830d18261bbc31d8571184e25742698589053217ac03e89850ca21cb20cfc07b0c8504fe34e85f3160e2c4c5948599181232c460f8615033e30cc433830d027e25142698afd00260d120cfcbdb17e221f4615849f19621a8445089771786285c4db8c4109a625745648acb10c6242c0cf8cbb0fae2842187c337061d0e0e20a83ab08050d4e13383528047008c45d43818aea156a1b9c67b07790d4e45b822f14750cf649c85f8862317cc32242c9865e0d22066c44901990aa641f81b9099902c613380b10dfd008e01188b1120a20944594227987a0de204dc09b06a507ce3978bda835730fc1bc4023916622c401181f280f306ac03c41f38fd622da0e7c1f3080d065e27886bd0ac60c4c3c185ce82db19bc3c387970e3a035e27885d31261008e01188b511622414459816d116e053451d81af035a1bfc4a480a703ce0dcc06b81d682db22f427e88b7029a28ec0d781ad0dfe25243c3866f044d04ce28f877c8047008c45a88b10f0e04cc33783dd0d960a9445988b703ce053445e84fd10c21904482809903ba225c2c1820702da244c0cb416d839e0b22099cb330046312445a85f310c22bc458388b1154a098c55b8abf0f0e19041ee8905181216543bd876b0386165c3d58afb121e285c3658c1f02da22cc489813282db178c5528263049a2bfc5898b29166616643978bcf17b62fc443e800b0d020d2434d849f18561a9c3378ab7157e070c2cb87ab15f6112445988b703ce053466a88bd0f0e1904456809903ba225c49281af035a05b41d283b717762f0c5eb8a2f0dde25742c482a9042e20744da8a4285530fcc4f08a37127e095c15442c9840e160c45e84fd10ea11ac44683f70c5202044ac8818839f12cc2ea81ce844f081c0d785830132079c0a688610c82089c06b851e844f0ef44dc88110fbe04f434b84b50ac612cc0e7c3110b9d065e45b81e7029a19b404c81dd03ae06bc0d683750ef905b604c81e7029a218432080d70a3e0ef44dc88110fbe05b206bc0310c16035c2fc4133916e079c0a6866d013207740eb81af035a0dd43be402387ba22d41ec88b3120a22c40cb813307020e0c1eb83d310c219040e78023074a0b220e7c787116a1dec22488610ed61d043208595116622c445b81e707b224140cb8133044e0e041c1866f123e0f740ee80990b0606b444b8925040e1cdc23883a5039e0d74280803113c20eac35e833c88e321841b983bd03ae204410684e286ab020448c42c9916e079c0ee8099112e078c1038737054a16b405c82c9080d0cf618985ac839f081c27e88b50efe206427485d30fd222743c48513039e1f4c43588790ade11842394197829a22da099ccb107b2312445883dd120a04cc66a833d116622dc0f38b330cde178c5e788b50be621845788b07154a098c55b8abf0f0e19040ee8099035e06b444b83b7040e2eec39b8411054a070c2cb87ab15f6243c50b8bc317ae28bc51b8c1f0bc62a94131824d15fe2c4c59485990c2a2f6c5f889cb18561bbc183800b0d02) (ReplayFast.packedGroup 6 0x269c45d48f7888223d2424c21f08c107be1a889c8820702e421781ef0206271a251c56909451fde5898b288aef1fdc3fe88c88ae713c44d7453795922b2c2b98577119106161b783bc807322cc0c280390a6d0a3643a858685170a34145470f846e1c3a20ac41f082a2122313c8bd0f4a189a479c3d911e51d96091811b0eca204428348f384c20eea170c44905c11b8e1ee87f88737203c242417992ea0e541cd893882e705cc0bc45cd829e0eea287c94f0d2105e60bc855489b31ea426c44dd8e3a1b8a244c36f0f4a13721f1c8bd07b20da424441678b9a059c2e243e1890217b216ec74f0a1d02fe30283e0817702fc05d82dc81a718141dd40b7845e100a004c0d3016e0f8c0044053834e22d4578805291cb081c0ec48cb90220f741e147998f320fca44cc8110a0d225e01886e491232c1c2f98a009087104415288ae81a30a9442140418082034243cc80f0d9921ae1ad85fe90bf1b9c2ef485b8ada0b1a41fc8dd0542223c45c48218f0e0a7a338c23f139d123645880c9019600f429a40f188fa123407846358ce218d2366c6cd11751f7e4c2830718791e9e2c188a88f3f1e9445d4743854222aa377c09d089d1bb611e835905f91b8e1ed836907851b7e1b683ba8d8722c41d686c30411197e45e823d0dbd19360e187428c6323e425c88b28c3b0da445e861d06ee0ffc1ba871d13ce22da30ec8b30a8622d2073c4930402039a16cc2d9159209341318aa5154623f456542ff85fe22e2188c311116906860d088b888b3116445b459f9266197a2c7c9330ddd0e8e2c788ba86871e9c31841cf8686073a196c6e30f3d0ae63ef88ba855f27fc45c4079855e01e2049c06d0125015615c80548657081c30e41518b3e22e2010c6ed0745007613281508033007400c8622803f008400f862283ab112442c85811131031601e80c4816309a413388b7106a0c8c1958327065a075403f80b10c9a250c05e88b08b2b165445c481988c2204e28184128ff30eec47b83c48fcf22ec3d288570ec9132e1be8843117a0dbc265474393121d0a3e9c96510811ec648e83ba871722f41c788f30715059645888b300761b2a09dc8b3116a13ac2c081f50aae04ec199416382ca058c062466381ea198a22cc201106a11623cdc06912d10c7645983d106391e0e45d84eb10ae06a23bec57b06d607f2303c857108901e603480788b1f13ac42b860685e3252c2df8554802f163c45a4011802e00441d5841505e11d3e40988ba8e9b20441de474986ea0ddc1ff8a3c8e872adc4598aa30c0228aa3a0c605099d1cee46583848e730f4c1eb89388c6318dc31847378b06069c1fe472d8b0221d41fe40ed81f60d340764629917a206c314471d887622da377c65f142d158645c87871176215440789ff13e21582374cc3f13091b4e10d80b880c7018c1d64111822222d2367c95f03fa011c06846cb916224fc36546cd89d6228a365c3ad0dc918b61fc81ff08a618b2361c06d11b5169630285a4801b01ec006460b90ae1bcc4aa42ff85fe27e21f5c3db11c9063e3b4818f04150bde45a886109561be2171c66f0e0509be30586cd04dd01561ba83ea80a3015402882f685c322e417182e08d6f2bec58a885e8d4f22f440d86ca860b22c440a86e481270c1403b80f501251a7e21d899c8d1f0dbc4e1465f838619a455f8a3315fa0ab43f388b4893722f411d836b0935196611d89408caf1d3445e431186520c42322ca37115a24d2127cbbb049d18ee45c86e90e8118be45a84b113d5188e4a286011165187604080e68483160c12042e7885e0b9a30bc8b510ae169a1dcc6bb102e1ac21c4c3890771150e2a188ba8c171f44367826e8bdb203c14f45df90aa1be4421405b80c6016c0bf4097812e182a2edc49f0d4105160a2870902fd16960a881fc8b1f12c42c745a18fa216ba2cfc6dd10b61ce44ff456f8ad214e22b0c64110aa0a7c0dc84810df225f22a1c8610a85116e40784eb08b5150e45d880f135114f642c837c89c322ec40784e10f5e116a289c8bd02521d0a123c675048d0d9636e83648a1f26944d943b98c4623221b0c4fb037106860d083b906c1112e45e84110895140607d836689c733542cf44b5824205fa238c7f91985103e45e8411119900262078008880f05144f14331869e0cc21d2caf115f6285445a43a38f62185a1bec84712ce210a03ac0f500e90cbe592832e86f31854504433783860cda01fc03f07b60de2122c8b1144e09121a9c26906a50de61bc86e700450dee5f8854a86f300fc37388bd10ea22cc45b88b50b0221644ce882511610dce03e85f311690d1645a85ed0be601f219bc59b14650c7651688b2863720441e8829f8c821a3a14cc6410d3108ae45e87a5045501ae2e2806b0b9909ee04c8896807f1b9c01f424f979e178c4fe40cd8b0a06b40d780cc845722f443a84fd08d6246c115806b82ce01aa0cdc6c10d85065e12d862e82db0114178413f8892177a066c3b71371014e57d890e807f00fc0298023117622f44e0853c807f22c401180cd00a621dc4e0803f108d033645d882100a60f6444889c110aa22cc45b8099112e081c320816d1169014e0298023116e04fc06688b0827f22f443a803f133a160445a40cd819a160445a40cd91760f645e78053116e11045998445075e1e1c66a83a30046340444786831962))) (q (ReplayFast.packedGroup 6 0x1f2410547358f1e1cd24d6c49f0d4526a631f88010909257e49c80ca8efb0f6c0ac877d06111e6643d895f0f311d3e3a783c09027149444e45798af2204a4d3c8110785269603489cc8d9f05e4367441b895607fa1efc3df083517fe20b85fe81e70d6402680f2859b01ec166499390220b8a1bccbbb179e178c1bc48d980f62462171c78705c51a6624186bd0d31073e1e781ce8a9b289c1a242239176218446c87190a9904ce111813292fb11c43ff88c891bb0fcc4f9820a8d632f3c0f9897c8827104c358835d147d034646e80d0856f0acc15b872292a32f145eb89509313178c415498585420d444e843a5963a0e9458d4983821e045428d497d8bc627924bbc48f112525d645c8c0b060e27d2315c62b0352063a3e4c63d0f9125be51c891e92cf19446094909957e24224afc87b0ead05ce0b9876904150cbe2f9832e928f28bc378470f83e61c3a294cbc30a5104e65128a38826b04e409a85328a531bbc294433584b60cd438348ed93b223b22c9c2310232045a24cc49919aa164a097c115023a04bc4a348e38dce2132387c9e511c61c3a206c40d0812231a4adc0cf15e61ada334cbc30cd125662a8847287370e6c45d47a184061e824aac1af1239251640788a68b632f142d8462d868a093a086c10d0c6e22ea086c0ff02160434316446d90ea11b2129c8bd10ea094a49bc2a713a923ee1b787a513060c22284c8b701321422306c8b7089e23ec0ed441b88361832182c8b11272026418247ff99861ffc66249178386244c55247ab847a10741ac89da8f372adc3cd452993ca1c3c48b8bd6804f01fc01342cf80920b3a088c52902211bae0fa84c8869f0d741a7877e873313ac45d404181ee0102047c08f0731070e0e18a330f561bac2cb491f916a17cc4ec491580fa188c36a49099466237c12148fd8daa237c2cd438b917a0f641c5405f863a017c0ba42bb882208f415d48e786b208f448c43998732023428048d383ea120444d487d86ba1e5c11b42cd809a0b320cdc19b066521e632087870d2d1bd63cb86f50e651dd63cb86f50ee921ae3cb8944907f07d447247f786ba0d44301414587b60512025c04b148d090e1218a330f561bac509479b8e8a2afc3d58913154a284a19bc8b31546180419b472f89b228943008aa4854719f41514103820622c204fc745013d1c3e5f9887c8de32fcc4e5454b97e6152a12bc72f04ad1bbe3978bdc8c2b185412b46698c2a2f7216cc2d915fd18d616c8b0080170b64005424d849a2bfa318c24d160117ae126800a8b4718c42d1459b8c6217aa26cc63115f9070e0e1859a8663070c33442438486166a17cc81107ba0f1216ec8e705f107ee2208647066107a616e88ba83a707a40e981fb08c219bc3f640a58afa1362004c0a50011167e08686348623167c1884353922a0d4a0ccc51f033110fe28a843e8c53098448f42538c5222f204dc253013505060a088b686270a8418946638cc622c2306c20510d516b6159883e8aff21e445d45118b061bba21cc2a70f3509ee13d88b68187030c458402f815e09740af802e865b15fc19643a5822a1442156ca37115a0ab21a1c6730de20d0a0cbc439032d0b263d2872c854719fc1d2429d83ce16b20cac2c9038619a41268b33032a0a742cc8669049a18045788aff0d6e28cc51382a2897324dc599860d16020a742cc8af10d6d0e96469829c859328dc4568aa504c6093412189090c1a22cc51384b9074a1c3c1644745848619a2158c2b10e891c3e5808afd0bcd033e58385f30fed01b607a806d019d1a4e126860d80162c0433f42a3946e22b404f428d85461c3a0ccc36f132e22f414688ba832b002c33f8af115fd064e0cc8193032a0c2a2acc3dd07b61562277c66b0c190dce1948372894f206c27742df8d261a4424382de86270ce447e401b9172085c00d820b0626129a4a7c4610a061ad24a5c01d0441101e1ed840685cf22e415282e6844b22cc11283d1069525261ee83d90d69251e45d88570f4a1f9c105894f06e1251633780a28aeb0dbc184401995922b2c00c85750fad250e4b788bc92831e3c15444df883e104442244af81320eb425744d983fe137c26c47b188761ec249dc5810dce223a314c4fd0c51100e38e8369080519465178a07122e194204dc33b013508861ac82208e7b0fcc209881b091e1cf249bc24d038619a2499c4ff09fa103e4c9840e926322f44cb88cc923f11044a3455d8aba24ec27748f783ea076a2f2c325088a0c3a27bc25b11ed10fe27b843e8a2304bc2f24419916a1604178884486bf08041ec835f083217fa011c8b90046121c288465786de22ec3d286568b8b22dc2208824828305040ef45ad829a12da17cc2f90b5a020420f85c492272adc300890491a71adc2cc489195e21ada326c64d0bd50fd61fa89188d37280c45d468d8caa206c4b144d3854a07f4117879a84af1a3434d891717b508de20889d284672a944598a37048624244488233031209142694233946e090c4848891116222b412b422183fa0eac469401186b201fc11b8010811708cc110808b0b59165e0e18596921f0f441e040f381ea01dc079450f8a1e17ba029c8b71666014c50b4085810a022c17d4905957e28ca448c8b515e20e9450b8891034e2cc247ec0b10e89105642b841d117a1e9420a43f5883e23741fa89ac91f3) (q (ReplayFast.packedGroup 6 0x89c48549c18622228450d89170a6519965e787c51446245418886648fd31fa42b94665914219924dec1f300fa26f2485c3470a6719e44858532937b288c2ffc307183e251c4ba895d0b12286c2ff4967979e07cc484495191fa0af243ec8a10d8d199635f8664904f25744b34625904e1892363c6bf12ea1996332895d10fa17922ffcc27130e25a416785a28a671cbc2ff85328c4b254436344258c4a10924dcc7950b02140c3e8861b1235168e52286d10cca168c187499d92ba309c4ce49b7930e25a24d4c589143e25a24cec98712cf16244b446c78d8e259a4b4ca450da2199419285a38b46138c64c886490fb21f42d149678cca1cbc4db46e995e21ba445a49579932198243ec6790e5d1df661385bd130e0c94432887c8dd3261c3be86e88ccf090c333492185b2199a486c6350ccd090e12186348e8b1d1431a402380461fe209cc139123d1a363cb868c815f080405749098bc61a8247ecbcf14461d1a2f3c5b112cd152e2f389570a951ba660f86e90cb617cc28047c5979e1f1243eccc909311d1e2f1894687f3178c2a84311860e179a15ec97512b9042e1888373178a0af207fc0ff02160fe2121c33104861cea3a2c79b0e8a2422262cccf0989138e66784e28bff33342ff472f999a138a377cca519711a965e286ee8ccb335433245bd99aa16f21bdc37b0d49152e2a586a4893f127c35246a186f61a82351c54b0d41179e2a586a289b313642f346f1944a179a328c6510de11b263288c148aa328bc60a40c5818a22c2280ca0d0c9d10ce2a8850086cf24841b3400988660022355c8fd0c990ab61568a37115a13622a8c09f0e5d10be1a4877085470a8c3b84009840a00221dec5510d921f42030c8bd0d8a0a94208836912d2247418483bd07ba0edc217811300c2117411f880d100e140c3a3457d8afa2622228c34d00ee004a1a6c411072e0d344b5442f882221f411b842f06b22434355444788a207fa1b1c447060e0d8a4c5c15f02ba1b1449b883512d2247226dc9b109b5181e2c086068bef21642c085f6877f15742b9820a84ff21dc2c08840813f027c39d402d84aa0f641ac891d0dbe0efc4c581fd009200b413f84d0932709541e8814d11ea12243d948d9926e2742304c99713862362145c359009a09541454395872a1822147c38708160a3a415cb070be620aa3ccc61b0f31264642b86f907f91d060a6874082db013c0b649838f4a2642498c265126218124bacc1f060e1f3a4b2c20703f202e416e493180b224c2423cc1f12e9210642388408fa71bcc43b82cf0fa61c2242ac8bd07b217a2423c965108d17d645c88550be91ace27e89830d66186c48343e789b22c3a0cfc2a7033d0b2642b82c8870f22f411e83e7070d0d56190841f06a925be3b787630e791cd61b488ca827b04f439a450192de18044fb8aa50a01262625e85d512fd1026202840908051f7660f83070fb9254628688ba922f24544ae47df8cba1f7a48ac3070c31235645e87e911a90d361a6892e91db28dc2cd48e391da309a167c445116d0b3661385e3143502ae10180ab059902be05782ce91bf093433f47cd80fa16c23bec8670ef91f264ec8528845722f440d822a8f8b254460947c3903613f423146df82ba1b7a3bec30d0c450cd6150844106691de665289a88c9f2f3c4c443f9917a193c45e83f9117a206c0e94381891e0e0239dc331122d1c6637d83928e131bcc43b899c8bef21dc2fb46e18f4a15d21abc1fd126e0d5a2fbc6e1108d15e616c80ce8aeb21642c0887511c5150624784128a67168c2f245058b7e16a21bac8bd02420e8422b436786ea0ddc28288b685070a0c1b345058a42075a256c4ad0b5114062ba89d889bb221c171421b8616086c2a042438486070a082c39f020a25aa25ac19b0f850f9645b843b0a0a22cc1f28543116e026410183e50a0a22cc45e885902ae1f342188581035e07d42fb881f0efa264c26e43e5916e080c04c83ef08761f340d783ff017e0f9445d88b7013210ec3e6820302ae160c21881f50a0a22cc2758557109617442eb87a510ae22cc275821f101e19bc2b184b5090604d42bc8532896b1c643e4833287cb22ec45e83db116e026421d87cd07fe0fdc2008157040606bc2c1843103d60fbc45c85051166155c2ec84b5115e01041f2809304121cec090823b0d9e0c5225ac8b7040602640ab843103ea1414459843b0f9a160c2c884490aae174c275884b10ae0f6c1f883ff080206bc3cb84dd0efa1de4408867b0ac60b7c241844d125a07d440f87690f890f961ad83e48633302c45c89870dd230cc61a88670cb60c6448a824e850f1c2425a8208850b0a1c14285008487237c482409f8486237c04f49b78b460c92413cca3104d1dc65e785e30d391c2e385870d0fd912762238c3f09390d8e61e83628cc3198466546c78ee21b1a4d4c7711979242e48586c6904f242c65e46d7985a310a352cc2b0d491a066158c428bd717ac340400b80161a0233ec67d0d0119fe2f5867e8ccf002c33f46659a021b5a2ffcd010ccd168e68086648b3f11242284413904e104a236c3d70bfd07c64d488ba816702cc45b41d388da22f205ac1f103a5002605a80088853042c2cf41cf8852073a2bac4d90b450a360a7857484a30944146470f8e1e1ac226cc1c309b126ce44387f0813f027c51949af8e32) (ReplayFast.packedGroup 6 0x19bc44581f5131a155c22e844904de00f4241848106662644002863d04221a5c05f878d00b2032c0bf80630629016e020804d117a0f6c04c820302ae1604079823d0286142422280ab051622ec090805b02b2215c34783868157055c0a18509088a010445e858102aa0dbc38b843f08a60834055899682ab010445e87ab0c520f946588017181622b459985e315e2055402088bd02ae050c284842d0132080c306835908da03cc02683db13be1e8446c828701f203ec205851d12520a5c4634159917a0f6c090805b062905562f98b071546098c513824d066e033c2cc8c1f060e2eec13185eb08de18542ed8c490f46276433485ff0b6223b403e4047977617cc6248b07060e307c13185eb08de093406785990c2a011c2ed887c8287080c45e804106b211b411e809901e601341ed815703d607940a1825505161344090805b051d050e02088bd0f56079c551826315e2093406788df166616641a481f50be618a46248b070132080c07983e50b020c1c60f8cb1002e302c5dd86150bb62bc445d8c9909d6212c45080130a660cdc4ae87a30f9225d2023c52906ea2762020c041008e0f944598581104a04a63e988ba813f0c5c4e040978b0221dc37987d311f6181a023c04707ca16040208157012e01040fa81e7011222ea04bc5090fa622ea044c8770b022624337879710ae227444d886b0906208a020c8bd002e02641018041116620941488437085a00e4044849b083a20d40a183b5112d02260208aa504c62c1c2f985eb116617141838c1f179e32c400b8c0b07ca2ccc5dd85e3038611bc34e863112b6176c2cc8af103bd00e645981e70132055c02f834102b205d436280390076015c03681fd126e2692020c041008f01fc45e812909360f942c083db0132080c0ab80470cde01fc45e812907be160404c81f503ce07ac45d8857118a226c0928449007a12041b786f90f5e114c18a815302f2032c507889e808f14243068445106a011c0bf856d117613ac407871901120ed438b809702861bf401e809e811322f420e812907b6055c18a808900b612ba04fc7a90a7101060d184411962005c0aa81c5117632641f28af10682065462485f3160e0c1c60f8bcf002e302c04c8203115a2ccc19885e3049a1a7451b8041019e176c2cc88a1071a00ec036839f0a6625744ba86b113b2027c3d1438d946e2bc46248bcf1546070c1228a270cc61e8c48f86ab073e07cc358837d80fa19920e2c017034611041f28cb1181622b459981c4813f289c04f41c5983e0c1c2f18bcf177617cc58383310bd611bc34e85db18922bc412680cf0b3227a42ff887f13b21e8c51b8a27013d05562208c490be62c1c1f288bd0b020c1c60f8bcf1962302c59981f503ce0714551843915e2098c33e824d019e166421785db03be056436281fd02aa13b445d8c9910ae154c42588a10bb2024c009853312ba25d438789d906eb070c3d141df98922f3c5dd85e3038627a43d183170bfd068e2c081570a1220940fa81a306de22ec42b81248347055c04c88250a1207d445e858107b61e7418483c30cf6204445d84eb10ae23142a9889b113a1da4224803d0906224c199878d0d120014065839b06ea0eb2092c8bb09d6226c40784830c55005e00b83e5059222ea00bc125002e166c0ab850907ca1bdc45e83db1166216443b89bf13320dbc440830910220f0200bc12511660f9442c86e70b020e342c088590dce1a7c1f28859117a1b9c222872306de10b421b83db0132107c00b823d071e05e43d040178f0e0f9442c86e7088a1c8c4188441024a2a8c13183370d2618c4459809902ae0b4c45d83930f5e005c1f286e7088a216445e8723083e0dbc2168437144e080c4568b33146e13642cc842f06fa068c0d2851309361b3a00bc1df03ea23142a98017114a174433b87a90a6a183c403880d08d10e3626e812511660e340ab85090b02216441688bb118a1c342bf438d8f0e055c28481f5117a0f942c083db024a22cc42c86e70e2e132c184867b07191376422836f09b9166e2228441139513760ab8509117a16041ed885906120f0c40883c1903e13721c6c8bb09c20e4c00b83e103fd0df604c820307ca216437384450e461ebc22088310726010451b81c5179e31241838c1f144e32c44568b33160e17cc438886907ce27640f9896705ae0d04331839f15e232642cd88a100fa254429942d789d60b4c33782d70c82183c2f680b5114a10842d0412587ca2164373809903ce20942e28581088a10dc21687b30d3e0df41b78871071a04943c383e50dce19bc307885905a622ec270839309d617b432082d70a62229405a85a0871b1e1c1e04125917a0f6c20f815900761b141d486e503fa05e4092838c87830f943738859104a055c04c81e70b021ecc222837d06de1a7c20f85c504060a444e688bb144e0cc421b842d112e2c1c2f985eb154a070c318895b13be23645998599085e2f3c1838c1f117a0f6c6588c49115a28dc1f389d903e6259c64c88a107822ccc4568a27154a28dc1f389d9048a02640f389df0b8a3124412844504060f9433d877f06ba25341cf853312ba25d447e807d15e21aaa1e0c90f07822eec40885e30cde21fc25489470fae1b1a44bc8bd03ce0264289849b106a05e444b48d9917a233400e83590242016446c49cd888a272e3c384549217))))) (q (q (q (ReplayFast.packedGroup 6 0x18040b884bf144e25fc32285d90f7a2764334852916662eec6248093002627042d8807d15e21b520b8c0990ad2120c40784eb059e13ec0ff87a9091614d429f85390eb618440a6827b0d22092c2838205043a0f3c1e581710679027e5e783790cde0fb44f48a270f6e191466287bd013d0c5e2d7874b08410c563c384a90eda0cb427d42e79176203c4b0885701b202ec05588770b02222c44284eb041618f40c8848505da1fd40df8481114e12fc4bf87330f261f4205dc8b90c760abc3c3864106c102ae59985f3160e22ec4078005156e02ec6588315015615a42418003117a203c167883906d210442bf845b0746121c04c866f057e0fc4173866b07e6123c34887530ce21abc1c740ab946e1e6c3a2895b0b3202ac1718c0a81572eec0028ab7001611bc30a8a370f3622b41838c1f0a36180462485db144e19143de8af113b219340554315917602ec65883071776001455b85f3160e002c599846f01b2215c4b0880f09d6312410589030c7a3264451848510720bb40df8481114e1cec121895b0b3218541898c0b0242276457887a286271e1c258871a8177215c40784eb059e0b243d289af090615a4185845b1146121c02a82bd01320afa02ac2c900aa0a9443a84fd0f4a160404c835902820afc0d781ad07e20fdc1ff822f01a6181402483dd12da187c05d8971094a11aa185c66f07e61cf43a98690857f203c2758585113614e40a786ea857b0f641b481af035a034c3a0814f0a710a5e105863d0322121440181bb07c611ca029c9d900a6161404b428f90c21e1c320836485172ccc2cc8af10af10a1e04c824c84f3026414e424d8402069c23388f7029e0afa124c5e30399088643f8651049e0c4436480eb922e001a05ec5e3128d02be2c08859110d004605780990402074400883ef01d602f41ea42038baa24cc0a681e70b0a23942c181af035a173c0b386050102107c3368220837306e42ca41df8c3611e20e6cc1f128e0dec003895d12ea1a046048a1c838b001427e809911ca1f0c3ab8167091e1fc20d1c66f0e7a0b8c1f9879510121c2c3e88926827b19bc3cb813c831717cc583800b04c62414318895b0d0e166430a86a3000e25743e78651144e0d120c3c5d3103e1c120c1cc491172302c55b87450f361adc2cc83790bc62eec5e788b30c022a8c509813910fe286c48a895d054627a418888a10c4a1f7c1278a2706e5060660f8307143105fe578813882eb175425e898904921e9a0abc0810a8104f64c484fd1036195439e813d0fc105060af815d09a504f623987f30f32118204bc79b156e22cc551860114261ef2028c263120a2bc43d1402984ba096404c88350521001e4508532800b0f9400288b902ae22ec0038441005223ec16488bd09ee116c459402991760f9401482c91179013e340890a80530f6c00288b91176190400380a708820f942c0885902ae1b9c28b87870c761dac22481591166079c4fd817f009e0dbc1b6871700c604f43b9876313da0c8c193831f0722236c3ed80c50052011428786bd0c86137c028808700360822027c3db0882055c2fe879d06360c7c062400791760f942c08005117221640ab86e7059222f400380970306111434f8717083e013c45d800511720f94164815710b2160427586e703061ecc3d788bd088a1c5c1ed81410cf61d3c45c88590c7619d445341419176001445c83e50b0213ac44188590dce060c34f87b30f5e111438c8186809f22cc18e81e700760fac0c081750cf60264101814100ae0edc03d804b009e17844a9418992ba168a0c3c4eb11721b9c42c85170c821e1c15788e90736203c10f88a50efe0a640e086bb0399060e0ab800711760f9416488bd0af60f6c184836b0306055c00388bb000a22e447d845a830722cc0f3803b080e28f41db82790095001e45d83e5059222f41ed8cb1000a22e43738c4915e2160442c8c0916662eec28b86410f0e18ec3b582af08920cc412688df08de32640ac88b3154a079c0c481c30d6e166430a8183088a10dc21687d30f661a7c38c885f183e1ebc43888690cea23bc054877f114a0914492835d0382208418d8695040604e44a68805101614a400988c9093e001c450853312ba1f3c0c989b50bf60c2c36d83948307001445d863b02b22094459417f8cf613ec4f686570d35056645c86e709c213ec2b0415592ba219c4db414593b204820a1c6f304fd048660f85db0a5221f2079c465083e281205fc7670ede1c52055c6690f9a17fa047c5e31816287418c405b9166203c0c584831125011e5e7892105b231241838c1f1776178c198846f0d3a24142ed86b711421664023404d8dce14f2023c53306f20af2020c58110b20f02002c00507ca0b2445d403990ae260a00bc441062500161f28005116620942c080170fa622ea00bc005116620942228581117a010400e801706b208f445d885700720dbc304403982ae22cc04c8203052222f41ed804d104a03cc65885c50f5600e464c8359085a10dc02d840b011e2a946058b3307ca0dfc6618af1008d023e0bf8315028a060c0c388bf011d016e0f3809913be2362002c157000a0f9402d8097117500161f2805b0de600141b7806311750016020805b000a22ea031c8770c0d001640783e510ae13ac10f86f3009a22f41ed80990406055c43b85810fa609fc4548509104a) (q (ReplayFast.packedGroup 6 0x6b40d7899b0ba209bc12f80d30dc626840e981370e4a125c395871f042502f61678011116605340f380bd0ace099412f822f03b902f600888b3029a0b3c3a480111166053416781e703ba0044459814d059e22f441c88bb10ae1d9444c850d195e001449982a5060e307c64c8bbb156e17cc583800b166611bc417888b110a2a9462481ad046619bc0d783f70c0a034c57886e313420b640e987e5019e08fc35985990c2a19a435088a10d7e02f445e87870952088c04c8202817b302c294897512ba19e439785bd064a12646648865130e309c2f3807d0b2e0a2436a82fb060215c2055c7970cde0d0c346887b0afa1cf2029c79b1666014a023cb07156e2a8c2a6403984160ccc256401191760b3c0088039008e258405e80ab0bc62f3c5dd8b33000a2adc39d890d08de1a7431a8011025e32c445d8121193200e44368601059e312441c8a37115a026414e8af115461adc1228a270b3204e41b989e9044102f60378062815700440978cb11176048464c8b3310ae00e4436880f09d6001430082cf1776312455b8a37115a0264037879b0e8a0a7457884b915461adc5098a270b3204e41b986150cd216c405e80eb18161e1c32084e108b6091c453836f042202aa075c5b10bce0c4407540ab917a0f6420e865f015502d640781070169045640786f9020f1ea424084e6816b136c0ff406f8fd60a1a023c03911760044436880f09d6001455b88851116215c0978121196201bc023812f0f5622f2023c66f008e302c3c3864109c2116c43c8485016a20dc1f088a70d72108c3fe84b1084216ba023cb33193218045788046815722f41ec805501a61d8448e84870bb901be42b811d022a203c27582cf107220ec4e2810703a100e600888bb101e0b3c2e984f110ae160440f803910ee035c2e48207097e09ec04c870503b6053c0af84e709021be40528791132100e645d88570022160406c888b110a25842b984eb00de2eec0028ab700220e94583800b166611bc45d856509ea32c44368601059e3124055858110ae222c08e85730ffa13c42e984eb105e172430b884f028e19bc42484c10e1600e426140ab993228dc3cd874512b6166430a80ab013222b442b8581103e2ccc002856509ea32c445e84f110da0e9411e835902b205340c388e506a9056655b87450f36256c2cc8307183e2c1c3008bbb1546025c51389d9068a19a42d8818a81572f3c2f189e9039a21fc4ec87bd144e1912037c8b90c760abc3c3864109f61fb40e388830aed015645e83d90b8500e6107806e804f079c0a6858511ca0522008c0050c0222ec1678bbb18922adc02a896110ae2ccc008810f115a1dac055828f09ae302c01c8cb119320264100829d02e22bc455182d91242098c513846f1226165c35b81390b32095c29489ad114228dc1b985e7122a257429989690fae1f7c0138359049d00e642b82cf0f4a21cc1a187370132080414e817111ee00e444d8481136102ae4b088bb10ae00443b5888b110a01541678005015622f4658809904021eac14e8171179e0562055cc9912c222ec42b80110ed60c1c60f88ad166601540028601059e2eec6248ab70a86302c51b809904022bc40b8879b0e8a0a7435b8183154616643d58a27195e02aa0b8c4eb059e20ec0d388f7109505662f18bbb16662adc1988913121a11bc34e86350cde215c3b58307183e203c275860118922a8c2cb86f10b3227a43508af1027221fc2ff8c0b0f0e19042598879016a1c6c0e384230e9610844b9401180aa0b3c00880990539004616788bb00aa00442b48483101e13ac44d853903ea053c04c84b6827b0f640694011917604840088857101e13ac105863d0f060644242882d0f5e06fc1768481114e12fc37a41218c760562008c01100aa0b3c09080990539048645d85690906015440784eb059e226c29c81f5029e026425b4011827a00446588c991176215c4b08055101e13ac1678bbb1892082c481863d0f0612140df82ed09021be41898c0b02422a8c04c829c82432ccc0028ab70cce11bc121873b060e18042cb86f10b3218540bf8120827b015445d880f059e20e40d38783041622242418099057d004645d885700aa203c27581ed09060c2c16482cf002102ae599866708de18542ed8a37055a22b448f8af10a520dcc3e785e71339027e241856e80ab160402a809f10ee262204fc961000a22ec06c809f0eda12ec27d409f97762adc2f98b0700162ccc23784eb10ae160451382430e76256c2cc86150baa154c3b588ad021e222c40786011892326404f882f12fe058430b409f859232c451b864501321ef44ec809f18161e1c32088790966265424281c9038e0c5a04fc669060e307c51385db02421f5c2f189df0bfe2a8c1a285b080ab2eec0028ab70be62c1c0058b3308de22ec06c858110ae222c4428961101e1804624851b017602ac43b82e71932027c45d880f12c2215c06c80bb01560b9c2b484830b02222c44284eb059e20e42bf845b090e05c441c88770b0222ec4458885101e13ac167813d01320afc15e805482e322f404c82bf07e2100415e886b0cde0fcc40b869105be1e1422487d10c2d027e164806319621eb451b879b0e8a256c2cc8615062a302c04f88bb101e0c546058bbb000a2adc2f98b0700162ccc2378a370e8a1e6c4ad85990c2a018c1b782c91962) (ReplayFast.packedGroup 6 0x28a4461401d801e160404788bd047a0d6445d80b519322eec0028ab70be62c1c0058b3308de28dc3a2879b12b6166430a8011003a026445680831962079c1838c49144e277c32280bb06b222f411e86e713321c5c20f88cd021224644e882c3126e0b0402c80c901aa183205dc39f0156302c0a2409586b2026445e8581073e004c07b80430baa129404a80e9132e0204079897e816b01dc1fa89dc81570f9c46787bc810700140088581011e22f405585e317762adc2f98b0700162bc416c80cf0d0e2f3c34e8099115a073c21d8cb1029a079c1838c1f001e3124599808304f6078c4f482050d4232644508a3700a621fc4a3897512ba19e436880b5184e261c43284e3098a0c3c24c8cc9198633141a681790742038c4e38236816b178c5788551049e01f4513864c815702641b481cf054a10ec0a68933003a0d6411e85670012141c12f83cb12ca0782047c08f059222ea047c011001e160421d81e7029a0264472846b010213f443a8167123622340e782a503ba06b40d783f71176215c3d2884d129619bc40d84250ac61cf408384130ea2202c4bb4083800a2adc1454011800a2adc551826311661804482863512b62ccc2cc8bbb0be62c1c45d8a270b2e1ef44ec866910ae203c27580111962002c34386150b020c1c60f800f18922bc436a807d0b621944351897512ba162464c86790da228dc45682eb0d92309c4c3886509c61314187849919921984661886d108e07c433787870952221c105404597762f3c2f180aa80231604459800f092a21d445d84eb101e215c3d2884d0dfa1bec22980b50f52120429c8569135e17544bf81610c2d003e00888b3001e0b3c04c829c801f004445988bb059e053402288b910c2003c14786dd010622e443086dd051e0534167808f029a0b3c2c0882f0239023e0a38811011e05341678507003a0d9a047c86b0e6a1a9a041c0630b0221dc1b787af023a02ec44c8158801f22ec0088005156e17cc583800b154a098c5dd8c49011e21b440e89050c6a256c343816d0022023c45d80451172190443088b3029a0b3c069817102fa204410b88b9116605340f382cf06d223c404189a7007e08a4118822d023209b4135800f022e052a0bec12f117905c6430864110721e3a0b6c2c919622ccc2cc85970c2a1ef44ec8669193209242d8807d15e21b520acc8cb10d5051e45c86410f0e218433782a881a7034c44c836f06d20dc445e40d385721d841f1408f983e22ec02288b90c821e1c4308c09002222cc0a68005156e17cc583800b03ce0b3c5dd8c4901a622ec02288b90c821e1c4308011116605340f382cf0cde026436c8961107227c430e81ad035e0abc15483f30106269c0fe817d13c2023c01f40d3859225844f88cb11666146c237873b0486256c2cc861501a622ec16488bd0b02258445c8861002222cc0a681e7059e0f6411e801d06b2077405e8811113222044cb84df02d9034e5e783790cde0fcc24f82a913c2204449f865315e21f3c3d1895d13b226a205ec8b90f0e27c4320886101761ebc34d408f829608a449f8592808b0044459814d000a2adc2f98b070016079c55288bb059e2eec624808f0592258442b8581117a32c4599846f008a2f3c2f1866f0386165c34e863512b616644f480bd10ee26240318797023a21ac1f9836f07ba24b44658c990786113443c83cf10c602640f1827b040a302c3de837913b221fc4e0801312d60cfc33140bd91760014008808f059201141678aa5156e2ccc0e1863512b616642f18bbb0be62c1c005846f179e1a7460f89e9060e1a8451b88ad1962312457887a313b221fc4a3897512ba16244b48987184e1544127807d144e1932041c9a70e9a020c01f4045811e22ec16488bd12c20044459814d03ce0b3c1ec80bd00c60dbc44083bb07960f3c04c81dd03c609ec10288bd0172034c49882a7008a1bb2069c0b906b20bbc2058939117e231c14180e8817b22ec04782c9117a08f42c0885712c2004445980bd06de0db41b584df06b2169403d8918817b0b3c00888b3029a22ec04782c9117a0f641dd8507079e0f2c0f3809903ba078c13d8359040a02e40cf8931081622fc14288c6815721fc0e6408f802222cc0a681e711760b3c442888b10ae160441c882f0e9202f433780d3023a023c05589890f2e0fcc435847307ba04da047c2cf002222cc0e78885111622ec42b882f017a0a940f3814d1072034c20881071962178c5e78bbb1666001455b8aa5038618d44ad859913d217cc5838af10f46276443f894712ea002c237869d060e307c3508c4912ba16242cb8581193219e4368809903c609ec42188e5040a023c10a85d50c46172c36a808100fa0d34127872f0d921df2047c84301322eec5e78aa503862bc43d189d910fe307c33788b3039e05340f38c4907e6114439785bd064a12646648865011e1e1c320887913c220443654137847e1044398838509fe171c04c88e4823b13c404c8186820f19bc2c0814d03ce13f440d809903c609ec47281870e0a08144cd81670bae09bc040873d11c21b4c4dc40d38cde160445e88d509fa131c04c87e30fca23944dc81670e7902f616780111166053441788391176222c44281e7017a034c2b3826504be08bc0ee40d38b0200144c4814d0e9222640f388bd09fa1f9c04c81dd003a09ec472870503ae))) (q (ReplayFast.packedGroup 6 0x1d41678099001e006c4598005117a21d403a883901fe160416780991172216444388bb010f22f440d88d70aba123c0a787a90f8620fc317401b829a1d2400d408595e2307c5e78c0906e61f1461386d70dd2062203ac8b9117a1b8445d406f8132003c2c08575009a0dbc00d406b8b060a42024c0490d0900360d7800c80bb1f2c4a740458f6e0bfa021c0f9043500de01b8293008603dc02e84a510b5010660f8c09059a1a02012c141004900c6290843b03a2119c47f815f08920f52012c78b09a5008e11789550f15006e21d80cc802305ac619830d02de17ec00d881f12f600dc1d8400f802222e400780250dce22ec31d80230ce619d44d885de8047003c00888b90046009445d863b00f222cc0f3814d006222f4020823d0dce1e1c0548777069e0a744e4820106be10b428881790e2e0e2a020c00f002222e40118025117618ec03c88b303ce00140a6803119622eec5998ab7144e199c2378243154a165c28b84490dce3264035878718922f3c2f1866f0d3a02a43bf8a3706ba22b4100892509b201d4578839f0b3210cc4f48044806301342c584f904021442012c023087600c400888b910b21b9c2c0843b0046069c00888b90f0e003c33780990efe0d74100807f120201bc07380fd008205ac1f98025136500c613c88b2804b24ac2514023802222e4011800f0b020134658899910d221c437388590e462eec5998005156e17cc583800b08de01ac3c38c491176326403c863b0bea145c38c87af154a13e427d88a5144e28dc122877f053e1cec12188ad015607043da880b12b6276466285370b3219a41a286150b620922011c011004601e4459402380d6024c45e8411002222e430e86e708761e1c00781e7029a0b4c337809d0efe16141fd88e506ba06b40d780850822160445c861d10b2085c2788789064220cc040815b1246021c3898853041a00c42148025014a0ec4011408580f222ec05e86410bea145c4f88811134e275c22483f3007e24942f780850695024e007801111721b8445d406b802222e4007806a811f22cc24185690f7e020a03cc121117500460088079001e160430588ba80f301e40a681e70126004404c82010fd60a742278583025101e6049807917762ccc0028ab71546098c4598601120a24342378635146e284c37885990c2a2bc409c86690402026445688bb10ae13ac4078a2706e6023c2c1858b0b1a183446988a6811f2eec2d886511176203c27588571932087c65880110de6003c62488410e2a21bc33789cb08aa302c3c280eb12fa330c662861110021edc1f6818e80f3080404c88b3043e0044379800f0876069c03c806f03a2119c47b814f123a000445d885709d6203c04780df0a6a020c4d888c51096049410587af0c7a229424286030ff60fa2049c581002221dc4c488bd0de6003c38b88bb10ae050c34f80990126079c0a68585004e19bc0d681af027a21ac3cb83f307ba04dc2394093800a004400788bb02862c1c379885711d61eb404c85f310ee160434f8a3700a62eec5998ab70e8a1e6c4ad85990cd2002c2378615115a326445e8c491166011c2d886510622228404987a9013e203c275809910ae160443b8989029e24f43d4811d097e054c2c8898d0a561bac0ec82bd13361524435409f8cde1dd2049c5b1144e22cc40784eb0c022a8c51b858110ee26242f98b071962312404189030d7e2bc417586c9122a257433c872f0b7a0c3c24c8cc910ca1f7c0358c0a8107027c45940479166180451b88ad008d01ae3cb866f0f0e1b743bf4011917601ac16480110fd601ac459801108761e9442b880f09d623e431b8495001e023c43a8082811f203c28c84810a6a0742041c9b10e2101ae45d8307183e01ac2f18bcf177600441988005156e090c33f8b3308de1a7451b879b15e21adc2cc89e90d42020c007808f0402026414888ad03ce32c462481b30126038c1838c1f0bc62eec1988ab7048619fc237869d146e1e6c57886b70b3227a435088ad0cde31242758a270c8a10cc43f85ff18161e1c34185ed07c20322071caa50b2e038c5788a270865038e43f894712ea25744ef839f1932001a064c53105ed023e45d8307183e01ac2f18bcf17760cc40028ab7048619fc55185971166244c30086f10d0e1a740078cb10106289c156832f13d21a8451b8581101e13ac456821f0cde178c5dd8c491666163c43f85ff181621e444184a11331020e00887eb002222ec0d3843b00d6003c4598099040201bc47b889b0906120421d81a7040223dc03f88bb101e13ac45e821f054a107420185250cde160406c854510961554453845302a60a5c10585d70ba21fdc0c8850301ce0ee2035c0110f5622f200fc8d106ad00760a681e710ea026427e843b08621614472870513360fdc035856302ad0046041800f117600742f18bcf1776001455b85f3160e002c12180cf0d0e1a7404c808f196222f400881e7060e307c6248b330b3227a4350801f181617fc43f89d9146e1e6c57887a2817728dc3cd8ab70c8a02aa00fc307183e178c5e78bbb156e17cc583800b0486033c343869d0b3227a435085810e32215c456866f18921e1c32086e7133210d43bf860f083e21c443487af146e289c4ef835d05ae1e6c49a80ab154a276443f894712ea25742c485a3130e309c2a8824f068a007c29b89d11016) (q (ReplayFast.packedGroup 6 0x23d412e8af10f4627640f98c99006203bc10386e713d616a4443852d0a5e267c46180c707520b1c16880db01aa265c2db85b90c860c243cb802b0fa900c6552845f0062284c2f184ed0b4e175400a80130daa28840e6403f823e115a015c3dd0ab900a62eb85d10f86123c105819b0c961ad43ca89b908ee135200dc43b029a1d243ec401986de1e9416588bc80132224105817b058d000645c800f0132000401f88b90032003c00080990dce216445d80090402006c45e802b0052146428a8036807f22cc04e804a806f13ac45c88590c762512015c06b132500a645c86e70c7600a422d87ad0229006e2a188b8801322ec27580050c0222e400c85f1001e000414a8ab7146e1d1445686e710b230245998195160e033c2f9858110ee166401b801910ee16044c488b90dce216434f88bb001e000412a8099003600242a188b8801322f41ec84cf0f8e1b7c0a78811079a22f41b483d909d6026445c800506b224cc20783e30012112c095817903e204b44448073058e14ec06f820704fa23dc4a6802b00e100de30380430bee2a8c04b88851116276464c8257144e0d1435289e5135a22e44478cb10be230246248af11106042c50d861912ba001c66287ff08e2011200cc00f000222e400c80551666000400c88bb006e0d6403f803e80ab22cc025c8bb00871b9c42c85810592264c45e403f89d622e437388590b02036449d8887117a08f420e863b101e0abc3c384fb007e04bc42b880f0c82116c3b0836f00a900fe45383f30a1611f414c40378b0222e43738859006e1a7c4348871083e1ecc0078195000a2adc51b8745019e16642f98b07127622f44c9809713b2095c5518a13193208f465884eb0c020d6402488ad18922bc444186d5144e01f408586a50492331423880950f6e0f1c17984cc806f003c0ca8005156e28dc3a280cf0b3217cc58388b910b21b9c2c0893b117a264c04b89d904ae2a8c5098c991962180460f8049052a22b46048c4915e21b54513807d02161a944a3854b143609244508c27012a1b5c0aa40198002003c00280991172216421d801b116622ec27580190a8622f200cc93308760d64024825501320f643e3823d06d20aec20886df0b9a1ec449182390756022c01b8077090e08240f481088003026445c800f0002006445981e700760f4404e845f117600c414e82cf139500c6459814d07a21b9c42c85810bee018c38486d9030a220402b83b7007e09cc025402989d622e440787870c82020c0d04019917200042c088bb09d6220c014888b003100a64e588b880331e5c45c86e710b20544157866f10921c8423940118ef21bbc36884e30b7a17944ab8498800301d40028ab7146e1d143cd8099115a22e43738c091666003c6248c1f0086080403f8af101da1adc151859900322ccc0028ab7146e1d143cd804315e21adc2cc82a3183e01d46048601000222ec513864502721ac424f8011085a10dc275809911721b9c42c800f0b02220c34f88710b7e0bc449385530c260ba407a80f9020a086c0424011983e2ccc02188bb0002026414e8aa3000a28dc3cd8ab70e8a2bc435b82a3181216643008a1302721ac424f8099115a22e43738859001e31242c0893b1962289c1b987c5184e1b5c40787870cde19044ae858912d2261c34c8010803322cc55281e700760f440a6829d0fd60a445098177059e10dc2168583032601bc01487170bb632c448783d3037a00c435887cf12ba16242d18987184e1f1403e8a2719621fac45d8af1115a28dc0028ab70652006464c800680632bc451384328003010c03f8099040203b403a88b91176216421d82010132069c47b84eb09560da41f7846702be0e0c1d581f7029e01fc20e800f0b02036401885ab0002096411d86590b7616d40ff82f506b6124405085230ab20f12021cc1f000a2adc51b8745013222b445c86e718122ccc007819518922c1c06785f30b0216643b880431166079c01d83d1029a05dc04e88bb111e32c404982cf086e10b40c98a270bb602ec4ec86b10f9e25742c485a3130e309c3e2807d15e21932049c8b9001e026402188b3013a160437388bb111e32c41e8803b08be05340f38177000a2adc51b8aa5032a2ccc3a280cf0b321dc42f98b07183e01d43cd8859181231242c288f515e2015c1db87a300562764358849f09da22b445c86e7156e289c0b1827d01261e3407a854f0029027621d801a808701d4599809d008622ea042c8b9127632c462487cf12ba32640034043917224ec65884eb000a18040078195156e28dc3a280cf0b321dc42c085f3160e307c3cd8099115a1b9c42c8c0918922bc444187a3144e276432286ab0d6201f424f87c5184e1b5c4ae8589013e0b3c21b842d0d3e02142d188711546261c0f3803b0bf2087c021409f944e22b451b80931546079c47a813f0855027645d809d1962307c00781951666001455b8a370e8a033c2cc8771181217cc04c843b160e014c358849f00362a8c5098601179e22b445c8c4915e21b54513807d0a021f1432e865b0dae1ba40d58589148a1b4464c886509c616f42f28499199219846618cc510da13ba04ec8b910b2003c04c843b003604342c0888711761e943f484eb0c76203c4d787a9011d024e5788c1f179e30241b987c5184e1b5c374882680eb22f445c86e70b0201d444788ba80eb) (ReplayFast.packedGroup 6 0x12c4bf804500be12fc324867708e61c9c36081bb071101662c08005116603640a180650de6018c445888510ae1c2435384eb0f2e185c16a8061001e00f41d486c503f9015e02a814f00361bcc0318143111622142c08877007e003c000834100ae26242c088b309d6215c4d585550096175c02c40658cee1db44bc4061916613ac022805f0fa219244ac405f86de22cc27588890a720be43da83be80b3117429387b50f7215a423b88890336192439f862080af1a9c2c0801b116613ac000800f135611244c540558de6018c1b788570b021c2443b803f000612dc08e8475131221aa025c4490189011645988070ad614e2021c0670d8a247201fc01b116613ac42b86f30006000400781eb03ca160443b86a7131a154c34f85d9007e00c43538369089207d41a088f107761d341e483d708ba00f406580fb0e7205e420684050606109a01fc8570b0207d445984eb109622744c684490de621dc34f86a7001e018c1b7803f1316022201fc47510d500c636281408007000c45d402f9012253a001c5f3001e06545998005003622cc3008ab71546098c4828635146e284c37885990ee222b401782cf04b209745e78001189200c460f8307000608bc41a82c915e22c1c65881390daa07cc4b3807d14461d1c4ba895d0d5225a401d8180800700040188307183e006c45984eb10ae16042f9800f032a2ccc0028601156e2a8c13189050c6a28dc50986f10b321dc4456802f111622144b082cf04b20974488867b179e0d0421c891d08b21b6445480650dd62c1c0f5898d103e154c10382051096025c57884490a3617442eb89d90daa07cc4b3807d144600fc41788390a3e0a9418483dd0086011415284490682000c24787c3117a018420483d3007a257a022c33311ae18cc20483d30f5224e405c80c3096209d4172404387ba0a9442b85810aa613ac002822b0aba10241e983330352205440382190fa100fe6248af10e8e25d44ae86a9179e0b24658896903020fe4513882a80770fe4513864e806316042f9800f032a2ccc002801b1166180455b8aa304c6241431a8a3714261bc42cc8771115a096412e8bcf00020d046248877006208bc41a82c915e22c1c4c48cb102721b540f9807d144e288c3a3864f06220fe448a895d007e198c0098c99000d00c6007802f059e096400080430002160442b855308721e5c00286a7005e222c44282cf001e096412e867b003622cc48e899711520c2410383dd0076046c247846300621aba021c4c90872247201fc8b303ea022201dc4b5066500c6278858109d6215c4458885059e1b64375855310960ef40b9402f80362a8c4598001166622ec017803b001e096448e8069032a00143008ab704c6241431a8a3714261bc42cc8771115a31242f982c9028622f46588c1f144e0c1c4c5858f12ce2c1c018402f805e22ec00781951666001400d88b30c022adc5518263120a18d451b8a130de216643b888ad04b209740008c490be616041648143117a32c460f8a27060e163c4b38031160e20d410084150056019c03f8557076e176409381b6807700040078259028100c65e78263120a18d451b8a130de216644568a270b1e07cc1a288fd144625d44ae86a90b4606041fc8af10c9d00be00d88bb1166003c21d825904ba08bc37584eb0b0226ac06c885711360494345883d0f5a2294169402b906a28c200dc00f00360954015871d059e05341e88001009222ec24482c90286161c01788bd083e01ec473402f8592066442a401b8132010c01f88bb00561c74167801b1816000459980451962012c01582cf13de160c20a800f00020d040f3803b00da011442b871d029a0f440a181b50d8a00c4106802f00aa215c06c8453074e1414420405580be089402a820905021bf411a808d0e2e04c2025c005156e28dc3a2879b001e0d040f3803b00da215c5e783d1032a312458380cf0be616040a18599183e1dc418385db00ae050c60f8307032a2adc51b8745019e16643b885db0b0217cc583879b068200ec0368857179e18041d3804b0b52175414d4057954a117c50985e309da2bc43d189d903e617fc511807d0daa00541d987c080ab083401786f90412270c06888ae8097289c3228af10daa04e44de404580561c741644043807e22ec015871d059200041da83af085a10dc007827704e200ec0f3834107520edc021811313be031c50586c302f20242021c05908ae05e4063403f917a22ec015871d059100c641a89ee8057003c45d802b04aa23d445e8099006100ae04c800f032a2ccc14e8005156e22ec0188af105b2033c2cc87710be632c4583809d179e006c605803b03ce00041a08c49146e22b4036879b0f4627640f986b119321e6c3d189d9144e277c326839f06f9006e00788bb0056006c0214031801e0274164402b801e000404c809d00560b3c03788bd00620b3c03788bd085a10dc0078099013a1b9c42c803b03ce00041a083af076a16042fb869f1186031c1d4841f115e05e41db803f075900c62168437059e02643738859029a003c1e8803b03ce0d042c085f70d3e1c5c4cf88c3018e107c2f482db05a222bc0bc873902ca0754213402b801e00041a0803b03ce02643ed809d000a2adc51b87450f3601b45e788bb10b205341e88b33032a312413d829d0482224458385990be60b243b888bd1962)))) (q (q (ReplayFast.packedGroup 6 0x1f412785e317762f3c32e82270c4a289c1b1402b917221644cc818712dd00965e78b33000a2adc55188b30c0200642cc85f3001228dc00d81f30002000c01085e3177621fc4a38007160e0b2464d8a13115a21d41318905121a0d243b8858108821754578817512fe1b5460f816902c20dec03e8c35124e093c3e788b91816154432e8a27068e1f7424e862480431c0419a84430e59000e0028425103613f443a85810002053c25381df004222e442c899907fa22143ae876f0046000c3f885730fde1fcc02e40038676096c0014023815e22e2010c00509fa206c0a784a702ba000419c802100020ce400284fd1036053c0ef842510ea160405385d506a2000c00b867b123625fc10f8161065616a424988510abe15ac40c402186a2000c33d86ff0872072c056849309e6237200dcab71546284c5998263116618044828af10271006613189050c6a2bc435b40099166000445d800904b604845518005156e22ec000800904b6165c459880f0bc62eec33d8857166616043008bcf0be6029c19c8307002e2c1c57886d500fa093c00d8c0b110e21e41e080191041006e64c8005156e2a8c13188b30c02241431a8a270b2e1bc42cc89e90be61ef44ec887f128e2434237869d0622154448a8347115a000465884410cba089c4b48a3706c5006602586ac801322cc45d8001014e11041a88743117a006406c812106761c1c0048519006d00264598581117613ac42b88b90242221c000844111e22044373800500120dbc23a83bb0aba006c45d8857116613ac2c080010882029c472802103ea266409d82f70ec606444b1401b912a082c31f8191090a06ec0df84cd0eb21d544a4400980020cec45988bb09d6204400d86e710ae001406c85810882029c15b83fd13761e0c05f87730042002445d88570b02221a004c981111200240fa8539058e03c402585c1088d00862d9855311c9006e45d87ad0c71006600080a708820d443a188bb00060cec09040118882026c02482b4800f00040538441096e02c414e88b3092a001c00b8000800f22e442c86e70f0e00840f784670b0202cc060804d02d60694158896f09ca001a007c26103f5000e22086470e0d00060078001003622cc001801108760e642c08933005621d445d87a501320124006851f0032094401180250dd6212a015c43b001e095445e8031099d0096024822f013222cc1cc843b04aa00140128141001a00b41f783770dd6268c4a182070e9a04d4231401982be0574099891c8023004416488ba8023000c00d88b3001e00041a088bd07b222ec42b85810132004401588b3001e22f445d83d90de6018c1b78019051a203c18483c9079a0f6412a86df0092026445d834106b208f4362802d126e01a421c807b091a072c07680f908da148c05c840b05f900ae1ac823d0d8a00b4034807b033e2464181841f082e0ff400c828d101e0f341e48939091900460078003009222b42c085f3117a22ec64c8cb1052a001455b801b1546098c4598601120a18d40008b33032a312416787d30f560d6411e8b07019e02d42cc8a37012a025c4ec8257008e289c35281cd15e2042a001c099179e001455b801b1546098c4598601120a18d40008b33032a312401f8c1f060e000c45e802b087604342f98a37115a284c37885990ee200cc583805303e6242445d8c99114222f43d28857179e2ccc3008ab704c6241431a8a3714261bc42cc81f310ea16042f98caf15e21b54513807d0216193c47e83f912ea06044ae8011108e221c0434033917a001400d88b310ea160421d881b08ce074445d814f0aae189c2ae83328057000c45e82c91175001e48e8459096e08340fa841a800700fc001801b1166003c00083410d8a001c21d8399054a10441b488bb10ae050447883bb0e9a0f341e483d700560fc4117820d0d0a00cc45d8857001e07944c6805501720b82019c43103f20384072892e805710ec45984c90dd610244c6845d0e72112401e80c2800f17cc01f8001060e307c5e78005156e006c5518263116618044828635166606546248a37115a284c37885990ee222ec64c82c9196200ec002801b116622ec06c84eb10ae1604000800f0d8a000c0218057000200fc1838c1f001e06545998005003622cc3008ab71546098c4828635146e284c37885990ee22f3c578813903e624241008045008622ec1648cb1193222b43628c49086e10b4513837311fa25d44ae8007198633141cb896b073a079418280330055015e22c84b7041a1a140fa855308a6124c20c85b50b760dbc23a846280772c1c04b89d903e62424450803b18920c1c60f8195000a180455b8263120a18d450986f10b321dc45e781f3121222841648cb1115a17cc1678a27068a288c47e897512ba168c0c0805707f100ee5e78263120a18d450986f10b3207cc57886d500fa288c47e897512ba00ea02bcaf10c9d00ee4b4803b030101560fa88bb09d60bdc36688bb10ae18e438689b1118900fe01f88ba808b01fc076403f801e0004022803f00621a9a01fc045087600fc00d88b310ae000c25b81d90992081c2c1814907fe21dc23a88c110d5011601f88570de6000c00d800f00020d04002858110ee050c3848063110a222c02a814f02be057402b804500aa1a9c0078043000101164c480590b0221dc4c488b30c22036427587970b3a) (q (ReplayFast.packedGroup 5 0x1dcc3ae83f301460dbc3d78473125a232c398844d0d2e1a4406287bb08fe167c4534009983e27743508009117a13dc5dd8bcf156e2bc416c80cf0b3227a42f185f3160e002c237869d060e307c35082a106a22774220885719620534472810f0baa1cec3d189d910fe251c0068c0b0dce190425987870e3605a42e58a37083e284c45786230daa01f412783f9184e013c4ef87d6801b178c50d8c1f021e309c02789df0fad002600a801300a2276443f8947009e309c2a8824f00fa1b5451b8a12800f001c0008003117a13dc03c40078002110405380030b0a160c14e88bd029a079c4728007042e15cc3c080d7083e277c4c240078002029c2208003117a13dc33782a1060e2ccc002829d0b0a160c0a681e711ca001c60f835113ba22f427b85e3179e2eec55b85f3160e002c237869d15e20b64067859913d21a8465888bb1932203c00488bb10ae036440784eb043e043c09188c10ed200e443888690a62184445384610d221d7c23d400980260b8c60583790e76013c3d188e2800f000405384410cde000c2c28583053a21dc3cb898901460fcc4968473089a22ec3948483101e09fc3ae86908007000445980070006065c220800d11721e1c053800908ce0d4433784fd021a160443a801b10b2008c3d481c5030e1c0c25881f50221003600088b3000a001c00180090882029c23383510cde00343a186ff07de081c3e1848f103613f42c08875084a087c48381671236223432585d10bae00bc0144009800e0004001819706a219bc0a7800911721e1c00dc8b9000a13f445984a71036000422080a70b0221d401187f109e6093416280dd09260caa003c0071166000c000819700f1001e00083390006006c45e8411056616041b48441014e001c383826704d208bc05b88bb0dd6204a003c0010672000c00d88bd08220acc2c08369116611040538007127a065c383866f04ce09a411780b71176132437582bf0a4a13ac40785531096120c012400780020ce4001801b117a1044159858106d222cc22080a7000a065c383866f04ce09a4003822f016e22ec26486eb0a4a13ac40785531096009614b875500b5006e00d88b300f2000c0cb800080370004001800986720acc220870704ce0502003c8b30aba232c04740039166002427e88750b02000422080a7000600940158005001213f400080a7116600945e78b33156e2a8c30080190b3217cc51b801b03e6000c01085e3177621fc4a38007160e087c2128a13115a21d41318905121a0d243b8858108820c1c1888af10daa01f41278551122a00b46058859030e068a016c2c919360d1c2f98b071546284c45986010daa) (ReplayFast.packedGroup 4 0x160433787a51036000c00b82c90039002e0038001032e0082004c8bb001a00041a880070006053422080a70e860b241a940078002000c45e814d000a110405381e711ca0a742c28583000e0da41a981af035a1d343fc847511e222ec1eb83d3079e002410b802709e21e240d884e9083e0204159885705aa112400580a70672040c00f400b91721904242818d0016156a004c007001222f2005c49310b90026004800d11750026001814d000211041a980a705560d444554007946e000400188bd09ee178c22080a70b0a160c0a6800503ce239414e801301ae307c5dd8bcf16662adc0038aa5103a00642cc89e90be62c1c005846f0d3a0024604837906f6098c48288bb10da085c6588c9914261ef44ec887f0082286c1a38c27144e14cc02781ab061a196c080862c802722f400488bb001b000400184f7117219040a681e70882029c33785170f0e1b9c25981b907e6204434a88f1063e012a004c0010882029c00185850b0605340f388e5053a002406b8789083e085c19c88bd1176215c4c2803501dd002600080a70882000c45e84f706720a841838007154a178c5e78b331776001455b85f3053a2c1c005846f0d3a16142c18cb1029a079c45d8c9906a22bc416c80cf0b3227a400488bb10ae110433788770f2e1bcc0a1898907fa))) (q (ReplayFast.packedGroup 3 0x14220858110ea1e7c3738859108a10f445d80bd0e922262003c003000218a4003819700f222ca003c003000218a400288750b0222e442c86e70e022112002c8bd000211040018629117209841ec86df00221e1c42c86e71176001c00286410ef627b41b7869b128212c427d40059176000c0008629014e053400240079176000c0008629088209841ec80a711e61fe4002c00f11660cec0904003800604bc0034003800a22ec00486a7000e206c27e8003029a000422080a703ce23942c0887510ae1e9412985ad047e0d4416e800b0cde003445c85430c821b843ae854712860fcc1c088290bde0672006c001000e) (q (ReplayFast.packedGroup 1 0x22c40008441000618a445c8007029a002400288bb10c2190406940058006000431488b9000a160443a879f0dce263a004c007029a000c00086291172) (ReplayFast.packedGroup 0 0x8b7116a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000048080005000000000000810008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000048080005000000000000810008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000048080005000000000000810008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 100, 107, 156, 158, 175, 183, 186, 205, 207, 219, 234, 243] 0x804000800a000048080005000000000000810008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
