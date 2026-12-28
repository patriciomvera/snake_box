import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023846f8a1)) (.fork (leaf 0x104a07) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb9d6c236)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf0dda256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2d459833) (leaf 0x152874))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe95cb252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd1d9c244)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc2d7e23c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf8dea25a)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10fe18268)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043c871) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc6250)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcdd94242)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x101dfc260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf4de2258)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b124a)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xed5d3254)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd55a3246)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x107607262)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfbdf03de)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2844e895) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12781e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1358ba)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846c8a1)) (.fork (leaf 0x2022043f87d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1288a0)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12c828)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e2744d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d4598a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xeb5cf252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfadee25c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744d895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe05b924c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15a29416825)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe3fa)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12d8aa)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b324a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb7d68236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x148860))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124818)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a625449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc7d8830e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12f82e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcad8e240)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x125643274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbbd702de)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf1ddc256)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239434865)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e82c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdfdb824c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x110619430)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xced96242)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbfd782ee)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf5de4258)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdcdb224a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6d66234)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xee5d5254)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4346)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1328b4)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc758723e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2844e88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043e861) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe65c5250)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x121892)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10c147) (leaf 0xbdd742e6)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10c163) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdbdb024a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea39471865)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a8a4)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x106605262)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfb5ef3dc)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x129822)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd0d9a244)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1035ff3fc)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11e80c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf7de825a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12681c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x134838)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12b8a6)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c72869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x120810)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da394668c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x114e2226a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021f43a83d) (leaf 0x115623444))) (.fork (.fork (leaf 0x10213d) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe45c124e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xca58d240)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba56d236)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf15db256)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd95ab248)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc35863)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639c71863)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe9dcc252)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c336)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x131832)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc357f23c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf95eb25a)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619268)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe6dc638a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xce595242)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd260)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf55e3258)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdc5b1360)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3a472865)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd5da4246)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfc5f13e0)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12789e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x11361f26a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043e879) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe5dc4250)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121812)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbd5732e4)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x103163) (leaf 0x12c8a8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1762744d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdb5af24a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x112a23)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12a824)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x111197) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x105e04406)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b9370)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc838e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe615429843) (leaf 0x122894)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11218f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf75e725a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b3364)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10e615428)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8569236)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b826)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124898)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x10960b414)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf24e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ee2e45b837) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846c8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14585a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcb58f240)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbc5712e0)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf25dd256)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12e8ac)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb836e)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c738c)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcf597242)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe260)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12d82a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023c4768b1)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdcdb2362)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11b806)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xee5d53a8)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd65a5348)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x108e0a264)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc758730c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043e841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5388)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcd593242)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d80a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf45e1258)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdbdb035e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5563234)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f89d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xecdd2254)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfbdf025c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744d88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe0dba372)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd159b244)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e00260)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11e88c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf85e925a)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdedb624c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1348b8)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x109145) (leaf 0xb956b236)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf05d9256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd85a9248)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe3dc024e)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bf))) (.fork (.fork (leaf 0x102a03) (leaf 0x114e22442)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x287e20e84170b4128762b2846e940726044a649b3857e26cc16049f988de252435786710de5278e4a883a112b91bee37d87070de127363778a030dd9272e6e884eb1ba52726206840f0b41271e26684fc937f06fc0f2419f833e25424d7c3b7082a11ba4d2c72b0e5a258a4ccc40308dd264e38e8a030e35262e4a785a10de210644a449858ec21fac3e3497f8ed211aa4b9c6b311350fbe27583ee92db253c31d859112d925c633a86ee92df1f5426984fc92db253c22488b10b4525ae12d825508d12506132894092d32404476496788f215742c6855692cb07bc4d481e892bf0bac173846c92bb06644a848bd91f622f449c495b89e2233448b893e92b31c7c5008722904f23cc4ab4825904a209c23549498e5e1ca4237494787f207140b681e48557111c39786f285530aa415584689283097c234493d820a041c236490f921e24041ea474f8e961d3c2354933854e0a94234442b92aa1ddc215877a87cb0f942f2492d9be2380234fc69f1879248634f8c3a92331a7c61c49138d3e30da471c69f1869153e2a78b5491b7153c5a948d98a9e2d42469c54f169d232e2a78b4c8af315e45a348c18af22d1245bc579168521762bc8b40905715e459f45818b022ca2404c581164d20062c08b248f771604591476d8b022c823a8c4f716311d1e2c28ac28e83161456047178b0a2afa385c58515791c262ba8aa08e0b15f454847018afa2a3a37ec57f1505175e2bf8a808aa729cc2eb855314c91b462eb8a6088b3252c22c424b9292092a02fc94900bd011e4a280468d571efc50487c28d531a5c43346a7865a03da151c2a308d11a9623b84870eae11f2351c0fb12991a86627869918a11a7e618847b18651a760ca8950826725242b981328cdb253407b802501f919ae23b87550eda2554334c07700e51986414882b08d5194646388708c9f2a6454d84918922254a2c0cb1d08f22c7a2bccb3b0ae62cf22bbcb2b13322cb22aacb5716b215460b389508a9f2d2425a8b4a8a232c24583899315b913de27b8b0315e513de326854f09e716145628583156e1604553857d152e15e428885510aaa15dc27b84f31bfe37f451344f389e628d227bc4f7148515de2bb8a4c8aab155452d45518aa229aa288c51114f515e62bc8a888a9f16142c185750afa15fc56c8adb158e2b245618ab3156a2aa45518a911506193c0e4c5530a9e298c5328a5f14a60724528464f94e629b4075894c8c9b16142c1857515da2bbc56e85d915aa2b0c55a862b95422a644bf8a9a8bb32b74563898b1591175e2eb8a4f08ea29422ebc54f14a5161655c84b31575160e2ba8581154915d62c185850aea154c2a78a7514ee29bc5318a6514be294c0ba8a508b0b15fc54245838afa2a4a2c0c5810afe15e454345818afa2a522bfca7d095e29fa2beca8b08ee2a322bcc5110aea29e2288c5510a2229a22a8c5550aa229622aac5770aaa292a2bbc5770af237f46fd8a248af313cc519457789ee29022bac5110aa6299a288c5510a22295a2a8c5550aa229222aac5550aea37ec6fc8a228aeb13cc518455589ee28fa2a9c5110a9e2952288c5510a22291a2a8c5510aa637e46fb8a208aa713cc517455189ee28f22a7c511148a153c2a88df51be628722a8c4f31455153e27b8a388a2314442a78df71bea287a2a7c4f31459144651d84f7929228da279c945145113c600489cd001513b600489cb001513ae00489c90015132e00489c7001512ee00489bf001512e600489af001512de0028973000d12d60028971000d12ce002896f000d12be002896d000d11ee000896b000511e60008969000511de0008967000511d60008965000511be4a5894712bd11b64a4894512b911ae4a3894b12b511a64a2894912b1119e49e800a88cb24cc005446391b6002a230c8d90015117e469800a88bb200400544338d52001a218c6a7000d10b6352800688571a8c00344298d42001a213c69f000d109634e8006884719ac00144218cd2000a20fc661001510762c280068833160c00344178b02001a20ac57f000d104e2be8006882315e4003440f8aee001a206c575000d102e2a980028813153c00144038976001a1dbc4b9000d0eae25b8006875312d400343698966001a19bc4af000d0b3e23d8002857311e400142b388ea000a144c46f000d0a0e236800684a311ac003422788d2001a112c467000d08862328006842b118c003421388c2001a101c45f000d080622e8006839710c400141c9885a000a0bac42b0005052600384290009051e00384270009051600384250009050e0038423000905060038421000904fe003841f000904f6001841d000104e60018419000104660018417000103d600184150001039600184130001033e0048411001503361d58008816f0cdc00440af84a2001204fc227000102761108000813705240024099828e001204bc145000902560a18004812705040024091827e0012047c13d0009023608c80008117027c0024071813a0012037c09b000901b604c800480d7025c0024069812a0012033c09300090196048800480c701c4000402b80de0002014c0690009009e0338004804b01940024023804e0002010c0250001006e0028023000d00660028021000d005e002801b000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x29fc6cf4c33947636ca618cc311b4e29fc6ce4c31947636c2617cc2d150234da616ca331a8930ae6148a811a6930a65198d42984b308c5408d30984728cc69f4b9b9736308c3508c5a98472a1c6344b9b950a31da5c9cb9317361a8462c4b9b950e319a5c9ca8518e92d8e5b18b930d42315a5c9ca8718c92d8e5428c7296c32d845b186a118a92d8e5438c6296c32a146384b5f8d3e2d745918c2096bb2a246174b5992422ccc5918c1e96672a246164b3192322a2c5918c1c95172a246154a65922629845918c1a94c32a2461448d390ba236454a88b7966622da42ec55516bd1eee53088d310ba1eec5984a618aaa2d7251cc70b14ca193c38085d70da22a2a2b5c56b12a50cc6198894c823711e40b081310235288623d86c10d2219ba4b9c8b112e5157e23d8a608a7f255c1f18a3887af255c14983e3144226a41eb453d88f2157a14ac87510ee14fc29e407388ee01dc14a807296af092432849db89ca1714352498185c6260416e45eb92a617b44ed85ea96ab255c1eb89a907a10f561ea895696a70f344ab4b5187ae255a2f4c5e912a52d3e2f38952969b17b44a942bb8576255246ec47b0cdd132e26588dc8d5b12dc356440589da101225fc4b3097d256e3be89548ef31de44aa494b8fde256a114c47b045112a6044894b09512d2e3bd895488e312bc2384b4988f2046a15ec2bd12a90afe15f8954968f0b0c4aa433989760ce2160c2c112a92d1623b8072968711d4016419b833625421d7c4cb075d065e0cb8950830f061c4a741818302253a0c1c183129d06160c2894e8aaf11e42ab421f8972087a5a0c5a1129d169e2d3894e9627168c4a7493989da24e2477c8ef12ad2a6647589568bcb17944a948f591ea255a478c8f112ad23b6476895681f303e44a640f781ee25321e7c3cf12ad113623b847c880f13c42034043808611344a74a9590022a645888511162625345798af715c22a5456380c115911e66678879919e505fe0bf894e967f1f4426986aa84d309a41378468967b18dc24785009677254409781a1033d0cfe19f846881fb03f44a64a8b951629c253eca7d1b8d2a7653e8dc48c9f193c54e4a6594ca2ab259ac953091a2ca64a986110bd123266d188c91b490a06650828119452c9e5ee861517bd2c964a9860f0ac617b2591cc17042e3052590cbe917ba26ac5ef4b1f99421cc4651405d80ba253258ec95312ae23c42fa85e894b7252452d846e833b06744a848f991f623e44b14aef874205441bd4aed8b1a164c2354217842e2532562c1c7038a11a255fc5950b2e11aa55ec47508692aee35988ab0ded2ae64a985ed13d617a2552c95311fe2a6e2b085e4813f023404f846894ef15bc30786048d471d5c3a9846a820325343518981020129ae17482e512c11d463e08a0d0f7913de5528aa70a9e15e45498b390b0229dc3a884f70aea160c2c28b191636176453584e995922c242748a9a94d72a8455a8a6b158e2c1c55480e7129929ae5618ab115822b5c5748af315fd1d465358ad10ea22ade2888ae494ef1d442888a7715d22c0427b8b1a954f15545b14aa596ee2dd4552857796ca15dc5b34aa595262a7e59a88c111b62a5e2aa8b609527202454f8a9716022a4c53b8aea953f2c5c54cca9715f62bca54bca9315ce2b942ec8a95951a2b32549ca8d14d62b4a546c717151a2a3c38286fd1516154a547c64f153d2a365328aae95172534536805d14dd2a2661184b918492a1e62e84b718bd2a1663586cf18d92a064a68d2d066234aa53fcd991166366a53ecdc3121a370253dcde109da378a53ccde909e237aa53bca6b15ae1d1c5328a758b062aca535c74114d61c26327870894d729945584a698ad21792533c951034a01444ae4a65955202245554199960e2c242a3854108dd065635e87d5087e1bba048c951032a02440cc4a638faa112435b86ee94c3091c134822894b719ec37b48df921a237c1eb4a598c22183c4a44a5792a615a44a988ff0c8e17aa52ac5eb12a5294e2b485ea94a321344ff884e8eeb1dd44aa45e38bc6254a151c29f0545293e1e98956815f0b6405782de949b253c0ad838d0301292e40a881708d516962d2894e921b24344a9405d80ba2542524c0ad016211a24d6c347068a11a23bbc1e703e226b431845458eee25522a1c3e306760f6229fc5430a8a258a29ec87b10ee21d443c846f0a7a14fc4b14a479af221f46bd47a58f4a1eac2374a45841e290e0a6896494430a4c5104a418fca1fbc4b145b18b6a16c44b1497f8ed625fa51ec6b708d5266e3b486b70f7d1e76266876b0f7d1e663ce879908dd22064cd819a90ff21fc44089629407208440f846a81ff1ae4377402997262ea2011c0ff129900860118a030052008451e477f8efe255251eca3d12a128ae3ea8a2a947f21ac500886e947b253410781008abf157c2ab4a3b9b5a132c6d74a3986760f5a51bc6b10f89221e67882ed19e522166bc8d7b110a221c23740898112253251accc519b128ce69c84bb1a7528a66e68a289407280c01480210046254407dc94d041e03ea4ddc9bb07a928c619d83ce945f1a44210886c945b287c4e4886c9457134c35887c09397272c6eb4a29939637524d9c9b312a9289e43b887512c5289635d86ee9447183c3054413929e169420985a2943f287c4a749c99392253a510c3e307a1) (ReplayFast.packedGroup 6 0x13fa6f6c73f114e1bda6f5c48f0a8937a64ec877e9bcf378c4eb8cd89bcb0084026c04d168533664a9860f19b1378e4a9860f0ace2952439c69710e5378631f86491349377e4a7844911622bb42094ddd915e24e2214c6f108521bba6edc44b08922d0c0ac894e9bb3192c32181e9029a253a6ebc5e5082a17a26eac03b1685374e141822709f5374621388668093012409d4dcf841e25326e6c94908de19f437b48ef901a23ba6d0c20b1b4119ce33988dc836b2e340da8b8e9b8f334453fcce519f5279e4a98b4f13ce17a253eca7f0a2229f26e2c079184d36b60fb8dad12a5370e5c685af171d37064aa807905d626ca6dfcb8d03522e3a6deccf105e633ca6ddc94f0ac616bc2d34db99aba35b26dac94d010e03da6d9cbb517791e9667887a519e50eae3bf83ab0a8936c633a88dc837b09b41338468837706ec0de8468840f081c0f44c4183ee05340f44c3f987e1a0c6204daf83f607d44b04da78c1a369a697c60f1a5d2aee3408aba9b5b15a44a74dab83ee253c0fe8a5312a536a64a6820f01ed369e30989629b4b33a467f4da3841e36860b281e4816701640594689929211bc3448724844b2c4c11285a69b3f1a5c46387249b3b07dc5224d9b8c2211ba6ccc21112c1365e1368267158936565de8bd09b2716dc5a04d918de227ec3794d8f890e11326c3c94908de19f455d4d7d8c2212743034d7b88f62b126bcc4450de234fc14189d70a0535d6424841710a1267e0f2899f03d5169622386f1051216926b3c8ab1acb1a046adc6ef044e1bda6aac8ab101634f26a7c38715dd352e4aa8681121615126a2c44911761bba1ccc39906f5350e3ee84491a83123c32184fc9a7f0a0c11384fe875317941d48a549a7b32cc6774d3b919e0e8438d4d39909e32cc1108251168107060e181c117f534be2b78608932f253c0c08997030d348e4aa823905ce2d1a0abc15708d1347e19380a906010926114855f04921c6a685c14b169134264aa8487121622f229ec58b0a7922f64aa86811179341646783a11a05288e2b78a229a0711bc4a4868b0e4933be428884f0cfa33b62b3846e99cf213c216884899b729644a48cd98ace2d3a666c80f102211aa662c67711b932d630589ed0c0d322633a8a208363203c64441ab835606c44af4cb390f2329e43d846e993f2544440895c993b164445688a2991319e4510433f867a0cfa63ec231045102ce01b80b3029e2d0a63bc123030931d64ab83ed16a630e60e181c108d130de11a8228986b06840d2895e984f06840d2846c984b02fc1938300981b00e40b48b4297f709c4139846897ef20645fac68f11b92fce67f8d01110e33946638cd0917b25543e7854489db1f4c276864511792f966be8c3897c735646b54be19a9a34846124bcf99ee342a5e5cccd19cd2eee6668ce09773329c65e4bb794ca32425d5cc7d19212e9e63e8c9696d32da45434b9b97c62fd25cacbe317f52e4e5dc8bcc97032ee45e94a7b94f62ea2495c92b17092dae5b58b8496db2dac5bf4b2396da2c8c61a8d4e96db30dc6ad4b23964630946138d2296472c8c5f98d0c96472c8c5f08cf896472c8c5e58ce296472c8c5db8cce96472c345d38cbe961b2a145cd8ca8950b29945c98c9294cb2a145328b611646311a542ca8518fd29965868a65165f2d6c6064b0d961a2c3e5978bf6961b2be4585cb0d17c92be656f8af796162f3a56fcadf15eb2bd45dd4adf94f62a3656f8baa94f729ec465c8cb172929ee495882b90562e02495ca7b0aab15545b6402d801e003423a805712d600b2255c92b0955018610e806080930ccc0244a7f951a314a53eca8d0f772bdc3dd8a7f161d29ee546876d8eda29ec57c4a3b947629f2622ca3b188930f661e8c4498e735d46c44c719aee361a637cd751b0d31b66aa8d6698d735546b24c699a2e30ba633cced1a0931966778d0298c733b46814c61998a336a62fcc9d1965317664f8cb298b7327c65a4c59972232225afcc0116bd315e6018b5e97b72f6c5f64bef97b62fba5e2cbb1178913de27b8ba098ab13dc5cf4c5395ee1db2546cc51151a2b3a628cacb15c524b66ed892c989f37644964c4d9bb6377a625cdd91bbd2a4e5498b88952b2a4c5c344f7952613dc5c548d391a62dba549cc4b152e236c4608a9515262cda625c8d316e531264698b70925b377449649cb9b9e272a53ecdbf14f931166de8a7c953b36ec54e4c439b722a7251dcd97147530f66ca8a3a9867364c6194c3b9b2230ca61ccd8f186130de61a8d4a985f34a46174c2b9a4e30aa540cd2514662a046994a339466350261acc27186a347c5408d2e986b28cc69e4c279a122fce67a8be199be2f2e6658bb799762e9e6528b9b991e2e4e5428c7a972331345cd4b7d98962e4a5b1cc4916c52a1e6228b60950b2c8c350ca85150e310c3508c52950f2a1c6304a85950a31ba5afcc1316bd2d666088b589663303c5984b6998162992591cb5b11c62a246048b2318312a265448c2696b72fcc597cbe1161b2f2c585cbb715eb2e9c56fcb9111972df4415c55516d11db658687ba8aab29fc2aa88cb10562cbc585876c8aab15545ad4a7f95ea29ee5658ade9473297c51c4a7994ba28e2496c92d14f229ec6f34a7994f237ba496c92d14fe29ec6f24a7f94f237b251dca3b1b5629fc6d04a3b947636d2619cc331b52))) (q (q (ReplayFast.packedGroup 6 0x24341f18dea980b301c3258c0495272a4c65ccb7b170532de65c8cb71dbf0a5c3ac89549dbb254c47f85e49db7254c2e38901091e15ac31b85e48d4b13343524ed98ad21a04722c847142a2122187c30b1c890c16180830f060a258276bc1a70346258276ac485089927be45089ef112d19b64a683270cd93b4e5b38eb91da3253c5cb8b991b7e2de45b64e558d463952767c2931cee39544aa4ecd923a16fc47f8df497df2cd45edcdd708dd2c8e33f8b2291eb358c74941b38eaa23d20d6c1ad0366257a4c6c1e7131a07b247ac8fd11e926ae5ed8bef17ba2f7c5ea89ab17913b2e1fc89ad16a53b2674583e316a93b1e26a81e49d8b1f3c3aa87c89d871b3444c4e2792a623fc1d44d6389fe0da427e48f592ae23b44fb88f49aa7253415183271c4d336e66d8952985f30bc6364cf7985e31aa598cb3116c52a4e5498b9c98db354c6364c8b9aa6358a540ca81172333dc6884b7d96fa30fc5c88c8a990f2df46434c8596fa3212540ca811aa130ae68a8c2a9d2b030c74a40c181822532325c64b12a53b061348469067e397275fc34711dd10862108691145e27b44384ea58fba3a9263bcc77129d38263578e089d7b07dc0fe8dad1625379e6f389529bb318dc6ec4bf78eca2fda644c75319113aee2e38952981b09946064967827a259a741c0551d050cf619e8291046a157a4fdc9fb12a9268e4d1895083631d4c0d84eb998922daa75bc6790f013ad651382950c7e1402759c6cd0d9611aa758c91b11e9008e4a68023131a03e2757c8b108513ab634088ab0ddd3aae48088f09d53247c4784ea78b8e23b2752c48f1d3d3a8e22286f49d4326b41144e9f8d02242c3c04e9d9a2630aa74dc823103a0f3a74cc05916853a5e10085029d2b03142344e93885211ba64bc94f087a325a748c5610aad1a3643c868d10d53a3e48489389d1b259c2354e8b86820d0c2344e8992a639ac2f24437886e2af2743c3290601259e09c80f50b76259a742c0b9017611a24bcc94d01fa25e40114c5998b231aa741c0a5029e37ca740c80b118e327273fccfb1cfb35446878a809cf714044e785029cf30cc407e441d883a11ba089cb09160e044c4a64be18d8a39a24dbcca1136e328a5e7cbcf17c139de3ac8e7585262552739c961073a069c4ae4a3d8d7a28f2738c05b12a10f564ab83cf137a0f52737c95102ca393a354c8c70d512fae26684830b7a2faa736c569115a2122735c9f10bc52f465e48b2717a22f9a6a4c94f0892352226ac4d51c6539a63e389e10f7937ae6f589549ccf254c3218b249ccb1d7c3b1846a97d71d8c251844c96432fac5908bc917a1398e14983ed0a8539860f6898903c9397e659886e9cbb091c1488c369cb702ec5a145c18eaa170272cc46914922d0a72bc7551cab1f443df4e53929e07dc0c04e2b904a38aa728c0831689028e05180a508d135866a98d609c9f0e8434e49b193620afa726c4e709ca11aa4c3c0f7130e03e2725c6350bc939262e8891f11ed1a4e34c89808d1f1b0446e868f0d262602723c491057926d616f89b505b925f64aa8b4712fa0af2722c7d70f7d390e04382de9c83158c2374e3d929e0e3471e4e3f8ba2247447b42f18f5632cc25782f108d938f6020817e9c7724f40804e398d2a237271bc8ff11ed38d64a8819b12f20672719c7d50f7d38c645888a29c5f1f5c3e782ba9c5b2034715c91b11ed38a62b581829c3b3874713c66d015e11b2712cb1f1955388637b8d5b1c41388e34088ab0dee359c710c43108dd387e48e8a989c3b2534082807d01f90e661be83989c3705fc04b81809bd31ac46b5c7d50f810426084810b12c1325e4a78569115a2c4a634c08500e528c64ab83e314612c8e4aa8de90ef128e668d8b2b14f228e461f8b231ad5316668d8c6897c32cac68d8be097cb23245f24a819a362a02624ca7918912da661f8b6894cb29e461f8a3914ca325a5b1cc3f16c52df661f8b7c97a730fc62c492b947229e44954a9394f22a4a542ca79187e28e45424bb7947229e461f8bb695f329e451c8af8961b28e453c8c3f161a32f253dca79147229ea53eca79147229f256fca7914722b7c5e94e1989ee2f1270bc8c9187928ee4648a3a988b23246224c33919230ca70ac8c9187531b65958c6c98d72cac6354c2b9a3630aa617cd1b1a3230ba6a8cb2b1aa1354e5958d528fc31f8449c4e1382be058c234416d82da05bc23448a5914a22a44b14e1192a616e4707c611157138362378cb30d1621b2705c94f03ee056c0bf4e098d2236c24fdc77913f62d2a477c91d11fa23ba4d1c1971346067a6f5c7d11bd5381e12e826308d138164ab85d1123e2a626e3c9551992221c6e34e03929e10f46a4c6431625351e51c8a7916f629ea68ec7d109a21efa62ac7eb0f9117063e787be88c717044a9445f88be118c4374a9591562282469c63512a513de53c8c55152a2de459688d309ed2a5654a84f6965b36fc5b24b2b9a8e208c6a44a79965615ac5964a399472112c53c4d1b9a3a1f8c68d48d391a62a4a700c0a7041e31026ffc957123a20744134dfd91ce23944334c77834231da6cec0a71b39348e6e08d2308d937ee48e881d11ed37e617389809ba337444374df780aa25324b3c46b140615c44b34df5902623da6f9c037168533be2378cef0cfa10cc37b4df18922123c1604def93ae) (ReplayFast.packedGroup 6 0xdc44638929122a237c60386490c7e2e9439087251482229c74b8409087e11440e586f9114619ec42a8d9b09962d3c0d4856b030910263ab847b08c6231c2358a03114610242f04e978d761352603c953091e3a2458ec56b1e992c3606d8371161a0dbc1b883cf12a6123c4868b531462036c3ee8375118e03044948e970182123c3ee836f06ea0dc42dd85bd163a10fc6034e97929a2634053864b165213f455c8dd7088a10fc6cd842b0eae3a5c3514eed89a210fc27e4e978ae23d1a6eec07d184d301e4a680a70c4e13f258ecf0f08d619d460340b792ae0a844a8837106de0dd41b980db163a118c4ab8f071b1e0f6c3598953091e231c1cd839f0d5a25346128327041e29146ec81f91572258452c80b701f6017402a872110fe2b125d2c923122a378258ec37101b63c1c586c951138b368c4a6488f83e608140f6487f8d3208a23b8c6791bd51ab60f9820503d1081e0f982068bc30dcc1b782290d321b143e88953091e231c3b887ef0fca1ab4324863f0bc2369c308860f0ede21fc230846f0e42080c74b47718d8a1f443e0476f8d3221b44f68b568d5b254c55c85e509fa140430686110c1e24243b8876f044211bc3bb887f0d591dde308860f1b4e1cd423745e192a6123c4858b4e88cf255c1b7836706e60d944e282a504522d54494880b16ad1196499855e883f35a46b68eec81c7310c7a440db89a6036c4a989010fba18dc6ee85c1091e171c1b983710eaa1aec3e48ab90bca0cc40718f210c6207540fb8467083e26bc2f08b0d08ba19ec791846512c6382c6f640e381b61d543ee86bb0f923b6c4a986370b8e1704247890106ce0dcc1ba8371111e038c06d8edb12a624042e38637091e1aec44787dd06ce0dd44638f1b1162207445140e3974a18c41988f45016a038c3bb830107962c725d2c17f116211242148d91174a141a7a6c48f1a863d140bf4f218eaa24044498e3e974b0a0c5d2488f8fba0d9c1ba888f0b2205fc78d844b08523644283872f17493c6e0bf8e3d1e41351e5d18f1b1a8d28e665b8f1b1746301451c4e19996e2ee2532cba31e3630145324c61996e318251accb7146924ae78d892a976f3c6c5d18bb695f33c6c5d18af894f73c6c5d18a7a94fb3c6c53e4029974600a256fcba31e362b7a5e3cba31c3113de5d184f717632ec45e34f4b9b92272a7a4cdc91451330665b8cc0975f2e8c5d74bad97462eb2661ccb719853c2e55f88a281b73c2c06d4f458fba112c27e4f3b8fba352a785c39b12a13c263628f3a81b7134c4a9848f12ae036c2dc86371572363c308860f0eb20dbc1b885b9091e18dc1b98375118e1f443ab87530d8a2afc79c82170bea17c44a6895114b23d1c27e85071d0607dc053810d03e20404562805d1e1608a276ac22109f9363e1b3836f06e20dcc57789508be7280c2b8886681b73cf44a98637091e16e455c84d306e20dbc4ab8b3f05420f6c59f894d064e1acc30a86110c1e16e4247863706e60dc446380db0fba1acc3e4894d14b2184c30686110c1e16e431b8b3f118e224c4478abf1d1e254476a8a41011217dc2fc845f017e3744433897908de1c3c7a240db8c62085c2f985f50be23c2461289511b1e0e7c7a3896f060a07dc06d81a3043d3d1e222843f08de280c6e84f458a8e111423843db92ae0f6c1f48b509e87249c405869710e1012e0258b429b8b37143904f4188562e922f0c42b0bc1366e3078d9a805b00ec0164f3f82422d2279ec81f1c113cee3e884d318a93ce62698630961b18dc3e884d30bc12a165d18cb71e362a145dc89b716193cde36287c09e6b2e4c799cb9516613a9e4ab88ff1d4d3cc6456889e9e5f3b7c3aa82c09deb250477a432b8656101a6e5c9570eaa3aaa4dbc9b7191937266e489291b9506b65d289ae835706ac0d68a6a935f14044e885048bc3178459e84fd044226ba5d2c5e5135e17a25d1cba308c62e92796c95705420fb44e0c95713822d4a795c11501f13ca66b08d709e4f1b04363846a9e4b21e4428415782ba055a791c7d10f012da65cd8b689e43011427e4bcf97762f3a78fc56b10953c762358e6511b93c467888f1b958e2b240604f19990a326278bc9550fba123c3ba4f158d721afc2354f1388d2021416c4a0d915621424e0c9c1149d17162e185c508d51de64aa8775141a1de2788ca7d15e53c3e4ab83f908c639dc518895512a616ec35146278c96189c4c645578b2a155a786c5030a0239ec022864b02fd3c2e34c87209e131354783c0bf12993c165988f0397ce2fe24dcc2d913720b6a780cdc71cf92f6e5948bda9dff017477ec0570e412cc66028b3096d330145b44b59980a2d6262bcc0518ad2d7e6028b5e950b30145424bb7980a2eda586cc0516193bee02e87209df30a4477bc24304513bd619f838506f537162f485e509f6080c4d740bd817a01545a14237968e0afc11b8dc49dc71f543ce8ee30f7d3bce1f084049c170c1c14783009bb701646ed496992ae1d544b44db3929e01047054b2197d22c845938db29de3253402d81009ddf252452d84471b21169e5c685b7171d1076112841d0b4d28564338a1510d13bb65238d7e9dd72534325898c9dd312445a74ee78c961792591c9550f222c8a772c0890c0928de3f58a369dc7134433045c18d761702770c5bf1bf506ce4ab88130365301e4ab83d512a6)) (q (ReplayFast.packedGroup 6 0x17a016c15900593e765018f9c9f531f3c62a4241848208a254dca9b12a53e9e2b881169f4b1fac6cf4fa3899a13442354fa1839611aa7cfc3e307a92f863f58be09f3b3c547a8846a9f371f7445786491d1d043608681009f3329fc6154ed39da62eb27cbcc2703052f9e5938be6822b2c2408a8b069ed304e47b44f95829a25427c0c1811c523e02016c0bb0059387616c8e1d0d3212d44a487209f27083c0f84f0992163c227c8c8c71f1f1aec7ac4f8d932e061c2b588489f1729144c681c51d09261e4c3894c9f1315cc4374f8790f21a2c43841c3843203da04fc95705423cb463a81c3013d261e0438219130d38360a48143028e38327c2cc8b1ae1116602e84589f0729144a84f818c963a227bfc0c1138b133426889c48bd716ec2f54f7d92a616f42668f7b97b63c8679084fc9ef325445bd8dbf15f13dae5b3894f12a22dec6df8f6a9c4b38946604f77992a32aa313c62712993dd63e786bb0f7d3dce1478a6b05c53dc625a846c9edf2ff45ac4f13972e2eb2151c2a31e2532ae6558cc09edb01047294f6b96da00a27b4c4cd1ca9036e3ee80da9ecf1acc606424b815e0b6434c824a9ecb00a45c94f63953a3d227b0cc8319293d7e6558cc119a13d766728e7e96632fe45984f5b848e08a27acc80b15293d5e40589ed124622a44528a27122a21ba06dc94901b53a4622286f0981b202c4638a948bd715c4748456d80aa0294606455b903a164471845578ab615b42ab45638ac617aa232c46508d13b864808ee09eab0a8418680b506013d4e5d58e189ea319d471c4f4f85420c346124f478b7616f42354f3b930e2532792c953121629a251cca391e922f9454e44cb923a132a339c6870ce538c63598e308827253c22488b108253c8e05f8da29dab1a043ba40238046253c76a8f0d8c86254a76ac0231d9f253c4a9848f0bc1377652087c48bc317844a94bef85423b3a313c1090201178648583cb8ad23a22011c02311fa1d546ee8dfa8047255c2f083cb0eae1d4c01184d309a225344a9848f12162712011c9510bc2255c3138371129a368c5228e0108c6192c011462787961d4c3ab8bee879717844ab83cb12a6123c4858b3f0c4e1334268894d036227164a9846b12a216ec2b08ee71489189e1e587d10d5517864a8837106e60dbc1e589c512ae1d6406087570ea625344a9848f1b1e2fbc05d880b014e1b14485836706ea231c2f0848f0fa2118c2dd86270f733bb435145e199b2008c325863f0c92190c4c68ac50bc208a42b585610ede090c0c286a310f221d443b8c27148212cc124845108dd008e011880b12a6242c3e888c71daa1ee4783c9ed14b52fbe4a9848f0fa2008c55f85b90c6e2ae431885f11da927161e587d101821aaa3dcc953091e26bc27e822117dd0f2e4e28755036625444a9848f00463c1c4e2894d06e20dd46ee8f0d11fa204c1b7836706e6231c6d1820f1c020f2c6ec891d0fa22cd43dc84fd05de3c8611085009e1b23f44098e3e9bbb16fc4a949c592ae0a844e24d91891e2a6e4858a9a938b25446ee8d9112ae3c1c011836f06ce0dcc1ba837109a6271479187b9918e254c485848f10162cd42f28f0f0ad615a477d8ac504521dbc4a68839184a0c1c3dc8dea9bbb255c1508ddd12a13b5640589531216379c247836706ea231c2f28b290ad615a47878e0d1b663b547864ddd9e0e255c6ee8f211e47192c522894c9e43231c1b8837306ce0dbc0118f0712ae36446ee837512a6242c4e28f1b9016123c2f28b290ad615a47878db31df626bc56282290ede32cc11087d109f93c3e48587dd0d663c266b38d549df700ec6ea818f030537766c88dc592a6123c48586371652202c55c88c70fa21b140d88dc505de22ac3408a59088a1be26e2c6370bea17e431886a5157d36466c8895097eb19e45fa4d9192a60dc42318f070b7227126a5c48f1e7534163ee8c078d021bba5dbc8ab0d66228a586c7491e11296e0a1814705dd215652087c88cf712cc61345f38282051417744678cfe3c9221bc6910e4110262288abf086e11aa177ccb310e228fc345856f08dd045e49386a881f715bc51f40db9b22111452d402392a6008c025c9010eaa3b82010c0210095008e4ab87dd00461d644a9848f0526352a05bcbb71c31008e4a8837106de0f6c011895701b62c344a9848f08c61aec3ee8375118e0e6c1cf83a10d5a25341078a451b3a37640fc8eed15722584308860f14b20c8c05b84cd1406322407d87b31a0a045c4ac40fb86de0dcc1b8895712a625341078dd91dda231c35d83a1064602dc266846b0ae2280c52c860f0c22118c07d8957124e24a446f853f085627ec5ed82ef088a1a4c6e240fb899637447a386991b3613ec1148547158a37dc07d4117888a080c27d40b794b2253427e89af088a045c6cd80fb0d163bea011c95112a6242c05b86bb09aa10241b9836f12ae2c340e280b71b1e253474282290d32090c23d89530182029c6a1837107b6074424787dd06ce0dd44638757099610fc28185f30ad6061423383df073e068c4a6839b12c20c8c08b818f1bba008a2f9c43f06e60dbc114869912a6123c23186bb0fba231c5a785e114b2223439086f908a219ec6cd44cb8be611aa204c0b712ae2c340e283731b1e2534742836f04521a644a980c1014e350c0e8848f08c61aec3ee836706ea) (ReplayFast.packedGroup 6 0x254417c82fd05f60bfc367802512ae31d404f83ed0382208c1bb836d135a293c0428b45056202044ab83ed149e254c0428b45092211dc1f68099092224344a887cf1db21a0415b894f0eea22f43c18065015e092c2368c27049a04bc71a8c9f00c2017a04cc95518d21f5431b8eed08d6171404c410b8376368204cc56107c902064a682190cd90096139827103760092034c8c7176d009601289530b8e252a012c02508f2098436789530b8e23fc0408ea10c6a15a445d8a550236254401289530b8e020410588ff0ad20bfc17d82f904e601a44aa88d311760584098801305ee203404c836d068e0cfc0138e2d1d4e21244af810a8237046c3d8897f0882262a08dc80d0c6a23fc2b485fb1c6d042e3418f2e8103254c47f85c705fe0bec17c8951004a01a44aa894f0102203404c8347021502664a8880d11fe171c08d811d129a19b4043895f1c860b7c49488268103082c4a8406f918e3f82034c94d010e08644bc866d12a61d5409885c72036073c0378ebf023602642368e49015d0096139827104d6254417c82f705f60bfc3678bfb08ee02145a2894d12f2020410c806900ba0094634866b12aa254c2e3890113f6406c70e84e70f6e38ac1518d5305be1a6425a87ab0e4538764a8894d04323b147d490010f56231c70e402592a202145a2849109a61f544bc8081004a01744a684771d76254c31b8eed203a1fac3f787b520322a942358691118e1c8280ec7d51dda1f24552897e8e472524391501b92520fb46e550198e5e1cb4394872b010e254c2e3901909221224247894912aa12d44af82df1c860afc494890d11e140664a989af035a152447c42b1836a06c43af895505620b7a7a0ca4112b119b64a680870cd93bde7908f4091bf24a446f4a1d915a2872115c22b1ded3e8619d8d4e8abb253c57688b10ab9102e2058fa0a02f1a0c15d501582a2253a809c5c711fe209a808c95311fe379a104c20912a5299e4a8820f14cd15762ae8d48a01f25243598e911b0d087e4e886f284131224594410f8412043c10f4f6d918e202c4f74027833a009c34e4a199432226a0cbc99d032d3aa631b84ff0a0211142448cb29c0b253c1c68f6c942f255c3b08ea9142e3812806cac520173a146d14ea192a6171c4a985690c6a389a4fbcea108d117ee4fb85fb14a940261989007864e1f0271cc6771c71401634c869705b9400e4ab85bf0217247441340fd929a042c19180fc97cb2f8c5f2500186621fac16f48d38922234c2f24e378b8e38da7ffc08f012e268a7fec94d014611a402a810093333c844cc4237986a08da716c1a11c593fee4bf8ecc9c5b04bc0ce494b91fe1d8471646598cb2252a7fcc6811fef22ac5124a19943222627fac3450abd01c632581f709f90196036806505bd019e038806705bd3fce234896b17af384c74c49b192aa26c415e4b21977a2f5c5904ff18d7635aa799c019002e01f44af82de8797254c32183ca9e63123c3e8850081171fac36286970e3501ae045806b05792f9e2a88f3095bf3c446248b831e262efc56f8be712a502a618580a893f7124403b89fa8f031f743c04ea38e5e3a8a0e1caf91e6502064a6808103853fbe2348bfb01793f3e63c8fce9a1325543ab8d08836b1a4466241af971a2e3c4a881b5035d387e4ab85d11c3d3f9e57688a28b6f0b7c198871a88e316dc2384f9d8e9e3e726ddcdbb12b90a7e10b8fe6814b02945a14267853e099a7f6ca3518c5101e2428e7a85530c3415480a88437086c2034feb9b86169c2374d99840a36627f4c90b1db13c962478f24943b32cc42784671439107620e884e9db322ec76c4ea992ae174475441af835e11b2755c9570b8e3aaa7f1c1691fc53f9e2b9869c93eb180c4fa86049d031b14740432b87d6258215ac3eb06550ab615a82ad079d3f961c68aee9fc705842344fe18d663c2e455880b1e153efe5d98bbd1f7e254a4f6c87113da21b27dacc851f693f7e204846a9fbb202c70647b98fba1ee278bc44509fd282e5058f169fb732bc6304fd996d23f5e59389529fab008c7c84f6d9eda253a7e9c64b03ee123c776426784ce3d6a7e8c1c70172267a7e7cc8d163e3d4a3bbc7330eed3f363ee843f13993f2e5de8bd081b71acc06d4f4f9e9e24b27e4c6371e713f1e02e8d3a9f732b147434f33964e3cca3bfc63715710eae1d58e210efd30ae67d8c2a9d0f029c7dc40a981523a1a728cc87193139361a389ad12663942232c9ad08c9392647e86b10d022fdc724881b1c991e0624587930f01390e1f68e429f8b11ac6668fc38ac221227e0cac503ee07c27dfcb8117cd3c1e2b389989987330c6274e0d9e0e38327c9ce851f253ef65e88b309f77095c7434d9192a6170c31b8d909f7307dc0a68f929f6f29f45b64fb599323ece6578cd49f6331e47124faf852629ac16f4e3f901a38fa7d6c9270d2e285267fcceb19fd39367268fa89c4b2e9c7124f69923e37d2204c4cf01ca102211bc955063208da410c0e51ed1155e41085c30aad2d7e5af8b7c98af315c5e94fab96be2f4a7a7cf4b1899330e7a58c4a98c3330c6304cd79986335a66accc319a92a4e5498bae96b32ffc5ac4b9997322eb277cc3fb1e9d3b2676489569d973b2c4ab455b918e156a5fac74b17e917ae40885ea9a97352c4aa45cd845a3be229ec5cd102215c429e405f80ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac67588952a03f25341078ef085f70a4c17d501d87f63f4a80dc541091213ea62ac7d518a93e2e4a982090c9618dc7c5501984120bba80ac13d023225fc7668952976f0f8c5db50138eb21d545a940819d0202044a7416b82d62542630cfdb20023182658cfb3196240064db8c949feb096c23449f5947a19cc2354971947a25c4235498b87f20cec1bd429f8c0e0a7c4fa4241929e22ec1204107929a041c4c5493392662e647f9cb7b1d5d3f4e05f820f03c9043e08789509f6f254c5938f049c7b254402d820f0121025e70280971c793aae4a8820f1d55392e5a88953121a15a47254f9f9d5e3d92788c6a3167d1a9e02d86a68eef1ddc6cd4ed58d021f3c37b47638fd61d8c3de4dcd92a6123c48583ca99af11243ea86f080c7018c5cc8b7b1f6d282e4aa86811216282c6a54bc7978e3b5233dc67b129d33563088dcc80cb01944aa492b989224aa658ccb119a932be6588cd698c332c46304c87995e335a62dcc8718b5326e6438c9a990b321462d4a9395262f026a3ca93178513de54984f69703351c5c04eb99a8e2e4a53ecd47177d24ce7888eb880c729f475c402b8056018a194c3fb06510ac64b5893283870ac40e14f259e4a254a5facbf512a93d8e7cf8950804b0a3c0124e1fa026255a634c4d31fe1284e1a18a1280d3202c034425b84b631a20b0c0f502c10e5e70f8956862f12747f94139862e0e5a08ec13902391d7e35b875f021531563588c549eab20348014ed593563d525afcfd317e23b545e18b5f1ede3c7a7aacf5516bd226645886bb1131312653e8c4897ab2f245938bd49dab13dc5e189aa9c3f207470f4e2f9d02405257ccaf91fb138263ea84d31c91209e37986f10d0638ba0abc157104d0096185802497cb2f947b14bf592163b52211c80f17ea108c7044ebf9d7e1c6a7f9c48d0c221e4c25f45e192a612342f04fef8892358a731c3f91cc50eae6ba83aa8e9f1d3c3c04067929a01f403389789fcb03047f1c4d303c92a96234803b1fe5018e2488063154a0be44a94fe18cee11aa7e9ca931f9731247884fc792a2067c7e3819c9f5309640b2809a9f3f016c4f14f779bde140a194c329017e0a641804eab92a2016c7374a5392a6190c529419792ae1d34755410f832e1a72035c06b021d3dc64aa80231ed31a0c2a24f5596423dba78fcbb316410bc670d817f05e23c7a07fc8ab0cee03fa79dc7d50f393cd61988f3a9da7243447f83d4874b0e9415a4c999ac632ca62ec6951e390fce0ba8e2a872f07e41f983971de5316e62d8c5d136e32624f9caf314fa3b4c7b589f29e5f0a4c73b8d4a9d5f3c445b64dcd8c1e29646e64ea38d661a22748c9491b9b3a446e64e978cfa21e47364e1d9d461cbc2228e1c9663399451b411597e22b7c5984113822604547b881989a3f2e0c7894b5995be2d624f9c95317663efc0df89f2880f1f44266840680cb0a4c0324025804a347a5f4c4491d5d092e35d894f1162092a5eacbd517d128460608e9714223fc247acc8d08272c7c7bb424b8faa1124209824b11e93cae4a781a5007e293277bc7d11db3123c283477f92a6171c3bf4ec3996627b22d2c6bb1e1501964aa895f08da01944d8440992aa254c2d284088f571eac4ab4e378c6e38da51bc7d5146d0906120894e9ce339c43914ebf842a1c92758c63711a53a864a78449168127ee2358a3d13f539f633e846e9cdb21444f5884c9c931f0450887be8b5315a42d44e438b2a17aa04cc09912ad38e64aa895f1361009e4a8895f004e01441cf81ab134525c63ee89709c6f12244d74d49917615a46a44e35929a01447954a2d9f3e255a04dc38507420dea04ac09b012a25ea133c23504cd27e63488a2d13f12c4e1c2802306f509062248b12845f08bc1204e2d887e3ab21b2c3e3047621f41b246cd8d9a2af2715c0e501ea3c9c3f5871a9c231034708467b888a112c237867b1f1938764fe86f09c23104452a4237846e0602499ce8b08d224cc1198f5a82bb05741328dd49bcb255c4068ea69aa7202c7364c75893a1e4c3c74c69816200e4151497b92a206744bd819e97af31a45768bd70d9a2862634c81f0d9622825ebcaed1406227a5dbcac507b12cf63b4876b12fe2bb47614adf837e254c5d98fca8133204c04c4a7b918e3e1a20ec94f0ad222b43db8aed0839284e0e28f3e93f7399408549f397922c9c79a49bb92ae2b14518409991fe02624c5c0510201246e1cd839f12c1234e4a984891c2122f61348aee904f11a419f8f3e8f6f15a44568ce68f633a04059894e8f57246c03089f315311c8e2b98e6e8cdb39f4335c88719f517ee3b087eb0faa1b1c26887c88b8b25341f68087043202bc07c806708d916966c886a28abb24a450a44e7853202a2204c95509a61f4431b848f1dee2cf21f2c483135d087e10f86f686570fa419543779bca11a217ec4490c76141a17dc3f90a850be6325863703cd0ade1938e0a808f112c02341c38386254a154c25705510ac653d8ade854700445eb424d9fc63fba125c5a5129d073e3e78fd283831d847b441bb87f63d520b0c1190811047609e855c823738b44a8410b901e38e2059c2591fc9027e4ab89bb16a502664ab8827142623b2042c2a51fe9020613680b280c33ac44ab405f803600640d74025804a1b3c606402592a20bf417f827104e6042c135827304e2) (ReplayFast.packedGroup 6 0x1a9c4fa84691c9a1964041849100561dfc76e8f270ad6019c3e687d90f5a369c057873912b11bae7408f67129e134c2dc809712ae0cec1a283471386208c0b2894d041e3a1450489f51f822b1472684910c6e2ae431b87d512de3c843758e971b3502be55c86130c1a2f6c3bb870f1c19019e4a6894f00e240242258067015e3e5a504c957129e025c7b38345138625345048fb906f23a0a504c0971ece0dbc04b8f6712ae0cec504890b13d62434797894f129a134c0b28823145725543ea8eb10c6e16e445586bb1d2e299c6bc8cb308de366c42684b5169a1a0c4af8e469413025c7b3895706763ac42dac4d30b691c7619d85b58faa22ac6aa86bb1af1025e740809688131c745048720837716d47a04097812e1b144638eb1123a2034721902502c20bba04bc7d513b6253c7b38409016625344ab809703763ac474388c71252134c3628637019228ac7908d3f09061c843488e431fbd28ae463880b05dd06ee7b38165129e0e34463892909a61b145f7863703a6077c0e281c7076227d423489411d6211ec4058e4305de058423584830faa402479081bb1e2208da204c09712523ac440588c70be640a204bcf67129e134c4ed86c512ae2fbc2dc8165129a083c5a98b551d62074c0ef81c5038e24346f3840920520e344fa8941012e38141bd8a2b08d110267b384d313b61b144ab8bef0b722d544868de716a6071c0e281df1d6218dc064894d148202cc4fa89411c86231c7ee846908de11ec0b0846b0812120c63e89af0d320a0c3904a4189a61b144ab8bef1d6216e45aa890d1bce40a2515c18f045638ea4fac05502b9276e7b383f9130f255c4bccde511a71da43b58458918729ac46146a7929a1a9c0418aa491870c44819476392aa3ff411a897d058a0b2c4bc471598f2323458f8fb48e1f25644618a408e0f320447a43ab8d061192197cd0912aa1a0448587cf1156292c70f83aa84370cbc10d46f992ae0a4c29f45b799ba2fcc2db8ce88b8b33746338c6319d2221c6638cb08b6f321c8008cae8a8f2c242a38b068b5b32cc17785671eae29422d5c4b51a4514f66468b1f016d12a66468e51095112ae80285b686ef06f41bb44139906104a11bc955129e010411b44a9963e3eca04cc9570b8e0262088c957123a044224ecc791f622e9c657445b92aa33244438bce88b3231c2d243e5918e3d0a14fc5b9093a184414f4397921a39146f183a91cf9034e2728762815309ac05440c989a640bc06483970b72034c3ee8dfd00ba253405f8327205632d46cd89db0b863f240e58a030d4627d2069c6bb01a50e5e064902f00ba0f943ee848f0c6e3cdc7ba85c30662261c3dc40c989a6032217ec67d10a50326064821992ae171c81786370c62072c2ca895712fe0e5a064c4d301920fec064821912aa40bc02e894d064e3d9c2dc82fd017e40ac51142fd85263094758902881931ac40648de90e2a0b3e1fc8f588193202c81789550526086431b85b914560324167894d1ece1ac43ea82fd08b240bc4aa8293043218dc2dc8a2b01923d9c02e845b068a0d1c4638e0d1b3632d4044894d18d20cc46d4445b8b722d444868eb11bce34f4237888b1c19116681789550526086431b85b914560324167894d1ece1ac43ea845905fb080c222870f1c3a141c2b6848305f911664948637118e1c1a17ec5b91f922afc6bd8e86859f1ac43ea85b90c6e253c1208449117615a429e81cb1d422cec22c8b3108b612ac1678823199a120c37c8e4a859f22ec35887d50b723a5c17e8d2f1446408c25485ad0b56245448382cf1bb9032681785b91ece25541498637118e171429f892911a61ac43ea80c91c39234e40588d2945728ac38a85c491a718dc383c8d305dd1be64948d2f05fa19f439486f88b8b1ac43ea8f3b13361c1c20586308433086402e83e5929a02fc6da42198c6e3d9c81e903912aa0a4c4a68219010e1f5402e896d206e31a41988f350b8a0f9281ecf6712aa40ee0df8e629b6b25341938db4a07305ac0a8824085fb366c2378cb509120cdc17e503580ba268e2b989a2a04705040a28d3c9b6b253410c8db4895305142548a22943b202c50e4e119c220ea423740d39f92072c26985c31ca9032610089550526134c31b83e3047614fc81a902306320b14165902d0192034c4bc502592fe23fc71f4da99d0a36a22e1c5c30b2a3f227d0c26b07ee3e8280bccab195d3f8626990249d5339b4486901687cb202c4558e970c6e1c3c27f8e3707ca3aa40ba846f1cda155c7f050378d7638220e0c8ff038140d610187d509fd32c66408cb09f87399c2374e359d623b0a59dc21304022d024b6c94f0ad225b22e2c94d010e2cec71a85c49e2f0d041334cb1993632c2120c241129d3b6607b89b0984b09841838c2498ab399462a40f7858a0b2c07b42418ad2090270fc90b0eae1a8c5258fc29bfb080c1008ed88e1f080c78b47078d561c3c3838dfc8e1f1f043df870f1bf904464ab880d1c3d03e64a6807d02220c8c07c503392aa08ec1f18b46a063120c55c502f8c5a01a2816c95504760f8c15d502b811236a2814c7d5201f22ac807502794d61a4a812c76118a93ade3ad88fd1d6d23de3aa88f69f770a641838fbaa0472d1c4be82bd09221f8c31b84fc8117231c04543e58c6e0f92810c3e907ba2d525dacbd5176a2c8276cc6371db1)) (q (ReplayFast.packedGroup 6 0x221c67f47b3910e319207dc87b01f51e363ee8815102e11ac78a8e2c8f171e343c587c2814b3a746328c2f18de02922f0c7d514490c7e18f85e080a3069402847ab918e22c45eb47738d7622c466b410d9162043444c42d787f21dca168c2d105ae2d523b9c33b1f511d8e54984f68c4f1a0c24887730579178618183008b5702fc7dd40639ad2018a2b1cb2308dd104e2098cd089db0a3c1fe8c248947291c6c1441d948e1c1a204c76117c10fce4738ee2862b22b47f34025804a0c3e4ab881d11fe400a17ecd9913c50b2648085bf123a23da0ddcaed1c6104362c68b3c8213255c3b0881d0f55035e3a4892701ad041e509893281fb360c61940f7845a11b206ccc33011103561348d4e8113169450440639e52291c4954025804a253403180a7041e03dc4b280d91de1018e012894d041e029c04483f907f61b140318d9d129e041c4b2864b118e259c4f7881f01aa1d5c3518aed01f9041e012894d1b3a253c3218025129a36740448167129e0fec4b3820f014e018c06a86a301fb03f43d9810681ab00944a68d9d01120fe44a783fb0d8a231c4f7881f01aa018a083c94d087a1b3477b805d021903f636284d10ea103564108d1d1d190226012894d1b3a029c10780f70112018c3e7894f12ca192c730846301a21aec45885e11ddd0226012894d014e083c07b89651cc2071c0e28089054a0352044c089004a253410780f71cc2071c2b689ad038a2504463900d014e25940fd80631b3a253c7f48a810466012c1cd839f13ee0f6c31381091b5e1a6402e832301fa0c5420482c90e620ce2044c025129a083c07b8e61038a071c05389650112004406ac0d91ff90226012894d1b3a253c0838063041e029c07b89651cc2118c4b385930d461b140e281c701aa2b1423d8e8d0fa2036426686a50f8a022473c4107804a25346ce894f118e25ca07bc025129a36744a7816502ce231c36288b11135035e34b87eb18e903567038ef881a3183c2b140a58cf639fc50b4063804a25346ce820f014e255453e894702ca0fe44b28da30c96118c0e38063014a20744a789670ad223fc7668ffb1c4e1dac3b484751d821072052ca7d129a018c01280a707f2368c107816508c625943258d9d129e15a452b8e270c1a184c40688ff129e15a427688bb0d7629640528447167606ec5a040a599660bf46cd406394fa00944a680a712aa083c4a383f91b46071c0b28965014a018a066c8931122219a052c269129a016c1d081fb07f2059410780a71de20e9419680d5014a39644d6824706f60ef413f80cd0c4d025e113809680c725544438af3004a25346ce8b6500c629f405383f91b4604546648c491a8e059478f8b5909522fc44a788bb041e26fc4b28bb3020e118c3258b8101a22554149864b164e2f242b488f51902320c63c8b691eca017c2d380df072e38e2068ccd119fe251c0e386b116be316c51a8c650526291c2b488c710160fcc66e8ce5185630bc6b48fdd18de128c2c980d7129a36744a788bb014e2554107894707f2368c0e386b102ca118c4b2864b08f619dc8068ffd0ada034406a82ab072e03da06bce8d05662cec397844712b20cc4187895505260f8c3b180d101ae40b4413430f9aae3ca46c185a51e9e038c6198d7f1ada357473f830f1a0d128e0128a7d02ca253410780a707f2231c7ee880b1b3a253c45d8955052615a46d1846312ca192c75e8225008611041cb8d9b1b562ae424880f708f60d1474688df09020bba187c30b16610ace4aa8293072e366c55c8491057212041598cb308de0c3c2d580ae81ef2554149894d014e0fe46d181c7041e05944b28947201a3ff402a8b4301ae0de415f80f716a10fce46389670d62192c49387eb0d2e0fcc75f84a3164a29dc2408ea288171c6c2058a1487e722b446386970ebe27ec57683f31d792e065b28ff296632fec1804b25964a2ae43088688950315b477a4a7d804a25346ce894f14831b147b6476392aa253410780a702021d8c02a8ec8925731bc4954a179f0a1ec2509cb2d1a3d28260718cc28153018c59680a892df134c62a492b8cf61ec66c18cc31c2a038a3bfcc8d163e317a3bbccfb15011c3e6458d728e0f358463846eb99d63402353cce918cd13de27b89aa8cf736dc70b45a59b6e3112071cdb701c5156e224867a872f0f8c1cb44e79ce62542057ca51015d12ae4da84aa8847317423541c18b7e07021dec2932041034e0698b8085530554509429f801a096a069c93314f9009635d8025181902a64958f12813335d4677406798f21c1a012c0d3004a00ac0404025929a00ac04c802b01a6032405480250846231c68485a4804b019c069802512a902a614c80a90511065e2448ab880cf034c015806701030fdc04c4067929a139c06983bd1d02253c0338e2f074200ac0cb805b124e0a7c04087cf0d663c22040c0810f620d1c154419792ae247c0cb44e781a600ac4aa83bd129a0f1e13584e7142d0ef601580c905131a5c3f588c71325034e015806f8d62034c3af806e82d31f5474840a580b605a413780a4815f3aa4427409785122d02033c02b1f420262028c051033d00ae375855b0222253c01586eb012e3d9c1e483f91d0e2532015c6eb012e3d9c47f8e3f0ed618dc0b283f901920f241a28347078e0ef44a784d30b8e208c4a6820f1d0a3e4c7c5871d071a) (ReplayFast.packedGroup 6 0x107c6c28c331476330c6b48953021a31140df8b2717922ecc5f88021163e32342318c7915ba291c7069011033228e227bcd57148e2f9204ac8ff202208248144021812a00841bbca9b12a502560108095161a254c5408095812a04340df8957004202964a98463103a25a204ac09512a600843c580a512a22fac508894d148a073c5018fa71f3902963c580950d76341c5f889511f962dec0838d47176a3dbc086811518f2320464d84f71f56321463089a917920ddc6c58dbf1ad200844a9804b19ba2ecc5938bf1091e1f74086846318f22b74523890b1b9a33646b38b670f4a3abc7b28b691f6212742db80a519ca334c807814703322a1457940958042254c3c58095021a08be4a882a10d76365c0a6848f0fba118c4858681115633647fb8ed51016251c78b834117ea278c11784310ab5251e6cb81c51d2a376c562478b92a6008408685c192ae24042318dfe812b2fc463c8fcb12a22dec0838d4709ee3eac5da8f6f190a254c5938bc906ee362c6df8021091e1f7408684631aae242c34081b3022a26a46408bb31b9a336464d8c6116ce3abc7b28b691f62025468382bd1fee1aec2e285b70f02316474e83f39d4a388c59a84ef0b82018a04ac10d12a600840d989a9057a02521bbc951074205340108953021a09340e381c504d20fbc086846312a60084126848f12161a044558e450ac20ddc0ca86a30d021f7440586bb1fee3dd42338d6709de2f6a1f7c38713150dde1bb8021057a254a1bbc95307f2043404ac6bb141202544a642bd8d762fac1f9424d92ae012a07bc80b0f160b345eb82bd107a20dc774409592a2053410783a5065a016c14981c5038e365c05f8329063e081c18484e7019e0f741f482e91ee63ccc1228247184e0ddc049c19f08da025404983ee804300847b3404992aa2fcc6648cd119ba33944438a471ad20292010c0f7049a043462281c712a625345f5804708f605b408681c7038a254c0df8beb008e11ec23482690041011e4a9811d129e190c7d1824a8043254402c83a11d5638f472d80bb004204cc024804691331f545f5894681ef255462280f704991786060817989a6291207bc10d038a071c455895317d6312407b882301f33e9c4fd40f7821a071c0e289a904d2056c4a883a1056a254c45e81c107160ef44a68e3d14ce083c02d8f6302f23b5c72d80f908ca03dc234424d988a25541268c57129e04344d481c5038e09a419e816d1162254c321844906760e6476083e305261f54231895107420ad436280590bc2262c3b98be907060bf431388991ba63f0a126c7d512a6093453e42fd92a20b9417481ab05f9315e0868973838e07144d480d5867603544a8424d92aa31144b9810d0faa07140e388ab1892291c1268b59967a2d9a126c95512a6043462281bf1f962ecc5498bd512a22dec0838b5918f23324015811519622fcc6ab888719ba1d8c62b8c85146a318c67b8d6918de32045f889a907420ad46df815b05262c9c0e281c704d22f247578f6516d23ec46688a251e52360c06c841f1aba3c04683894d02e702fc194820f00b60c7c52282071ec60c242738173077a0d141264b3d92a611243218a6311ee3a324b9c10d038e07144d4815b079222ac624895311fe06fc59e86c5077e0a4c4a883a1005622f415a838b0702247476687690ed625fc7e285eb0ae21a0c06684650d3225cc62ac325018a1ab47b9497392e603044a686ad204d312623a83ab03293116474895297e733744438da497c336fc7cf445b99ba116a5ebc8c713d90436086895294c722ec33b8a62979f112c7c0410d821a23a24c2cdcf1fc923a64ab88ff1ea9239e2148d631af211ba445c4031c810ad610882b48f0322ac3ea8ead0d02108621f8e1e87e71d243c0410d92a610845e787d50d6226145408421179e0fcc4a7810d202a0fe44a986430d623cec4a68951041e05947f2824a8dff203447f85bf123a40621f9c421179e25347b3815b07f2263432586b112a2083c76388e911ca238447386b10faa387407d820905de222c0b4410d8d620fcc3b989ef021a1bfc7344bcf88422f3c4a989511fc200aa5e7c95107f63d9c791894c967b16fc8084421967a10844b7c0690b2e16544b74b8192a23f2c5bd810716bf2ecc5de4b3d88422c964a98a8180562542210ca810842254c5928b3186760fe45168a9b12a92c9654087ab929e11244a986430faa23dc3d54a9b929e190c22487d511ee123c4b8ceed12e12a064a984211ece056c19d83f9129a263451689e28843254c3ea8a7d08420fe47b34a7d929e190c22488f7128d278e32589551a96123c0e787530d463d1c54d442192a6278c35887d51c3a28241498f6712a2231c40587d5129a056c4c6864b1156083c6d18fd11fca02ec7f88ecb135a1fbc3f289291da60bbc3f0848916523bb475a8f470842283252bce85041e267a504c7d512aa0cbc21f8ff893c70fec4a98a0912a2205c2a889e2944b33744438f9894130fec4a8814d13c73f4c4a649c78d02242c2b085670e9e11ba3c0c7dd12161a044558d670f1a1e0404c4971929e047422488b112e125ce2df87d50f821efc6bc833111ca239c67789b90c223b92125c94f15da092a4a3c94f0892190c12080ff15d923de24189c687e71aec1f948998892190c7f7901b0182407a40bcd49129d19b65e5866c902b))) (q (q (ReplayFast.packedGroup 6 0x3ebc26586ff01ce114419c873b0e4103ae4a9895100563e440b283f900422554075826504be2b144c2882f138f0de480940eb92a63e44010894f12a200ac4e381c7038a03ac4c0c9ad01df02dc4a640eb9f2225444a9802b02ca00844a7838d07f2231c4058e0d12aa242c24787d10ec60dec7ea8f710d061d643ba894d041e02dc8068f7f0456027437d89810c9637641798f2b184e11b40c28fff01de03ac16c49c79f220594010894f071a0fe44a989551216123c3e88563068a0d1c41cca57129920be4a989551216123c3e8842b16963bac37d456392aa158c1bd477782f6123c3e88643080e23dc212843108963bfc72d417b940628840bd468f8fa21d4c34786a28b5b379c46f80fa8abb24a44a98955091e1f443b1890b0aba3a2434585611f461bec3ba882f107228fa2b1d0131ee1152e66e88870eed11c64aa890b021a158a05cc1c70172079204bc94f012e2cec22184708a8f00842a0c39502420aa41b28f88886f15a445688c70c860f2c4278489090632cc5768097167610da089cb09160e15042a388c710163f7476182ef02261a644948df88a93231c7ee880b16122c1c2a381990a92152c2a085ac8eef2c7c3bb483b991a3d8441d4999928e2bb215bc20f07f602fc15b901d1fa2071470349478b7a40c2473c7d51eed011e5bd8046911722ac40587d50d760084372cfa50dba1b943978c991cd917864ab80bb01723a2c1ea890d08563a244458b4a82f7259c3e88fa30bc23a320b8c17102f62632203c7d1099a266420348739eba104e646841290772c7c80b4771920e1dc20e1c1c315f2320c53245a59b0616923eccd8314751e2e6418c9a8d4f28d435347779fb6318a3b9c1bb12a516ae1fd85aa81a303444a9421791fe204c14986c5091e1f4472b82171efd1dc63ec88a912711d8e4aa890b0ea61dc237dc7d112a6123c7448f311e423c1a028c05112a114f65d98add17922c9c29e468f9f461782024c94f0c8601222f0c43d1a81085e3aa86791d6e0bb434740b7817627d2024c593192d011e5e48b27016d00864a8804712a603240108289164a011e0248047021b15bc493887b118e202c4394049808e04344a9846311561bec02480db8d02036c7e6890b091e04fc0a38611138e2d3a024c047009222ac359821f1ece254c0868463188a06ec32580470c22012410b8a0b07c607144d4894d13c61f544a885e101ef29141498e850a7e08d407b46fb808e19b644c8952842f06fc23184f51f2a085a27ac8ab0d66087e4a4821f10760f9210bc91f037635f4325821712ca03044a684a3817e1d8451b4049808e04344a984630d6622ac02483179216341406d820909ea0c5a024c04712a6012444c41bb8912383a024c021163e32345f88c791f9604346228bb30ec63eac62f8953037e2a4c5ea8f6f1e323f6c0238a0b19921c543d98d570df627cc0338cd1102a33dc5b380490d662c9c5e489a908c61f540838e1d12a206ec325879916d23f3c5e58c2b129a291405f8d070cda10766ae870f083a128c20f80d88df704340cbc95308c6190c083c8ab0d661f548148cd5032d01264a981c1008f04344a984630092253c32180470203399c24181450282253c22488b11bbe231c40f89f8808f01244a788b10d66254c3218449021a31143ea88f70ee6011c4738949129a11ec060901b158a254402a820f02010126024810d0153254c42a404992a22bcc6228021021a26a408389551ad233745f88953037e3f2c5d98a9317aa3dbc6648715110e369458f8c8d18f21d8c7d58c5f1e323f6c63189471b162c9c5e480a900ce33446728a25185e01240a08145110a31bc33d8cc301c638546c18f850eee1bec5dd8b670f1501264a38d8b00922532054c10d188a06fc5f8895317023ef2024c20f021a31144d487d500421acc70e81bf1156254c66a8bf115ba3f2c5d98a9317aa3dbc6648715020e2c7c6468c790ec63eac62f8f191fb6118c6c381470912066455c80a91bb2045405f80671a0e01224a3c953021a251c42ac4631f36123c3ea86b3121622ac7568abb19aa17a466d8b4f087e13bc396863f0ac21a8c75287a710a9251e5798021118e25545f88953021a31140df8add1f962ecc5498bd51ede332438a8bf319ba2c7c6468c790ec63eac62f8f191fb6221c631894d0faa1acc0838b27179226a42318a471156202c66a8e1d1ad23f7437d8b6713e6019c6688ce5144a251c61786f918de24a407d82ef0332122475c8ab916d2192c7e78bbb0eee3e146c180d9083e357c22d8d0713c702fc7c149479ad2291c66e8021163e32345f88c791f9604346228bb30ec63eac62f8953037e2a4c5ea8f6f1e323f6c6318107164e2f244d48d5719ee31bc7948d8301b2107c6ae877717761e2e7e781bb16d11bee08686cd91561acc4a987d519aa202c46384630892259c5298d4514c62cf441a8fa30b2627b437d86cc837725445bd8be0820f254c025901512a6041c4a784490c861f5447b8046820f25540108bf112a6043462281bf1f962ecc5498bd51ede332438a8bf319ba2c7c6468c790ec63eac62f8f191fb6221c631895116f6041c08a806719a228946178dbf129a1ac480a8b27179226a4231880b118e35a40dd809592a2083c05f8dd9012906ee6838f3b1e022bcc0dd8f8516ce31cc7578f6516d23f3c22d8d5f1ada) (ReplayFast.packedGroup 6 0x2fcc74e8f290b4a330c07180fd1afe36e473f8ce51ebe070c5794225948e355c01189530c8609d42318f2519923374038888712a200ac5f88fcb17662a4c0738b6512662f1c5908f6f022a316c7f680211f2225342768d0718b212a45f98e9d0e0e06fc3b98b2717920fe44b38049118e3fec6b48fdd1e523fac2d28b7b19863abc0718f65044a03f213ac0e70046254c2b486431f222544015816507f2253410780b91b4602ec4d68ed30796122413a8097915a202c04b427592a63e444a8802b07f2253410781650172368c05d89ad1da6008c073821a812f073c69c80971ec508966bf8b6910e636e210dc9530ad2190c456880b039e1b1421b8224839f202c4a9856907961edc4278489194d039e038829312a6008c3218f9112a200ac1fc8021129a083c05b80d31fa21b1405988c701ce062e23181c5158a250423d8c7d0ee622b440587710d321dbc761887710ea110c75f87e50fde16c46d389990b51039e4a98951005625340698f9107f23b4c011807100420e3409c820f1fa2059444783cb091212446e6898d02ee05c41498569115a202c6a9884f0d0621f465984af01ce055e4a083731a1604b471c895f07ba37c413a8311075e0cac10d896081cf254c4a8802b129a034c7c883f91da6008c0388021071a04e40b2888f079602cc149837b01ce046e1cd839f065629ac1888df080e3008c4a985690c863e444a8816507f225543e8848f1e4a242c23185e3130a009e73d8f21076e2872011cf9112a2254c01583f90042253c013892907d20fac4de80230676231c038894d041e02dc7e8811b04be25044dd880d0a8d046e7c88021129e02dc09c823b07c60cec1c6816507f2262c589811b00d7068c44781f3158a3cac63b85cd00d611b2038cf9112a6254401583f902ca00844a78023118e009c4aa894d041e02dc7e8807104be2b140ab898d0ae6192c2ae4071929e3e441fc820f1fa2008405b848f0fa20cec1c6816513162c4c0258233158a055c4c2898d07aa062c038890d179d046e7c8839b0042011e461891a804725347c8895112a600ac0b283f90042253c05b802304be2b144c6811b004e2c7c1078fd1128235a45238d57056e341c5f88add1f962ecc5498b6712662f1c5908f6f07da2c9c5e48d951e0a316c06980b3191a39442a58c5918de221c4de89291b7e33740898af31d722da441d8f6117e63a74794804710163e444a783f914f6192c4a98ed308f21f4424781b11efa073c235404799923d7c6728e7f1b7235fc07e87d9198613dc023845a8047009c6b48a471aae00844a789511f22254c01581650236253415b8d0717e22b747e58bb315262d9c4998bc716423dbc1f68b27179236547828c5b07f2034c0598c8d1ca2152c62c8c6f071a221c4de8dbf19ba0dec08980231f2200844a7895312a200ac1fc894d01a602cc08d802707da2c9c5f88bb316ce24cc5e48d951e0a118c0e2882e80472bcc75c8b6910762fcc74e8f290046332434940239f22012c15680228237009c1f68bc912523e44010894f12a2254c015816507f233744aa848f1216253410780b701a63f44463811b042f097c4a08ac5131a192c744855d0ad615cc685411b97e22b747e58bb315262d9c4998bc716423dbc4a98b271b2a3c1462d8cc71f2200844a783f901a602cc25486a702ca0e3410789551216123c3b18a471aae35a4405837b14f6012c7bf854900461a0c3bc86fb0c96376405f8d0718b231bc5798eb916d2104c67286eb1d3a3ca42d28cc301c603f46bf8db91cfe33c46de827905e1009e4a88f9112a600ac1fc8021004e253c05980eb929a034e7c88347068a0fe40108087816e4032013c95312a2253c7c88021005605941fc80270676021c132825f158a261417d89550fa2123c809890f1bd625344c686e700e1021e7c8895312a20594010894f071a009c4c5808704763f544a989511f220bec0e281c702ca0fe419d83d7202a2474149880b004208ec1f1838d118e1b14766876b129a083c05b8bb713ee173434c876f142a20cc1b285731146048c028840b06620192043cf910042253c1c6816513160fe419d89550fa2123c0118233010e2b14077408792aa243c2b140279f2220e41bc80eb1f22254c4a8802b07f2008441c825f04ca2b140b2894f118e0a4c367809f129a35a452382611a0e355c5f88add1f962ecc5498b6712662c847b78bc70efe16fc808880d1c1a06644c6864b0dfe2bcc0698dbf1f6e3234728854b18b231bc52b8479041e04e44438cdd06e6085c7fd8cc916f63de422884a91fb22fcc2098e9d19ca3ca473f8db91afe03f43ec8cc309ee116c29e8087023604c401384aa907303ac4a8894f1f22008441c8463037e27cc0e381c5105e260241ccf91129e03ac0738345068e3e444a7895312a200ac1fc8838905f00844a9895100562fc456e8fcb17662a4c5b3893316423dbc5e3877f191a39442a58bc91f22253c1c683f9101605944638e0d1ad2221c1498a471aae2c9c6df8cdd06f616b40cc894d056e02dc8068d07046231647ea8c6f199212a45f98e9d1e522bcc75c8b690d27104c6728e7f1b7235fc07e87d9198613dc22d8b7b0a79039e4a8895300563e440b283f9111e00841c688c702720a4c362809f06f60f6480a8ecd07360e7c1ee876b12c229ac188894d1b46263419186930c96)) (q (ReplayFast.packedGroup 6 0x104420685e68c3b187c30e89a48c3f187c31189488d4f01fc236469b92ae23ac50788f28d27148c19b83898a5a11ba1bfc37f07122582346c6c30d9211aa331c381071625822d0c9550ef627fc3be43378a460cdc28f454d9046225a272c76b09ca1ef220cc4c70f910e8e4a8854d0746220220ac52f0a62168201ac7f10f9100ce24c860680632754294402f805e00c40198035095e11d420a894f0cc6253c45887d5139a3c3450f89c90d1a254c241841908d51a364638a2e882b253c78687d51162131c27f86bb0a563a4a1b4c415129d094e12983690a4919be3ea866e8ce3082c4df43d385260f4a337c6b10af5168e26384fe8b43245c48889628b1b245c32d893e8ab321a450d886c8833253c2c685590b45105620c84150b41199e260847c8cc71f54786855c8c9b134c3e1462b8f36258a2fdc6b70ed219c433745e18faa131c3fa85a88ba71f542bd45a98d761f022bec7670af9161e28f89df0a4115fe2ea85d308d515f63b2846a8af7131c2b1c7f10f81157627e89df09f514ee29d895487a30f444ab454d919e25722a4c61d0b6619922a3c61b129114f631e864512c5144e3c885128a7710ac3bd85138f2611ba1e6c3ed07990a7633f887910950a6e14e829b08d113de0058b18847b251411e4125928a0492279c5390a76258a276c67d10f22132265c60d0c1e1844309846f0e861d144b144bd85220b9c12182e083932bc4074400b80162c0c57884b10016160c2c28b0303922acc5618ad5001616142ba8b0303922c145748aeb15ba2b44560862b156112c6563898f159107265788aa913062aaa005c64d09e616142c185750afa15fc56c8adb15922b0c5598ab515562a8c5488a83039229cc53785128013002c4a18008895b24ec00544ab926e002a239c931001511c6497800a88b7235c005445191aa002a21bc8d1001510be403800a8837201400544099006002a1dbc7ff0015001e34d80068007199c00143ad8cc6002a19ac587000d0cc62bd8006865715340014315897a001a178c4b1000d094e2568006849f11cc0014223885e000a000c00308360002077c3ad0011017619a8008800b094c0024025849e0012011c2230001007e002801f000d0076002801d000d00560008015000500864a98021004a2542010c0231f22254c010802b87f20422010c02112a6042401140219f220174010802b01830b5c4a8402b80460174362802b124e03040108f9100ba008c01580ef04f30984132825f08122b1415640ef804601744a888c712a62fac0158279055a071c0e280ee8183254c7c8894f0ad2190c01187eb0d2e231c75f8beb04f20ab423182f1111a030450142f180460ade34b89ed0d5221e441b8e1081df3e44010802b067608ec1f1802305260b444fb80ee855b3e4419d8a2c84f3008c0e5c697202a17ec265405d92a6008c7c8805d04f20d141a38beb129a3a14156894f0c8615a44a881650742083c02d88ad1ce23d8c089802301d7249c4118f910d1a254c4a786430092072c4b3846b1d621a5407542ad9f2209e41a28347129a3a14010802b00ba16ac0118281805a2b144a890371b4509e6010805d129a008c112c95317d63e4412c880b12a205941d080b3041e0dec7b1894f009222cc321856912ce3a3473281131d661a5446e81cf106a2f5a0e5ce5f08de22446dd4113929e110c6c940eb92a23e444118da308c61dcc4638ec280bb3e4402e80d782ca254202ec95300ba190c7c88967129a22b401187eb0d2e1b144638ebf039e3a044058beb07ca045c7618951106a15cc3b9820f08463f1c064c46303da05dc024405d92a6253c02e802312a2022c06480ea80bb008c3f58f91129e231c34b894d12a21b1438d805d041e035c087c373021e15cc7d640d790163e444a68021129e254405b820f02b6008c7d380d71f4635ec7f240d78046254c4458f910042253c4a6895102b6008c3f58697118e1b1475f802b101638d476184b3041e1c6c7d6903501a7309c05b864b131a173456240c1804601c634b8e2b0396380a015c023005604244a9402b929a254c4aa848f00463e4401083f912a2083c493802b0fa239c44858dcd129e02cc40580d30d1a18dc26985b91ef500ae4a989550046035c3f587490d2e1b144638ebf08e1008e4a988e91f22254c4a8802b07f205940118071129a083c05c82251f220cec0b2802105ae0fe436281c51282044c463846304762c4c08a83d712520f8c14989530ad2259c10786430ee622b440582ef088603047c8802104eb2504141825104061c845a08699016e27da060c8e713c203047d184fb08f612445628df71db108964a88953005625347c883f900e20cec46386c500463c8c6d1822501cf28b480a89531f220cec516829307c63a6c07342259f2205941fc898503871b144a9864312aa1f442478f211e62259c72b868f0bc104564a99015103a039a089c95312ce118c7c883f906760084463864312aa1f442478b1301a21a3c341823312b62b1423a877681cf259c7fd80e5062901c67c8895312a200ac1fc8023044a2534010828100e213b4321827508c606fc3b98f2519922f240738b65126604541498d5717e22ecc66e888715ba3f2c5498b6512662f1c5908f6f18b63fb46838c59148e35a4637804912ce3fec59388c702263f747f58b7b1d5e3d945b4878b1f66) (ReplayFast.packedGroup 6 0x82c0f644018b0229e45bd84008873113c21c8abc8c07180c4f886008b9f231c43386910d69154e32b85cf0aa51ad635a8abf112d1ad635786b508d51cce30884990c091bf6359889c874f0e841d386bb1529002e53c87e50dfa2de4596893700151bf637e800a8b0316042258732926f175c05541fd89b2127c2264057814e056402b404f83fa36b42f2402f809e00bc5a1431386260c6c4b04935863a0c02499c7d706161d0216ec4a7094a0b72498c30b060124be33b884884a3136426e846a80af015c6f942138426094429042038a4a080c28f49218a5a11144178dee90bb126442e4919893e20e248bc52f0a62258a489c81d118e2474345887108661c92349c46f08a61a4a488c52b09321492026c02f0099232e19287fd1292232c68148f38dea1bdc22588b302fd23c624f858c91d7190c224855c88c322fc230887080f71a44235407580f601d2471c5370a6a258a440c949110211ba46dc91d1a5d230e46186f691b30df44b047bb87ce1012019c94914b200ca2a9c49f0c0114462a985110f75235e4a7814d11ab253c2368c27007a265a0f4c20f03d123464148db0919f114c38f48cb8ffa256422948c393a61bd2460c56710f6211a45bc2291589105e20b8a54911711d4562407580ea2d12100c22104021482440c67d0de521ce6b88d8290db30f461d89cb1886312c5148c4e90d3184425f485d8c22181a41cc483089910ee21d8abc906f0cd41988608905f11142968502905714ac24d8524840b07d410289648f1714ac24485008c3306fc3c54083894e020c28f46179292186430b458f887e2af22c5c58f0b1611aa220c4411579206e25a895e9013137c31b852b09121f54280480792161a044254805891614ac28048038f961f4c51345e98b2218c218ac955091a17a418a8b4a8f2b12643088cb48f2324341f188f08f1702d43b3477d92aa30d46138079136504c60988b4882fb05f44ce817e8ef70d0c3bbc3e307b11d9e10581f7029a07c23b2c95711fa204c47647479032206c2354617934a185c4a446e79ab235ba350cd4d1a421b9a2a7c54f192119a63a38a86897312e45e6440188022ea21ffc3ff1709199e1ff8b7e8ccb18f43ca8d0c8c7b186c3c88cf88c3717643c58ce28bb317643be8cce8bb316cc3bd8cbe8b6715543bb8ca88aab153c3b28c928a9f16cc2aa8b610a9e311a2d9c6a118fd15562aa85d9165d15565878b0b0a932bdc25ccaf5151a100620088ca894318f425c85490b66252430d866488030ffc415429b88ee004c14d866887ff1db42aa43338c7a12e42a4421d8ece120c23b85cb0942199a095c21d025508fe199823e826f100409b412787fe049a2a9c55318a51eee2a987ba8edb154c3b648019aee36223ffcd170e151a7e600869e8feb300c34f47ef97b22fb2005c00b17411f960058b9e8aa731442a98ace815702ac5c446fd81562e1a005c0ab00162e2a2ebc5d716dd02ae3f28a9711b6230405586fd166d1f962eb8b728f7f175c5b8479b9b1a30c2385cd290e151c0669387008e87349451987431a651e5667a879199be1e2e665877d99761dee6528777991e1d9663d86a18a9e1a8234fcc130d3d1b4660886d08c9f303c3274747981617622a7cb5b11c62a24604854f1831160652f85808e6729742c0470b985a1d0c69b470198521d0c69a46e798461d0c698469f8d3e2d742a78c208da32484599854f183d193e48c8a8b0a9e30722ecc91314c2153c60d45d790ba236405588b68b031c2c2c0864f0e02175c36885d88987183430886130c1e1b9c345846f08a61c7c2618732898317d42f8886688fb11dc260847c886b11d421a45fb88f617ea2c6c4770ccd13c6278858c8e8b13fc4ec85048e831efc4f287c683d7079c4d081ea814312cc050473789721992275c4eb1269162625a858882fb05f44a7470589e224fa2c2c8bb121a2122055c80101562c442c1cb07161214ca258cac709c62b22055c5830b0a2bc4258858515e2160c055870515c62b2c38585810c9e1c042eb85d90da229744bb8a5e89632b7457084b10e0902ae56380ab15911c5e3de8a050f851c263d087a712c517b644f8a07112d17663a28a708b0b1c5c57d45838e2e2bf22c0c737155915e64a9860f0bda1034304457799e21e5467945758faa266c3df86bd08d5153e60b865f1829142605f83fb03e113de0fb81e689d307dc0f38ac48393129428f400b8aee2a9c2a785790dfa2ce42c0874109ee002c2ba85830b0a2c645838b1b158e17642748aa1156a07245648b09155614220e4cac315622b0456b8ae903922bfa27bc70915a213dc55b474189ee14443a08ae91602002c58d457796ee2dd42bb8a9f0dfb20243a3871716021bf43a08aea8e8f2c5c38b8afb15e22c545848995160d1c5e37e8ae715ca1764382c55315991bf62a9870915a5154e38b8747151e1c1437e87450aa51d1e39b8aae8e8b29b422b8a6e8e8734ac3fe8d2c8e831c2456b87470e6e29d2384c7410e121cdc55846c192fe11ac36087bc8e73254c47f8a688e6f2aa42538aaa85872554148823105851cd63ea89cc8e671ce44b146e78e361c9422984c308de1cd44b144c38e66130a2f7c4890bdd130e39b846e887b22b444e4435898610f421a447d8eba121423e46c38982130c23546238d6622ac44e45e792a624042f3441192a6))))) (q (q (q (ReplayFast.packedGroup 6 0xdd446384c903a202d474a8d430452157c34c89510d66090c3908a5915722e94558856b169e24146f0865d155d2ac6390818502fe309c22584b30a0625242868d2e955f34bc01947218e422754392487f8d66254c24787f113261c9422a8a59157221fc3ab86a3140615c44338ba490ff1acc4df42499216379a0c8c95705420dbc1b887dd0c3a0d9c1ba83cf121a254c2478aaf0c3a0dbc1b88b5312a61f74247895106e61acc5588929018a030c1ba88c70fe21d4c3ab887f016a132421f845509fa09243258e95032207b243fc46b140611e42b8887f08d12ac63598034955f13dc4cf81e70c963a244a88aad83ce192c0c688eb0aba112c714487f90ce21fa0c8c12103222d22554c5bd11e127fe4438cc68bf317e42fb88668b031d243f689fe896332dc5d184b10b01199665b84b117461992200cba309621002436cdc910d90ffe25883fe8bb332dc2588ba3180a17622a7c4b11746153a25cc4b1174612e22a4c4b11746152230dccb7174612c4602861a8ccf12c4333493b974624ea005cba300162ec230ec9530c3a2aa2553c68b154e340a555c8950c612aa62dc86370eae1d4c55f8f390cad2a9e4ea87208a1b1434287871a934f1fdc48cc4550e35187679e895309a616e431b89190cae2afc31845478c3a151c4d245b392ae2d444d383ce8a0f13141c485068aab2e8c65b84b10aaa2ee44db85b29547257c4aa4aa18ac2218254fc1ab0339113e3f88f368877113c21d4a9b97262e543274a698fe229a254bc94f00822a5a54cc7f10d8a1d4254bc94f02422a4e1ca817e811f023c0c34417866a105a548c15312a104c60908130951f255c1f18299079d2a364ab83f7053228c2334cb9b0cd1206643c881895171a2c390420d841a056c0fb80a707f207c23b6c76d09610f4e1f683d295131a8c3a0478f8fe21c9a3b6c76d0b051b56252878e8da71b4c36a84fc806b138c3ea8034950f193c7814a7984a21aaa3a1cdc713b118f622b8efc80db0aec0368b468b0330143a18a79187e160431e8d108c9f30143274665980a1992334cc050cd11b4660286d08feb30143fa469f980a1a7a2aacc050aa9153e602854e8b6730142d949bf898e26fa542c4c70faa1f22541c56707112a0618c895494eb2074539c8c7114106e610581e4807b00f40dc8e5293130fe44c44a7192b2114c6814a6f8fba112427e4a6d898a18dc31849898fca26246d0473b99421cec6514a698f9e1ac43e3453b8a7625524cac64b0cbe07b229dc9950a75299e2e485cb08d5273e4ab8a331531201651289cf100902ae0558cb88b1f133c2c74a65894a080a35ec6bd0875212e42589fd109d136e4a881510d39135e26b84db08d5298e1fe816503e129865628e8b1691297e5b38a0f1da12976491870494a724a44334a398c22183c46546078cbe082c30345e98cae13142f44a37957e195c26286308aef33ec67e857719ba2eea315c7970c5528ce14b875512a910d608c8434945319dc6a24a25891614ac28148639afe30ca21acaed0869218647f88488e2f0a5c147871688e32124238884c90372bc4288c4b10a21185e3ca89591292185c2b7860910c621844c944ed9a7a32cc48689eb12162134276868308de206c5a347ff8ffe31b2385c70b18d928463858c6a8c9f193c5b140ab81562e72350c743172119963508c3f0b0229e433247438e863542380cd150e011dee0a0877a850f00041434315862a254a477c3250ffa27fa468c8ef12ad194e35c88d08a5f1314329852f0a4518661fd86188537003414d46b78ed21ada24ac5bd090212542264a0f8f7e2daa502c65f0cae25924ffc7d1098e1f0a4fcc957135a0f3a39cc953091e190c39c49f39a261c024f8c1631d3127a645884490ddd1dee659856710951dde4ab83fb149d1636242858c8c8f1ddc3bd834108d1013e4a986470ad239ac02749e58ffe31aa11ec6830479278667d89d99aa2343c3a141b7971a06dc5c749d38cae18c24e5c68310991aae36287f10f7919e673b86ab0f9e39d2143ca4b0cf22372142c285050e2582365c6cb157d26fe3f889b38fa21f224d0c6b3116622824cec16f001a099401c8e5891b30e0c46c462197ba18845ef46c18d821ef231cc639117224e24cac48b08dd08e64aa823912f926463eb87cf057d263e32b8600930b18dc24784fc9033212c4f488508d831b1c36046b790321ada497c4d31c651ade35b8cc48e8f22ac677468588d61d1c49745fb8d0a17ea4c1c957037e0f324c0c28f016a0c9449843898a560e224bbc52313ba149a464c6c511912536264850082b300ec0ac817e928b115422049438cee1612464c7f109be1ef22ebca7916f625444a78b671b7e175c5c18b9690db232443647ff9a361ffa350cb2b1a361a823cdc8c90f351d0e68d87428f7f29e43df4669987e19a249fca790bad0ffe2c08a7907fd02ae53c80aa8bb3160461f8a790bb233822aaca79187e16042aa454f8b0229e461f854e897329e42c084b88a9329e42c085488c37160461f8a790c3516ce2c08a79187e16cc65e46678b0229e4333476d94f216043b6451194f21604288493b80162f12380cd1b0e011c2e68d8d190e1524de26c876b0f7907be0f6899103dd18964aa846b113a19d42a24045929e0e540bf8041008a1572310c6250c4211ba44ec75b0eba11aa3f2c1650d6b) (q (ReplayFast.packedGroup 6 0x642380ccfb0e0119c674a8670958f0e244d74ac3916a21d442845778aee1c02560c1ff1de5117622e851e957b1fcc52e419389c6064a530c4c7032526766f38692925b2f4432749258fba10fc4c2473b8a222db235ac14d0d69142656285088e0b16e45364621995624b439d8bab0c4219a229dc9250e0904fe0a2813f0a7518ee00a801314c10dd631d837480230044007899c8feb1fd45be469f8d3e2df255bc7f517a52aa634f8bd2815702ac5d746d197fe1b424d3c9a712ad00d635880348a8b15144aa420d837e08321e9c3d312ad00f601e894e886b039421a477b828a1dea143c119050d0d2641183488fbf19243ef44878eae121a3adc4831551194e3ad8652824b15ac09245778aee371a55acabf1e2a226a4c7c4a5131d0a5614a8cb3091626ba3efc7df1d1d21262dc86308fb71f6c45246f591561a0442446ed8dea281c3764ab38ae216ec30244c18d2e1302355c7ed0d552a7624d84be88331aec3f68418952f1fb412887c2829738540a54a7f84aa3d6a52fca7f0e0125d60c289750305175e2eb8bac9477297c5d6492d995a33022a7c56b169d05564a781f702aa2a5a18ac9530856153c6eb8314915f22bc32487e08a070e2436185029037206c3b68e0115b91e6e35d88131529052e51d879b1e962a746268f49125904c60a58130955b1e54697846e953315844294a9393ba29da541c929123a27064ab82a1138129c648b89ae94b722ac528c80b113d27fe4858f8c933f39844b280b1158909b6345826d10e125364cf864b129927166768a509373255c0df83fb1381269e7458a8e9273138c4e2490988a625da482c69913710b6e16d846c884f253c0fb8426916f292427b486d816a13da213c94f00822a4a136c433084d015e136805685e72ff436840318d260e2401842db80fa0bcc16d4487890e21b2279c4f3196521ce02180410ddd21b62de81fc8b1315bc43d85670c1e1622014c029177d0b7e4af82de90cf1264538454591fa15120acc159129d1a9e6b68cd11aba33944f042df85c60b7c12286a68c9f2fe4327482f95ba2bc42c184b88ff318dc7a647e998de3584439886c8c47202c3114765902632722bbccd319ca15dc4ff8cfa8e8b137c3f886aa8c3f135c23584551579151e30f85468e73242c6aa46ab8f9e1aec3e445f7921224144b145e98d0222ac48588488bcf02d427186aa8bcb191449c45878d76228a260c68d134d0c5618a846e879b110c296874486eb17442f4418d8be606321b8c2a10799017602e894f1e1a017476743678cbe398214ec80b19390176263805d1531090e5418e8883271fc43e2405d80ba26fa0c6ca5b0d2501764ab82a112a213042fb8957048601741b7836706e60dd41b888c71016134c3388953091e242c6f385e70bca192c7868dd9148a197c0c68193030a1fc43ca856b1e1e2d3c14e8dd508de2b1422982290b0e1a642fc45e592a6242c2478b350bca3c3c2b585690ac23bec562847b0d8513064ab82a10982254234dcac516a51306121869b00ba0dc44ab89531216123c2fb836f06ce0dcc1ba88c71016179c39c865f1bb2179455c8b290ad615a42608f0f0d323bec45b473980ba0d9c1ba83711016090c4ab869b0bee254c4858de70e72192c7868dd9148a06340c287f10ad60a743494739918e0dc41b9836706de017412189570bee1a6c1ba89531216179c78d469b9b8a17de4a8895312160d9c1ba837108c6090c2dc85e792a6123c27b899f03ce192c74487dd1559145e2258d04848720bc121851714660a843b2451784860a844ab447d8ae615ac5a4424392a220bc121881312a613241b7836706e60dd41b888c7017e03143fc8ab30c9618fc32485e7123a11f4562869a88fb254c247890b19b2204c48e8a5b071211ec11486990ede219c3f489770d26104428b847c8bcf1ce44a9890b091e1f940f6865f031a247466c8795030a296c177856b07121a4c22985e70a521fa42fb4ab3816a01744a9890b091e13244d7852d0a5635523fcc36706ea02d41218953091e20bc26481d50c6e3b7458e424392ae20bc4a882430ff11fa63fd87e9144d1fe61b3836f06ea0dc440589531216123c26488c716a624a42f98a5b016a02fc1c489af0c9618dc31f86490c8607b432f818d0d2606144ea87fb0fd215ac2948a27169e17de2fb886e8e0b1fe43824ab18fba2abe4a48aba8d27244434948f1890a23c22a2c6810a892a9e32581ec905f20bc4dfc755137d109e2138720905f118c1b78371105e24341ea482f92a6123c3e8882e94e3051c0a283890a522754488482f80ba02d4264880b11561a0441788491a7a176c3c54a39896611ba4dfc6c5137d21fe324863f12c51ab673d85030c4b112c0bf405d92a6017402544118ae21044361846b0712187622a89768b932a9c237454f8b92172c31243df8f2a11ba1edc54f1c31017602e82f5898e2a620c8c94914e101764ab82a112a20dc41b7837506e60d9c30e819108c6255c0df82431b1e231c1cd839f0d5a0f6c359895705ea0f6c4ab892712522d541ef8961063a24d402e82e30d3221fa17ac7f112a6123c3ee84c71562254c17a8a39063a2ae44b0864b155d2ac618289211562192c50287951a5e340a558c95312422ae43c5860f1a052abe1ef84048abf207c644424392a6123c0df81c508c61f741b7836706e6) (ReplayFast.packedGroup 6 0x18dc27082a5016a26bc241813111860dd432b8f3f0ae611e478a848904ce171c3ea8d2f024224941ca846f0d561a1c43544ff8d7618ba133c637054a22cc4588a07024218ba0eac79312a9048605a894f000e25540f084e103aa099c3ea8e9509fe0484312462f8c6e1354287c76b0ed2230a152c62f054a22c44a742a592a6207448e862f0a5614b4003895503c2077c27085c70c6e2544287864d1d2a08d42e382a51eb5193679f81310ae6195c2a88889106d143e2e38ff10faa143c3268a6c854b0a944e7479384ce3a52317c75d0c5e25440f18d4f0d8a2862317c9510c5e18b43c9875d0a5614b4003895503c2077c1338e9502623cfc2b9891d103a231c41b47938eba078c27087928c9b165c2ca897f0c9a1d0428588390d951e4e3ea86bb13361e7455f89511a9e28623aec375129d158e35885628ceb06844cb4579870a01741bd40079472078427081d51536001c4a98edb11f21fe2022c52b0f262a72003c1e3000e21240ef8f2c800f21240f181df1506364432b8a391536078c42489530b7218dc247857910ba07840ef84e103aa01140908f3f0ae6154c00340459472078c42489530b7218dc24781df09c2075474a847b1126133c7a2846b11e21d741ea890d1d1225442b5835b02f9001e24786370fba224c267892114de3c54022846b08de22cc33a880f1c42001c3298a8f07aa24343ba4849947213844a987d10c6e26144248487044616545444a9b9472253c449895294df3d14537817e80c3255c40e8060947302d44efc6c51611274e4aa83e31a45200619b8523050611ba0a5c801029526de4db8caa8f471e8c23745c989be1fc419b44fb9a86190c24789df09f50d9e57983670c05028640f80a080671e5469780330b91174646a86571a5d06be6e18a39035d15462e889d2837316442a881b912a110160fd8404950b1fc43588a848a8f12242a348b997922c9c54d47e187fa255c14c89ba8a8f254c55c8547120e22e43f04abd921a23845a84a91896e309a531c72f12b124c643c8d9a91e7083c14983f9064e23cc49848d192ae28cc14788d112a9233e39788ce93b31a644c948cd8f9e301a44bc81d118e225a335c9d90cd522564a78a91132e30d44a840c7818e032c15d4893898a350a414c8290cc211542c744f1919a13c23fdc4570fe21c6a278c7fb09e10a5e14b85b912a50a5e44a895511260a5c147892e912716444a8894f15220e1c51b895514c6224c2cb85951546348c3eb830b15c52a8e48683e315cd298e2c8894f152225440fb801c946f253c09181a112e9124e026846880331204249844c802f006400b8a330eaa2a8c4da48fb929e00ec70d4441947a1102479c27314c5230e2e88a36901f230c479461f957e187a3a5c14115d1130607284c08b1f03942c741b5901e06d208fc00f023d1c1618d8ac08cb7196c55e4193816a064a1c9c6570e0904fe0a3813e81431d2c7a8407980f202820ffc1ff072507f63b581fc915f23ec457453b8cba14ea58dc01f002e06ba58cc953162f137c4048afd1aa91ab6280864b0d591d163518744962b2bac42546b78d221ada589c78b1aa9125e4098ea688ff11fc24b417d82fa253a437c80d11fe34f223ec84f08fa21ba587cb0f12a92c46101846e95a7030c56945dd8bba176c4d7430386120c0c76b449b871211bc24d8526961f08c415d442988d63c54361843f08520e2427f4b0b8d061bca39ec4570335163e35f8abf0b1d130646384c08d571cf421686f680a725440b283a10416014a236c7490d55014e64f819d00a611b2584c4df160f1fc43a848fd8ad223fc67348ed91fa23b2582c657119a2af2581c56911fe213a4dcc957054226e2530c6cf14c12c066d385b919692bfe36289ee8b67243447f85b28bab1ff480341fd8baa07f257ec7d512412bee24882be95f315cc2a94af7919216542cb897e94432094235897f14412bd63aa8b3e8b3f369c2cf41858ad615a40c24af38cae180a0d2c95102a20e840d2414b9ad2357c6b6841f1b0a052a20bc6b11d890ea61d4841708dd0e4e18d83928e7f08c4579473d800e10cc43544cb8e7e1cf42654af392d63d6a544ceb31511290e0fb8a42888311ac128844081430bac03e81050141187e346861e91db255c3aa88ec95d732cc27984530a452ba60a184450a0d25d64ba894e892f125c2264ae792ae25fc47644198faa1d8420c47bb92be25f20d2c1a500a6327a1c9c3930f7523e635988b3070e29d22cfc8f915cd16762cf859d0ddd1cfe6d3873f099513ee3ee844909f512162428a6e8a13083c28448498cae2122041c08300e511b6097846c92d3255c2e38968939b1f7422489cc8c7705941fe837a823f047c096863a95cf13ac4b1427f84fe1ac439888c28acb159443d884c887310e423544f390ea21dc2794ae592163f120e4c65703912b8e26f844e8eaf1d4c3ab8abf0a992496222852d09fd133e26789249593245c29248d58d6216e4564401d803a005c00f88d4905f20bc570c6691fad2b6e02e8f908973254c25c8b270cd12b6605a8c4095af265c7148ee695ab0fe43aa895695a7077c0628eca85e3180430482f1106f21bc6e8883708dd1aae26f86aa95a3115c69d4a6384e20bfc5628a62959f1f445304acd8992192c4d7451f893e147a3c4c6990f120b8a565c69905c12b263f886570f2a))) (q (q (ReplayFast.packedGroup 6 0x4ee3f18307089d04d63628a72825f25547b4805c82572924085c46904d200dc151410596420bca046c3fd15aa2cfa03ec6b9021501e652789c307a101b60a88e4e80af098453040558fe224da00cc76b003100b64948a4e803704bc4a84007800e1fc2001c0550d8a175c4a9808f0006195c2318fc9118e06fc2cb88d5118e195c5118557093e146428d846b0d221c6a001c00312a500164aa822d0035000e2eb84db1ed61db456e808f0cae13140e28951000a253c23186371352000c32b84631cee1d6c7e484c50d962fba001c12b02a616542cb81bf038e074c0ec806d0006195c4a8815308f62afc0f0849f0d4a288c65a89550c2a01e439f86bb0209000e5628057005a00dc0468e5512aa24bc7f8897f0a36288c65a861500f2041455f8a03000601f44cb8895154608e4613412b88c63f22082c4830eb618dc4a887d50e9611bc25b8c2712f6073455e83d710161d1a081c7f10d223c9c38d40df8eda2db2051c35706b225d2036c9530412237c42e40238fce369a002c3c5076a001401185d7011e136c7b5851115e21db456e87d5129e254474186cf006e13140a7882306f21fc479b8a85118e0bdc4d08757003601b200fc9550d46352a00dc01b003e1eec4aa406d929e01b415d8c2701be0602011cf91068a2b12002c94f00460014562808d09c9023e5f88adf0c9d023636785110eda2bc456e8e8312a101f64a988ab0faa39b437b8d5b0dde10cc6cd84f915710016002805595e21444272400580462b144a785d709b63dac3b68add12a23a0c01b8055029e0f0440d813507760f1403e801b000a2544011808d1046118c0df820f03a6249c4c785730d3a231c1b688a1116605fc1a98349024a04ac1a6407d929e175c26d8f6b0eda2b7401b895100aa053c011808d01460f0440d8135037e083c0e9810312a2083c4a78e83006e01540a7810500fa309c047894f184e008c099813b026e08fc1a588d70692293411e41058d3a231c1b68f588207040c082893d184e023c0cf40258e9226ca002c025000a0b8a09ac4e50a222bc419385e0824f04cc09281270269139651d8f6b09b5135e26b851f08d5138656f86d089b7254c5d98fbf037e22e2255c95514d625f2204c4ab081211cc4b1422984be08a2206c75905421d021cac1bf0d690dc61c485a28657208c4068982854b255c1fb8c3906e1078e5d381e2842b11946c541e3936e18820d7c5a7035d001e00386911402078c3588a850ed63c2a0f1c4e103c602fc3ea8f3683fb0e2435641e389c237a40fe8f9109c22b4c494865703c507f64ab84e105420a4c4aa8edf0fa21f0a0f1c80b118e06320f0c6371186120c0fe41db92522ab2003c1e3000e076c43c88230ca1076e0ed8007118e078c411887083b7078c10a82a5118e21ec4ab8f8f03c2076c270836f068e0d1434e8e8508ae0e244bb42a5800e15cc4638a14849f1aec40187c083bf0ce476b4007842a077c4ab8551054224a43bb890d016a001c58c4215923a078c12788c7142a15cc3628765129e21e443d81db09c20a9436281e3118e076c27080bf0f7a13943b48abf042a39c42a642a58712208c4558f5911460dbc26d862d0549093e12788c70ab1093e0f1800703c2076c27088c70b0e3fc405f824f11fe254a127c8ab0ae6208c4278851081a0cac33e86770712148c22b869d06de2ad42f688a1072a18b4369824f0a49161e27080b51fe1154e45585868a47195c29141e383c615462708ff083c7001c05a81e303be154c00384e1016a02fc32b8911123a13c44a988ff0aa1154e1ea890d1631154627f8550839b24a42b981cd0aa506861238c7c825f04bc0d0897a88371acc0c843a98ad605f210ac6c509ca13843de8769157e1f044a986c5118e1c9420d88130d8a231c45188ff0b8e22a436288c70e4a1c6c10a8813122619644f68a27106218cc1d4459190f216422e7c86f0b5f14ac71b459190f61a4a2c5c45314c510ee21d8d548aa32bf423744ff828e050c6aa44f18ade21ec405886a89ab06a42d7894e88f3115c3914415984e253a022c48b00890e5631485ec86eb15cc4bd433f8d7622ac50c42ff916634f2152c4570a4500d6295852d122e240c6aa4007854a031400380c31d16255c17f85970b2a25fc01a42ff854a031400380c31d16255c19f86c5112d0a9627081218faa113a01fc94f072a253c63b8c3512be00fc4cb4007800e0bfc0904267904a11ac34888dd0db21c82090c0070d9e048426a41d5891211ba090c1df03c604844aa8a2d11a504c64a7858b1a91048600386cf1611001e003895503c6077c5168ebb02420754359866f000e25540f081df09c20a3c09882a50c5216444a8894f04ce3a5461b8699118e13c439087290e5a254c40e88af090626bc48b8389082a220c5ab42a5903a04840ea81310cde001c4aa828f0d6607840ef84e106ea0a943ae43759d2a30dc34c88c711461c8437186df12a618dc24184fc854b099c4a8413192a220a433781e103be0a9431685910b2a2afc4a7847b1d2a04c479f891d0ae6173c300860911220dd2152c4e1054a15421bac6910bf10a9631b895284cf3cfc098891d15f1075609084e1016a113c4648af70d8a28cc3b58769103a231c45186c5000e255437486df0c3e1c8423c8699186e2922090c95309fe001c0ea891d12a2077c0f0875d103a) (ReplayFast.packedGroup 6 0x134c3ea87f1014e0a8c0468f670f8223cc0e9cf0912a9069604684d30c6e2bf40a9895705261f5436285d5034a0e4c4ed808d1ece134c31b8afd02a6255c149820f1ce2195c2dc880b162e22440ea41a5918e06920b0c3d10cf1054e4aa81531e61044623a8455010611a2046c08d12aa34240d88458811b3d9c088903b12ae171c0e9880d052e3d9c10c8161011a05847b3903b130d02364aa808d15ea1b1421a82718c3e260a0b0c40502231b14463880b1c1a044448e85f302c1044613882eb0d8a231c14e894f02220a4c13942eb8d8a0bac406891d118e17cc7c3816085d73d9c13886c50b72255c1eb8a2d00f63ac449481c5038e09a44a088c70faa387417782eb105a379a0b0c8ff1c7e1da43b5880d0b7218dc7218abf204a0d640b088430bdd09c67b383f90221086610c816f04e208647b3903b02de01ec1e28069036a18b429f427192aa352c2678d9111390866202821904e216e41e88f6707fa09cc4b6440592aa1422139cf670b72353c24a42719ece086413882730c6e1f844aa8d4b1b22123c3dc43e78fe2105c4aa86010e2e370218dc38307ce0c6c202461f89a62fba2a9c8df15590a5e46382970aa518063eb830b0ac517464aa87911266348a28cc2a10eb229a2276c7f111761ac42c584ec87571b5c36f8e6c864b39b41d542df87161c1216cc7f109be195c40086c512b10a3e253825c834b195c2dc88d50fe217445118929094e14644ec82d880370a3c19281a500360b7a2fac90b08ce32cc4e2415392aa123c3ea815317ea100c659415392aa352c24781530f71096e12d82b08b87253c0fb895505260f8c11c88d68b5f1f9c3e587c08a5313142d7435b86b60d445a8450b8ffa0c943a845098726165c32b85c30c6e137c2dc84871e621a8c3e886cb157e280c29687c90ce6366c2858cb489270a8414989df12a90bae4a48a8b08dd01fe03f82eb136911760de849284bb2c0422e8528807307dc0a680391df2097428443db963e0f6a2d9c94f0efa265a131c7e704c514fe2e1897e886b255c2e3881308690d764aa829307c60d741c1853f07d612aa26ac487036211aa24ac53f118e24a42e844338fa610ca1d1c253169d0da64f98db70fd10cae003876685e30b7410141319cca04c20edc2a30b72195c0ed42198c3e390c0728ffa83e3238c29241e38cd2078a0eac8df05e101ee817807b08aa170c3a241539022054a0d6c20b03ee001c0df81f080f7134c03d821882432474019407b89a60484817845508a60a8c65985b9118e202c72189ed0c0201ea098c49508d504862dc8f6702420fdc4aa8293065604843ea845313aa3d9c1fb85b3207a0fb44aa829302621ac41fb8637037e18642a48809035a27f4463877b032104c64aa829308a618dc81c8457129e135422488bb07463a5c0ea89c9143e15941b48a2f1572120c09845b38b6625547b383f70c4116ce38c8c6880db115c2b9806c8a0f11bc55685f50ef5076e69e8e9703b6152226ac637129e112445d85691d422cec26a81d50cfa21e474b85b3108d075631b81d50a0d18861f68165052606fc81d8007041607c44b6854903ee2c5a1e9c1bf07a5187e0349015157d06b674b81ad091234f230ac45713450cc634b88c710e20cc4354460b867615e22f7cd9b0bdd18067068d9b0bf3127c65a45f592521522135c26b15dd17be2f7846e8be31a0457245ed921a34f22f2c7d505231aec14845e18d2227b22d9c8230b65175e2b3884a829317c42fa8d9b0d1628520a2c141028a052415243a992a6242c55c89e707522d3a2acc6af0ab1168e3488ebe81370cec04d4595907e211437b41e58cbe195c0f2414b991635c40a5454792a637842a343078fae0c1c3e2458f9176241c3e985e48b0f231452e41e9814e07a22acc67717ed0c564a98955091e2404222843f0629079e325863503cd05be4ab83ed137100be0b7802e8aa3131c6b5454d8e1a1c0c37b44db89b62e645bd80de89f33d9427c43a98c960ea22a4c90d11fe293a291c67d1031147e4af82be8a372bc42c186668a2f039479389188a23037c7b2413d827a2e6427ccb7b0e75041649d810482c7002c27289ab17aa058a21dc6bf08750ffe1b683fe815702ac5e044e581562f0a005c0ab001510062008b9289b71db450744c18eda1efa09ec511141d040e09e81028137096404d449780b21fea0c0c26b030101b60368950887b231c528401989b2006221ac8ed12ad10ce483863887a30a8446840178ec2005a1e2c49712ad03ce32f84a701e614a203cc07912ad028635c80a0878303d426041b58232163a0afc6af0369047e0af811e85231fb473287c884c71f2c2d44105935604120b1c2f30d3d0416082869e817b1b2414840398072058c13180bc86db14443df429188aa10d2022c6110089068614881a086b33acc4514357952600ca1a6c91b0c750d2e2a48ae085cf22ac430423992aa0b9c11c43498c821cda19ac7d30f810c9e19883350c150bde4aa82930f750aee34d8956854b23fc406886f08de27f43bd42a38b72195c3ca423f8a2e060a11ec95705420fdc5a8422d89c63f8a009c95705421dda007c015001e004c4ab89ad054907865408b0e83b3202c21e419f924e1b520cec951033e2b440ce41d392ae25a450d8dca839b112c39a418187fa26020a9c561100d053e45f88a71145)) (q (ReplayFast.packedGroup 6 0x12fc4f382ed08e610244be853d0d0608d45a68a491c261f042ce82050392226a12dc7f10b161b843e980330e4a19744ee8865098618120e4c1c905260c2c5fd893504b6246c4c5431d816a0a8a0eec95505260f8c11c86c5118e00e41eb892904da06bc1f58a2d038e07142318d690fe233241b68bb301562f545e48b2700162fc417987f50efe28d41de8887148e17cc18e8d0703ba00e44aa83bd07ae28b40e281c7115a0a4c3628319047640cc17282c7026a0c541c281c9128208a41bd891b149208120eec7150b16106c632803309321ccc32f857316f6347c047806719a233fc4f9870b18de0d340ee8a49046a25f416682c719ba30dc67289e11f0a360c04483211c290d364aa8039145a118c46386c507ae24a43f8858b0066197c456829305d7290c17543219b1607241b98a9e863b22b41f589550d8a0a4c01c80b5061604d418a8bfb0392081449a825b06990b8e19082e2860b255453583130581096e1be88d9063a0c1210cc1c7038a096a000c4d90002399454b821913210db649f836d16ca367457843a39426136a193c3a3064e2c420f8c49903e106f60de8980874718441d142a792ce3acc57682a686cf15bc53b846306cd0da61a2812a8667138c1288a050ae2180a195c3fb10d90c6e533894a862b05940b38a1885bf3574373870f1b0a0b7a186c441054e115c6cd86050e46231c52d4301898e3fc217fc6550cba258a175c94f0ad2190c66b844914b22d3452a848911be05a44e4860485bf218c04442d989ba2512109c5bd0b763d1c576845508810806109820116810a9e128843885470c347038300853b19ec4f08a16852f27cc4f087ff1f0a24aa004c00911c60cca0c2c13d165a0612147cc631b4a27941b440f398f203ca139c61b19fa12c2138ccfb096109be67d86a084bb2f8c6c04255991631c2005c00b0fdd089e00589aa84331244226408d92d60232106c4c70bc9020e64f808283b7274418a41d381ea145a081c001020507261fa831a835b0fc416f402f84de00ba00cc5cb0031068612a81a0834b231c37e419b9d7e09b423740398d7600e4606418587fe3c4a040cb67097100e60378039000e020201cc007007211b20b0c8cf0d11042e3978184807301bc003895502160f1c03d80388217001c03d828881e7320447a8cd080df001c0374083833625742b9865f0c0500e63f6803880eb15845a7403989be0722003c637000e23fc71f850e801b0b2c4d840079d023d9c4a784d302ca00e44ab89c300f60d141a3865700ea001c5248e05035216240418f67129e0e346d9856b02ca010401c8345068e292432b84d30676270c4118259035a3a641518fb9118e1fc4219800d0cb62c52041c7f10216054a003c0f313d6241c041895700723d9c19d80f312162554149890d00ea253c2698345068e270c411800711560f4c5528afd038e076a041cb050fe218dc7b3865709a616e403d8aab0106231c24184c31699054e36288c71fba20044ac410b93ea3ee2079cf670072255c19d8b1681073f244638103157d01d632b894f1ece255c03d8153034a00e47b38957067610cc03a8903129e195c0a9800d160a01ec35887f112b226942c5890b12aa07dc1a283471492134c4118cb312920eac2c483ad12ee23cc79b400d80723d9c19d890b12aa0a4c4f5890d068a0d1c524843309a605944e1807b104606b408582a3001a071c14d8fc11f72152404184a701e60b2c3f9825d09e625f445a89ca80eb054c32b894f1ece00e44ab833b00f6208c0e9894f02a607dc01c8f6712ae0d141a38a490676195c26985b902ca270c03d8823035a042c151800d08ee0a9c0e380751f72058410686330c5217ac35e8a3d08d619dc4558359141a356c4628802841b11dc21986570b721aec31888910b2e2afc32d832f0cee0a6c561828e83a71fc4358858b12b206140d2c2a3041a17220c2ccb30bae25220b0ccb31a7a212c17f89fd030a2a44283415392ae10cc4a7807b02a6058448181a512ae05844f5894f02a6134c57e88091ece00e44ab833b1966195c2dc807b104622ac0da8e431f92213444886771d861c4426b41a58fe22c1435889590a5e26920b0c0391ece255c19d88090b69054e01c8f67067620242698afd19661f54219807b10461c74486890b13d6240c0a980391ece0cec2698f2f104605941d08a2a82a71fc458286b112b21cb448b8f770db61b8c42640399d0200e2046c1a11fe900e601c894f12f2054c0df815309a6276c046832b11562bf42e7415389a6023447f8e3f0ed21dac1518e43157e10ec812403993b61b144ab827112ae124c4a781530faa195c2dc89db1ece02cc36287f112ae01ec463871b0d161c7c26981610cae276c7b380b30d8a1fc403d88c70e361a44345869909a602344058e43089e00e40e281c71282309463e888b09ad00e64aa890b0a121a043bd803905b105865a989291a5e2ab44008283044e3a1c7bb415392ae276c0a98983052614644aa4153834a195c2dc82a30866276c4ab807b0d8a134c04681610faa054a0b0c7f1160a058430b895915d625242b38d2f11be212a0a9c2a30d8a02340e98f6702a6134c0c0856283ab22ac0e281c70216021440586831ab632cc736415393b60234269863715fa054c4ab82931156195c2dc880b162e3a5c2a941a592ae253c0d281f70d8a) (ReplayFast.packedGroup 6 0x3fd423a8059005e27c40418795014e1a4433b82ab1d85013e411804e814f1e5402187f100720944235849f144622044a48203104e03740f4408392aa0a4c32f8a0501220374070851e809f1b1446389ee809b1fc4128811108d500b601c80110d8a017c4638001104604b43f88231115a15a44aa82930b16163c01680110d8a000441188c7025a118c0e281c700120de41a289ad149201342e9858f0d8a1fc42c588ad1d2e08c42b488c712aa0a4c18584ed0f2a078432a8a05120601a432589a50566013a004c0011046002202fc3f91ed900b6730865f00120d141a3836f1492079c01682130d22250c08186770e4a3b0c4f68a4f08ae11c4395872d0932238c51389290942020a016c397005a00ca008c8c70002208c19d8afe800322b44058039000206fc4c48134800300044aa8011103a259c45886bb118e228c450859303021aec4bf87410b7e247440e87f100aa29e43608a210d2217ec36b872708a614545564023915a20744b388c71ff61b142c988a28023231c00085bf123a20743f890151c622bb424f801914ee106a000c001014d002645681348003255401c80110526054c405800107aa2d4c7698929118e04b4730820f0cbe202c09688ad0ad2213c43b88750f6e08c44b3858f12860944004820f0cbe127c2de83270046181a004c46b15da110444f843b08ae0e8424c81f101061f9c0048a268003054c456856910162554008823112ce0a4c23181c5038e0774664803906da25545d980ab17aa2f24593800b17e20bcc3fa81c7002207140468c79190a28d40a988ad10163a5c35d81bd1a0e118c5238d570526221c1d88d69000202c40eb8a4908f600140e981af19ba318c4f28c6f0392119434187d51a89000601c89550022054c4058bb3038e071404688c7025a0ec41f5892919920db40558bd517922c9c0058bf105e61fd463c8c85146a22b474b86bb037a118c6ab83bd040a000413483a106f6017c01c820512aa0a4c24c86110f2a1ccc3038a050ae6192c0fd897b157206ac077849106260afa02fc5f302d100066b483b107d61aec6838463148e259c4aa8293110e00e41b681d90b26000466e8c6313ca31bc0e48b8f1636017c2d381b70b32257c6cd831315f62ae20eec08d037a2d5448689430b0a1aec2c7884b04a21a0c43a8877045204b40ee80b108ca0764576849f04a632cc22381f5196a279c32a82ff0572200c3f387c484a7184424089e683bb163c35d88ad046207846598447054e07d424f81dc846319743f9858683bb077465a42298b1e1aec45688c510ae216c3998cb3088e0a9c24f860503eb183426588030de1074e49486bb12ce129400080e50b260c320e4c955110e33246c5867b1986038c70a8d831e5227cc6d28cb1011e2dec68f4001894a0b3400089fa82a7202c4aa8011145a0f5c49481c508c60f8c463812d02a6075c5248e5d046a09f413d80910d3a0bdc2b984af0e66397a0a9c03912aa004440588c7025a28b435d81c7038a08147ac83a704d20dec1cc835c825b05945f340118022029e1fc8a408023231c4aa829300720db43f886c50392202c2b480110b16029c27180b50162341c0968d5712aa221c6648bb301562f545e48b2700162fc417987f50efe28d438a8c6513ca22b44058e970d8a1fc42c58d9b0ad2231c4b3829308c62b1423d815308f61b143f8858b1016291c463896712aa0a4c4438cc912520ec41778d69000a31bc0d78b7b1a3e023c0338cd119fe27cc7948d83011230cc6bf8d6d1aba27846728cdd078204c20a9cb55121a35545a7848115da0d62096c3d516a60c744a189290cbe084c01940a7839222b44058e970d8a1fc42c58d9b0ad200e405381c9115a202c74b86c50fe2162c6cd856912aa0a4c231812d08c622b400886c50fe2162c4aa8039118e0a4c49480330cbe2774175412d96aa24344a18d551b5607840b281d2814f0f540f58ed31286084c6d5404f8e4a1a445764011839222b42b4880b0fe2255401c88c70526004427180a7009e02c4456880b0d8a1fc44aa88c70526118c562847b046204b44aa823106321b1414983b105860b1c1148f6c825b2d5448687b71eda179c451822915da1a6415c8ebf1b36279a027cb531da624a442785f3063a197c2c3815304b6114c32282ef04a63a22008c95506320724456856910161b143f88039077a0a4c02781c9115a15a440586c50fe2231c4aa829308c604b40e381c5039222b42b4880b0d8a1fc44aa88c712ce0a4c49483b10be63db418a894100220bbc0cd84530b461a644ac825118fa0a0c4bb856d158904b65aa890d109e21ec18a81e10835013e1ea8b5303d63b4c1f083eb03ea013c6a9884f09221a0c43e82c1060a0b9416581ab05363db418a837f07360dec1d78941051a1cc44af8959025a1cf218eca4102ca398212dc87710ea07c457541e18c221e540eecdab1409074e456880b118e10f45f38aed140a17e2008c46312aa0c6414986110f2a1ccc502864b157212440f080af158a217c24b801083931b143f889550072231c1de8967052628b41eb83e308c607140e3892907d6077440f82510392259c0ee881f04a225541eb8929145a071c0e284630d8a231c149831920660b1418e87f104b61f020e4c58b116200cc32a865d13ba29dc20d86110e66219439281d30a1a1cb43958e8d0902)))) (q (q (q (ReplayFast.packedGroup 6 0x4f40b18c5f146a25544438c65052607dc0a68dbf003a0cec4e98d8b1ad20c2c6838022802b355c4558cb30b121c1c736868305ee00f41b58d8b0cf6330c0718e151b0635a4794401190e605f2002c00507f6174a006c01d12aa0a4c4a7839d071e069c51b8073132e274c17b83af00861f5c34187310dd9001600680390002005c04180150022253c40e80b509c602b40588d9d029a0014730865f0109001601c8001002e020c00a894f03ee0e5400689550022138c0a6881d11fe13fc2df891d015a02c46ce8293038a075c56283b9011a001400c82a5115623fc3f8810b14ea114c4bb846504422c2a00ac0b112aa0a4c4a781f7029a0f8c5db82350029020e01c8001129e00340a683bf1cc2197c008881d002e0ecc0418d9d016a138c05680b1010b22ac11888ff123a1fc44638a75066a096c23e832481072554149894f03ee053400e8015046a292408f82a913a606240658996802b00744aa82930106253a006c039002e02d44aa801109c602b40588bf106da00045b3894f1b3a2bc409e84e503ee0e545ea82f302c635a41498cc91b7e028c5d98bbd125a316c51a808516a20aec5a981a108c631e46588a471aae341c4438c6513ca31bc578813d17662ef44968c791902091c00a890d17920a4c3f8800d0fe222ac4058e97046231e400a8a471aae2ecc6838b27110e19545bd873b1eca078c6688cff13e63ca46c180891c2a362c2328683049e39b2006c7951aaa00341018cdd05ba0a3c1578214810b00e40008017101600444a782311252138c05a814d1b3a1fc446380a708c6398432f808505de114c10189770bfa14e41278a3e814f00e400080170146202c4558e97129e24a446385f30fe23674271814d014e00e4000894f03ee0e5449480170146202c46385f312aa00443f888ab19922fc41b68b671b3a2bc409e84e517aa0bcc0b18bb3177a24b462d8a35148e355c05a8d0709c602b40588d690526221c0a681c503ae2b141d8808d000a31e4658801905de2524229878f12ee1a5c1108cdd0de60a3c3418214814f398432f8692810b231c3f8880b0462126419b85250e2614d41278870803312cc3998c2706e9005e4aa8039002200044a78d9d03ee0e54149814d040a290c0f58a050422118c0e281c70f2a023400c83bf103a021401c8001129e07dc0f58463072a006400883bf0002253c0a681f7003a24744aa829311f228dc2e185d1002e0f9c3b484a70665021647f8ecd00aa35540d6812b117a075412383810f5e1eb453582f080ab22ac09a4019999200e45f8836d00022d9c4a78d9d15e204f427281f7072a2f54179816303d6000c62d8a3512aa071c00881c5011a31e46588463029a28143ca8a43042208146b4829300aa355c52388ab1016021401c8001129e00440fb81eb072a05345028463125225540e381c5011a0062042cb51121a3554811829316a20ef40de8d07110e231c4a484530f1e1a6434b8cdd051e362c09588bd010a198c15782e280ab00e44aa8001129e07dc1ca81eb038e00440e2808d08c6053450283d712520062011cc951956334467f8077052d006669787952051004601c8001129e07dc1ca8955004602d43f884e30b16006401c80230fe2162c000894f03ee0e540a68929014e0efc2df8e610cbe004200cc0dd0c02006405889550526253c0fb814d07c608e45db85b3046a031a00cc6b7101a23fc2df891d0fe2162c46385a91aaa015403480190e66102c22a885f0756256206ec039016a341c6648bf106da00045b3894f1b3a2bc409e84e503ee0e545ea82f302c61dfc51a8b27179235a44aa8293110e36fc1eb8b53014e355c5d98003124e291c2548cdd18ca36944f289f316f631bc794873b1b063d9406c86691afe320c47a86a6814f00e405a84e31a0e33245f8836d00022d9c4a78d9d15e204f427281f7072a2f5417981630efe28d46b48955110e36fc5d98bbd125a12a463280a31aae291c4f28c6f148e04f45de892d164e2f246b488c7101629ec1778d9b09322acc5bd873b1eca19a464188f519a233fc4f98f291b0603646bf8d6d1aba27846728cdd07821d7c09840a381622554149894f03ee053400e83e3145a2b1411a8083818e19d417b4023807200044a781f7072a05340f58a050fe2118c3ca858b010600e4000894f03ee0e540f5814d140a1fc42c580228107020c46381208107255414983d716a224346aa4077964e2f245e58f5309f219a2039c01d01460bda02fca4909d1013e4aa8293129e07dc0a68139046e09dc1c884aa809b1fc42638692805f0ccc101402d8b160d5c0c84019923a126400c8611156611aa011c463125200464638032801b1fb45324009894a249c1b340018002121c2af86c515da0b6474640018072000400481bf1312013a004c023005a0044017800900722554362805f00020d141a38a4903d6231c411812d03ce22dc7ee83a106f23984107865f115a15a43f8823112ce0a4c2c78083149225547fa847700e601dc02689430019020e04187f10462010c06e80e1015e096c128815f0f5e03fa041c9f1135a11dc039804d094e1a444a1867702be08044f6807908e21594237887504b60b4c16a88e30f5e148422b827e801b003403c402f92aa00b4362805f118e0004411812d115a259c1498463038a071c1da800906f20e841a289ad1492) (ReplayFast.packedGroup 6 0x2dec1d184e5176a0bcc6428a35110e318c4f28c6f0d7605943ea8301098e2bf42d787f31b36030c1a38345018a259c01a40c596ce037c014892d190232c46d289f31e52360c06c841f1aba1d0c712900b105d030e04f8ed3125234f43c584990c9618fc32481ed144e181c2ed884a80df254c00d806d92a201ba00dc0c312a201b44aa82991f22254c20c83ed0216082c0b2801a81873e441fb806d12a203144aa8a8d0532254c40588ab1d2e1f5457e80c30a52001c03d846f036a155c10640c5899213146d040c39b421f9406180c50c9627e43c585ec80db254c7c884c715fa1f544a880ef023e0fdc20c80071e46131c2df8fa1103a23fc4558145123a3a5c6fd886f0712366c3da84990e66181c0368976823f253c07a881681df25547c8811112a62544065c15105320fdc54688ab10163a5c3ea80cb0faa134c1c98e43000e165c14840cb898e2bf41188d9b01960d1c1a28e9505f207943c58d5508de152448189070b12103c494845f01de1822065c29907ee2a3474b8151111e131c57e8d9b0faa0ef45a98ed312520fac69e80cb0f16126425d864b0c7e19240f78a270c0e176c427411192a6253c40b87d501e900d62248643115628a407a88eb0de21b0c0a788a3091234fc7bb88c51aaa241c01a410b87f6253c45884490c8604741208569102623fc0dc85930992030c062864716061a1447e8a1f09062b1a081c6b314e903fe23784890ab903d622488eb01fe120c57640ef8bbe29c2072c00712a103865e5866a814f369438080a68073334467286eb0e021c2c5dd826f007103764338ab08197198c13540c794f6013205ac58315e22b745de818512a102c63f6882a801b357c12a800c815b27cc632870b18de0a72053ca1100c5028e2bf857d08fd023643a887705fe1642044c3311f4e1a340cd40858a5a2422041c76b150901de0a6825700b203146ea40738fda0c0202fc2730bb2331c443826e80ab02ac113404f8fba122c29586ac808703d407284d10ae90106266848480472b745788022807b2b7428d40398cca052a01bcd8501b100be34088bb1399008e2c18554803b32341ed40198a5626ba00bc0c3018a269a00ac80d05910006000830e80131fdc0b040058c860822000c6c50012001401c8001129e07dc0a680150032082c0df89890c32259405880ad0f9e1d0474588ab0d023ab400b833e80330014000894f0012005400e88ab0f9e3594411890b0d0207dc0a685e90ad621cc0c38099003200044a7803903ee053405a832b140a118c3ca401d800a1f3c2bd80390002253c0048343068205340fb83fb00be00dc1aa835102f9005600280390002253c0fb814d002a082c30c896509c62c1a00cc0050fe2006427187508033231c000894f0352162401c8d9d03ee05345028fdd0099005600a8005121600e4000894f029a07dc1fd80b505420cac5028463038a071c24782a319b21e5446388ca80131b1400440178446387a004c00907f6005600287f1098e1d42004c6c50011003633d870f0f610026002804b001200143e7840c801300340028009002a1f3c45588cd0d02064c2104015800a00e4000894f03ee0e540a684f7140a118c3e78014801b001400680b509c61f3c227400d8002253c01c814d09ee07dc00287cf002e0ec40064017801200e4000894f029a00140fb84f708c60e5450287950f9e2d444948d2f155d00563ca8f0880231fc4263899c801b253c340835b11560d840084009800a1f3c3f880090eb20a843e34009803200143e7800d002e02d4004400d8032003400a4019800a1f3c2068039053e0014000894f03ee05340208023015a006448586811156202c72289ff0ad605f413b8a7f133e2924562801c804700e414f8001129e010400281f7029a13dc274821914fe1a0c13b890b115605f42b58e44803b06245a4401982aa0ac200bc90d007200044a7814d0fe207dc1ca800509ee281423188c70b161e540c887390c1e109c2b5848f169d005601c8001129e05343f880050f9e07dc1ca8d9d07aa2d442318929118e08c42c5802d0066126424686110cbe19545028ab315b21f1c27186a308aa25dc4ac84030a6e1b7439685f70ef100363f880050f9e0a4c01c8001129e07dc1ca814d07aa2d442318929118e162c019865f140a2b64004c4e3089d001636280390002253c0a6800500120f0c1e484f7016202b44d688c70f35002600483f9000a208c02a4009800a208c00480ad016222ac4d68134801300e4000894f03ee00540028823029a081452181eb0422071c1da804f00122554149894f03fe003474584ab006e0d3c1a9817c8013355c4558e97007200044a7800503ee07ac00b8d8b148e000c5f8836d16ce3674578813d09ca0e545ea82f31992290c108814d040a0ed40278c791962058c62d8a3512aa07140e381bd1a0e28142318795110e1fc40048cdd1ad20a3a00bc1c7038a0da2004c0090ebe249c252802f08dd005600288c7059e005405880ad135a3e3a00accc9191a2c7c01c8bf106da00045b3894f1b3a2bc409e8a430416058c62f8a3509ca2f5417982110cbe053410287f10b16231c002882312aa221c0fb8dbf03d6118c00183b517661e5401984a9009e0644442892718ca31e403384b519ba32046688da500ee1c043858015199200e45f8836d00022d9c4a78d9d15e2)) (q (ReplayFast.packedGroup 6 0x355c4438cdd00aa2adc6428a3518c628446b48c6f19022fc44d483a1056a36fc0ad8293164e07140e382691792037c7b286691f6233440058ce51e52360c06c841f1aba1d0c1378d071776008c0b940418012071c0e289a902b60f244558c4912a623fc36283bf12a20e8400388bd056a0e2c1c0891d1d9a1da43b5897f1f8a17ac2b88683019a119434c87110aa2315201ecadd15e2160c20040399b7e144201ac52d12ed00260048952805f028c2354009801223a200fc4c715fa1f5435d801e8053122429588688033122400c401f8892190c5f480fe802727a431388ea801319bc004801312a625447f0800680270fec004895312a2007c0098f670fca368432584c9028a40ec01a4013803e25441fd800912a63d9c017903b12a6004c4a883fb1ece007c3f28da1099200244068028806b255424787dd0eaa076c27e40298c961acc45588c71d2e0e244d78489005100be1058955091e1f743aa890109f610ac4a78389129a1ad2012c5bf123a2a4c46d401f8012004c4a9801f02821acc2df891d118e0d5a00fc01f0026254c4a883fb02ca1acc00485bf103a2474463826d07120094014c7f10321009624487950cbe079456681ec803f007c012801f00261acc0048953043a19847d38103118e15f4133402580260f0200fc02512aa004c58f8c8d17e231e456e84c112a22dec1d184e5044e2aa462f895317aa0bcc78c8fdb19921c543d98d8b0d662c9c5e4800919ba221c6b48103112e22c40b3894f16ce407400f8dbf105e2bc44968fcf0b06019c5d98038804b00244df401b9aae029a004c01b001225ba00fc95115ba13045bd83a316bd006e004800f92a60392004c00f0012254c59887ab001f254c0048f6702b60e1c35985d311560cec1fc86b3151a25546a5880b118e123c3ee890b0d0200bc75687591ace3f3422583cf16a60d844948cd502fe0bbc3258b350bc63d1c41e85e0801319bc0048110801733744438a5e8013006c4aa829900123d9c0ad83fb1306003c1a2867112a1002645580130d66254c00583e51016231c34b8e9710f621dc25283c10a761c841c4800914b212242a384bf1e8e1e0c03e400b87f6006c00f815b001640744a8400b802601a45f8895319ba2bc42c18a471ad233246468b1f18f22f2456e84c1164e002c5548c5f146a25544438c631aae25445bd8dbf030a00f42728bb500520bcc496871500ce36946688a1119ca31bc3808f291b06036420f8d5d04de2eec3ea8fcf01ea020200fc01b1992004c6468b1f17e231e45e48add0982254c593800b1552317c51a8955110e337463183fb1aae362c4a88b7b1b7e05347e983a3007a13945da802905e624b438a80671b4a33445088ce50e02018a00dc7dd0d663ab4455868112a6242c1fd880b118e01a44608a9502d6006c32584ef131a07bc32f80dc8037202c3ee8abb0e521a044558fcd0d66359c4a9890b091e2f6c6448f468027006c3ee8953091e004c4a78643008225c2009c01f0026106200fc01312a6006c00f875507da1f742478545004a0bec7c840258eaa23bc3ee848f0a8a0a4c74f82ed07da26d42538789028a203434087dd091e22ac32982e715423a5c3618503071210fc2ee858d0be1005e340890b0fba123c455880b01423a5c72288c10ac2140c222843f0e9e3552009c0130036254c263802480271aec00f83ed00361f744a9801307f605bc150890d16a6208c2638afd0d02005c45586f50132056c1b5856b009d007e00d801f0eaa254c770401f8036254c263801f004b1a0448587dd091e22ac35d8d67032a208472a878d0ac216ec4298931169d007e4a8801b0d0222ac0ca86bb12a6005c2638d43129e3e8419780ca802f006c3ee8953091e1aec6b38035002e1d240128e9f0a261e1c3c284f0802f254c00d803511561aec76a8681032a3e6c485848f00a6254c00d80350d76039428586810fba35144a788ab1daa359c0ca8f9b1216123c1fd8951029a223c243878d114210dc46284cb003e010c4e08017151e2a0c1f483eb05f207ac1a883550a020a5453881f9047e14cc27587a9050a0c0c0ef40538ea2208472a83b70f1a15842dd88a1086e12b46d38b4e80871aec45586811c3e17c47368859050d007e340890b0fba123c00f87750ac210bc75a8852806b1a043ee86bb115613343c6854d1141006e7c8806f006a006c4aa895307f2254402184c909a63682021c95111fe0fe43ea899b00da1f9432580530ec2010c18d40538526398c1f6807f15fa1e2c40682a5096e148c20a805280df00d400d8f9112a201e435d806e80f3254401a87d51f2225544a980070526398c1f6807907f224343f284c70c9601ce57e8b1280df1f547048e4909920fe46d04035806a254c7c8806f12a205941fc801b12aa204c45586bb1e760a4c0398543125216fc47f8df50ed21aec45588130faa131c57e82630462030c45788ab0b7e192c4eb863f03da3ad432f8d2f0f2a2ab433e8ded1c42167a061c78b196603144ee8a77018611ba039c953006a3e44037895102ca006c03940c5915634bc55680c3885219f454c40738b7e0fe43ea84c715fa1d04472886f1d2e2ab44ca878a806b1f544a98a7d1f22006c0378951115636fc4a983f912aa254403982931462202c74b8a471ad2355c6838cdd19922f2456e84c1164e002c63c8bf11552) (ReplayFast.packedGroup 6 0x2f541798cc90e2a00546c58b1f191a31e402a8aa918be3c647ed802d0036013c4aa8953000a002462289a9037e003410780bf1bb200640a088c70d66118c1ab892907ae053414988ab0052378c2c4835b06aa21140d481cd030500b6683804100ce023c5bd83a28033001446389530fe2131c00c841a8037254440588ab002a00140d28009188a26a400687d50d6638740df895319aa2fc456e84c1176602ac5ea82f319921c546c5804f163e323463c80551552317c78c8fdb08c6083c0168cdd12aa221c6318cc91352166c001806719a2339400d402d8b12361c2448ab911d6376400180bf00ce341c020401592a6002400a8854805300243664015800a231c4aa8bf112a6002462281bf15ba13045d980ab17aa0bcc664871517e6221c00687d50d66013c4d484c70fe200a449486f9002a00b400180f3001500b666e8005001231140df80150006019c6688ce516ce35a45238b1f191a2fc463c8add09822ecc02a8aa918be254c0558bd505e63c647ed8c63009e2c9c5e489a91aae28446378f291b06036420f8d5d04de2eec7e780310cd100a64a98921188a0a4c00481bf13520014231802d00661264014878b0cbe14744a882ed1bb2264c07680f1159500c64a88b7b007100563ea80bd16790036004895308c600c400a800518f232345f88953001231140df8add09822ecc0558bd505e63c6405a892d1902019c2db8b1f00aa2aa462f8fdb0b8a2bc466e89551992221c6688ce5001625443858dbf0faa362c00288c70b06013c66e8953001231140df8b2717922ecc4d48bf1163e323463c8add148e188c07a8b6716f61994138800c802b254c004801508c600c200ac80b188a255414986b3001226a44a987d500a6241c48180150676165446f872b0e5a03ec17f80c6802b014c00286b30faa387463c8c8d17e2254c0048c45037e2b742608bb301562f541798f19016a24b464080670b6e2c7c02a8aa918be3f6c2e2895519923344005870b148e35a46378cdd19ca221c14988c7009e071c4d484631aae3ca46c1803701b20d5c20f88df1aba26b4137847517762cf400a4053801222ac35989530faa335426388c71fba291c0ad84631bce014c1c49029070e122402fc54f0d59014e4aa8c79000a32345f88953001231140df8add09822ecc0558bd505e63c6405a892d1902019c2db8cc919a2002c58f80551552317c7ed85c50e16355c3838cdd19ca221c2c18af1009e2c9c5e489a912a2007c5bd8dbf16ce199402f82de8063242c3ee86b31bce3ab45588abb028e2cd424c80290f421cb432484ef00621e9c17f403799ba00144a98009188a06fc5f88bb3016a24b40338cd119ca160c578804f164e2f244d48b1f191a31e456e801f16ce25445bd8dbf0cca09c46af86e704ba00da027c9530012311402789a908c619bc04a404f800a1ac43ea8c45202a00240df891d12a6118c0128a85098e1fc404188e11242231c6818147091210443994015802a3f3a011c6550cba18aa00ac94f12a236fc5bd858315e22d9c5f88add17660d2a009c49900510016002801306ed00160098005161a254c0728005800a00240df895700260292002c0150026160401180150d76341c5f8895115ba13045bd83a309ca2ed41798009011e31e46408c9b044e2aa46428c61038a26a45e480531b1605346df8d690026254c0258cdd17662c9c5f8848f0fba00242318add148e242c34088ab1b9a33647fb8d67009e202c5b387a501be3d943348fb1093a16dc0568ce519a60014807820f065a051c59a864b1bb2156c74280ed0979013e24787dd12161a044558d4b17ea3b546b381950d4610c46cd8074802b004c4a98023002a0024117402392a6004c00485c0802b2fc463c8add098225445bd83a309ca089c5548bb505e632144a98b271792014c6c58dbf0026123c3ee800908c6355c48586810366023c4d48c811766373466c8c9b18c22d9c06f8f650cd23ec400a8d07057a3fdc35d85c50b6e1e044f289f307e5005600489530026014c00a8c7912a22b742608b7b074606cc0478c81164e2fc45d98bc91b7e37345b380df1eca19a47d884e5176a0bcc64d82271552321463089a91aae362c15e86bb19ba17142db8a091422013c011857700c5014e4a883a1029a004c4a98009049a071c0e2826907de254c00988ab0fbe254c00980090d02242c4058ac31156119c24787dd08c61aec6b387811e122f6c752863f04621c22027c951029a083c1d2832d00b60a4c0e281c71b2e02fc194831f040e0c2427380cf07ba0fa41748f731e6609141238c2708ba024a009c0131ecd01064aa8bf31992334466e8ce5110e291c6b480ac800b2ecc4a98b270012118c63c8023201e00145b340138082004c4a9811d129e190c5f584c7049604641064041988a00240e281c71352035462280410025010e2648178808300240e381c5115631244a98beb149600240e381c51892254c0df8beb098e2bf4252892713f63a5c6cd8ab2802731144aa80410086253c00489a9038a071c134833d02da254c19d83991d820f8c14987d512a20e8415a86c500b2262c1c182fd002501063ea8953008229f2021c00912e501064aa8c45008200243ea81c5038e22ac6248a4716b225544a98009188a06fc56e84c1176602ac5ea895116f60e8c2708c791992001c0478cb117e6))) (q (q (ReplayFast.packedGroup 6 0xfe4001833b0016099412f8ac505f625543e8901300ad002e7c8895312a20594002894f071a000c4c5800b04762b6c4a989511f220bec0e281c702ca0fe419d83d7202a2474149880b000a08ec1f1903b071a231c3628ecd0ed6003410780b7176e27dc2e686990ede285441983650ae6228c091805108161ff4032400d800a003401b400b9f2200144a7838d02ca262c1fc833b0d8a25543e8848f009601740058019121a2d4411e8759159d00664a7800504662b1401d846312aa3e4419d838d02ca0fe40978ad70eb2063c5a8815d06be07440be40138526001426387f102760214819846f05da004a005c955121e018a001cf9100060de400c8f9112a6254400383f9000a000c12f8265158a059446386cf013e002c6d1898d0c961bfc3f880ed01e2241475f400b800a3e444a98951000e05941fc826504be2b1426387f1101a247403640038032221c5238d5712a625440038bf115ba13045d980ab16ce136c59082f3020a1dfc6468b27129e36fc7c8800507f2337440588c71ad2383403a8463037e000c0e381c5179239442a5804d079226b423a80b715e200f42c184c70fe219a4042883b1b362fcc0198a11199231bc2098ce500163ca42d28cc301c603f46bf8db904de2eec5bd801c80eb3e444a7895307f20064149854900de0d141a38f91129e254c4a8800707f2295c405816500e7231c2638231002200b2026c00512a625440038bf116ce3e444a7838d07f2202c0b288c71c1a35a41498d571b7e1b141bd85ad003602dc8068c7d0d323e443f88d3b1d7e14741ef401b83322b742608bb30156136c59082f3020a1dfc6468e510a962f244438a4712a62c9c66e8af1007a013426387f1071219a44ee80850a4e20ec7b08b7b1b3611545f983db0066284400d8cc918de33940058bbb1e5209bc6dc8d7f01fa1f6466180e3123a2acc7fd40118fe238344a9864b0c9207b432f8591009a00440c685670b1217fc48a884f08b62b22034ce0d12a61fc40428d9b091e01a2037c95112a6001c7c8816507f2223c002838d118e202c09c8293013e0dec1ec839b073e0f744b0891d1f2225444a9800702ca0fe426387f100da368c19180ed1f5d01b64a985bf2022031c042865f154e1bfa00ccf9107f200144aa801904ca097c562806d138d00664a989551216123c7c88005129e0e344a880071016231c706806f08c6071c0e28019135a02dc01d80110752131c3f88085029100667c8895102ca00144a7838d07f225541bd8adb12a6255448587d1091e1a0c3ba8f9112a2001c1fc8005129e0e340b2837b025e1d646f388c710163834263801907121bec10780b7201a3ddc3258dd9045602742258f2b1c3603c416d406f9f220594002894f071a0fe4463880b1c1a254c4aa890b091e1f442638063068a0d1c52b87f1010a366c034406d92aa1f447c8800500ad01a601986c708aa25dc38f85310a560e242fa82ef0ace1144491891510fe178a031c95500c60dea033c17b091e1f44321840711ee1094218844b0c7a396a031d013025d015605e8e8c80a700142a0404f918e3f746cd880b0c863b0c3488998805f2fac05e8a0317d6259c75987ed0212249c2638005118e1a5c05e8085066227b478e8e65085a0c1c017846e80871dc45f58eb300471fb45f58927098e0f046cf80310d2e280c23080b10046004a020c80b124e231c042804300820bba021c80b124e231c34b808507ca0bbc0cf8797011901063c18012807315a432184c70282050c221852d06e214143e687d7092202bc43a8877144e0bfc6d385b1069100de26387f1010a231c149800510163f746cd80fb05de0e24009849912ee0bb4559845509aa40ca019c48f0362242c26a8f4700e900c634b88c70782249c5018088805f0014022801305da40ca014c8ab10161f5435d80050dc9007e00f8028805b1f5403940299216287200cc7f112aa0064118890b0ea6131c3e8848f010a00bc0148b4f08ce15841c485030d4605d44bb40299166255400c82311216131c3e8848f005e0ea455c8b4f089618fc4208a25005200b2017c60f0c2618343088955091e202c2fa87db005b2554485880b08de17d433f88a50f3e1dd2014c9550ef21dec3d1401f8c860f3200dcb1f1956334a00cc24912a500561de8956801f0be437d400d898e04ea004c22d131a192c37d400592a200244a9807b000a0a240078009801200340864009801a00244a984631156007c06d800d002a22ac359821f1ece254c0048463188a06ec325800d0c22005400c8a0b07c607144d4801b13c61f544a8804301ed007e006866c803306fc23184f51f2a23fc2ac891f091218440dd8d7d169e192c32f856112ca132401784a30fee14ac30e4015801a00244a984630d6622ac18b800d12a622640028b1f191a2fc463c8add098200246228bb300aa2aa462f8953037e02ac5ea82f31e323f6c0068a0b19921c543d98d570032000c0338cd1102a28445b380150d662c9c5e489a908c61f540838e1d12a200c432587990cd23f3c5e587010036291405f8d0701c2107200dc953001a40a40a386b30faa38745f587eb098e126c22a8a4b01f100660048196802b254c0e0800d8012254c231800d129e190c080800d129e254c00f400d801a0024054400d92a200140048c451352013c5f88953037e2b742608bb30156) (ReplayFast.packedGroup 6 0x72a005c95300063e44008800b068a0d1c5f580131d0a005c4a786430ad225440b283a1041e016c4568e711ec6044c00180ea802f3e440058345068e004c7428005000e00442d580030501004e4a984c700061fb400989530082000a005c0050022002c00182248017000c4a98beb000a3e4400882590012001c3f684c712a205941d080b306f6202c4a780491166190c2b489671d1a002c7328eb30d2a073c1838423033e0a4c486868305da2d1a008cf9101ae254c00886431f22259c00b88ad00061fac34b86c5118e3afc0e78e8110162fac1f281171d86254441a85730ee6083c211819d0191005e001804312a500464a9894f002e000c4a8808b0d8a004c03d80110045005e00187eb1f22253c4638697002e2544362871b08ae083c087880b1f22005c002894f12a202dc107815b00063e9c00c8fa31af608b200cc00312a600a47c88005129e005c4a8815b00061fac34b88c70d8a3afc003880b1c6a3b0c259820f0e363eb430a80d2802f254c00186c50046004e3248770801f000c038400b967600d2004c95300063e44015800312a604247c880d712a6002426387d1100a000c3a480051f22015c003800b003d002600380030e9200147c887d100ae253c0ad800900173e44002823b0c150026001801712a5001e4a98009000625543a487d112a63e444a88165000a0fe4003809b121604fc591848f0b42131c2c0801f129e02cc03b8345068e2b1474a800e8013000c4aa89570e9a24040304007800625543a4800312aa254c3fb80450eb600c2001c95311d23e444a98951000e0fe40b280030012002c10780b900323e4419d8165000a0b5c36281c51282004c4638463047604541eb89290526254c2b486430ee622b440582ef0886006c7c8800504e9006e47384c6803325444a9800700163e441fc80090676231c36280031e46368c0738f9107f2131c0e1401392a6259c2318f9107f20cec00288c70c8625543e8848f0af2034434786830466256c562847500cd002600189530c86004c2318009003222b43b9829310161dc41188039009e205a009c0190006254c2b486431f222544003816507f2004c10780b91b4602ec4d68ed30796122404b89531f22254400383f90026083c0b280b91b4602ec4d68ed30006006410d401392a6000c45680090526190c4058771046200e4009401980120a4c4a980030c863e444a8800707f20014005820f016e00447e886c50166231c0c5895312a2001c00580111f220fe47698003001200141c68139041e3f440b2888f079612242488dcd131a05dc0b882930ad222b44058d53109e1a0c43e8cb3095e055c4a98951000e002c0088f9107f23b4c0018009000a0e3409c8165111e0f2c149837b00de046a005c9530006202c26386430fe2231c70680850015004e4a98643118e3834005c00b1b36251a005c4c70fe20214321877100aa1a444f68ec3011a1f343c540098006254c2b4864312aa1f44247890b0bc6131c01340039f2225444a9800707f200144a7800312520fa41f589bd00120cec46380130016083c05b8fd10032097c4a089bb101a014a00ccf91000a253c05b813904760f8c19d838d02ca0fe44c58579001a01aa005c0051f220fe436282d707da0064130826504be2b142bd87d1001500660028f9105ae131c4de83ed067608ec1fc81650d8a15e4005813b20660b1401f87d50ac607447054013800a3e44009826105ea2552009c95312a2000c0028f9100120fe40b2894f12520cec46389550fa2123c26385791f2200141c6880b1fba0d8c07d81fc801b3e441cd8005008d002e3f88f91067628b40128913002500267c88005129e254c4a8800707f2002c0088165016e002412f8ac5131a192c76984c7005900260018005129e25447c88953000e0594004800b07f20044059838d118e1b1409c89bd07d60fa41bd800d1f2200144a7895312a2001c1fc800b002202cc004800307da2c9c5f88bb315ba2d9c26d8bc91b2a2a1c23181c5009900367c8839b02ca00144478da3123629ac07680f101d20c4417083390d320a2c390400b80060034405800a801b00244a9800307da2c9c4a8800717e22f245b38bb315ba136c6ca8a871aae35a4494894f1b7e3e441fc880b118e03ec7c3801a80173e4426389290fe2231c53d80fb031a0e2432f89770e2611e45294009800624a47c88005129e25444a9800702ca0fe44aa848f1216002c10780b700223f44463821712a63e44002894f07f200440598165071a231c362820f12aa242c24787d10ec6202c1bd8a7b01f624e402e86830ef2002437d84630c923e44002838d12a61fc411883890986017a005c95512a625440038003129e3e44002816507f20034059880b0776002a006c955098e254c485880b118e01a2001cf91000a253c1c6895102ca0fe400182d701660d141a3800d037e071c5628aa500b2075c0e888fb02b204940948137026639ba006c9511f22254c00383f9000a000c16b894f0166208c008800d052605942a4807280233e441a3834507f20014043400d9f2200144a7895107f2000c0598347068a0b5c1d0838d02ca00340df81c7158a2a9402c81d703a239bc048812702b100364a98951000e253c00280031f220fe40b282d712aa02cc411800b8462131c4a9890b091e231c7ee801104863cc2001cf91000a)) (q (ReplayFast.packedGroup 2 0x1c13c800300162544463895317d6001c00882ad038e0714004400d92a63e444a785690c86000c3f58697118e3afc5f58011055a118c006888d001e280a006c003056d00267c88005070a05944c5839f000e04e419d823b07c600244a9800305260054168800d13ee07cc0d180b7007600bc4cb40118006) (ReplayFast.packedGroup 1 0x3254c001800112a1000e0018f9112a600ac00289530212000a002cf9100160014060800300161b140038927001a00147c8800b0006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 16, ReplayFast.get4 done.1 0] = [0x40008a00800a000008040006000000000000040008000000810000000000000, 0x40008a00800a00000804000a000000000000040008000000810000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008a00800a000008040006000000000000040008000000810000000000000, 0x40008a00800a00000804000a000000000000040008000000810000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 16
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800a000008040006000000000000040008000000810000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a00800a000008040006000000000000040008000000810000000000000 (by simp)
  refine peel_all [52, 59, 87, 102, 157, 158, 174, 183, 205, 207, 219, 229, 231, 235, 250] 0x40008a00800a000008040006000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800a00000804000a000000000000040008000000810000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a00800a00000804000a000000000000040008000000810000000000000 (by simp)
  refine peel_all [52, 59, 87, 102, 157, 159, 174, 183, 205, 207, 219, 229, 231, 235, 250] 0x40008a00800a00000804000a000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
