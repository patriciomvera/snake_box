import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdd5b324a)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xda19416825)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728e3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x2023846f8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12589a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15226444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xd619431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21a433829) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f42e83d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62744d81b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x116a2b)) (.fork (leaf 0xde1ac2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1a432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x18628c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc024e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232463889)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdedb624c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436831) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11d88a)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1be2844f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466851)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5388)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x19222424809)) (.fork (leaf 0x10e195) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61ec39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2022043c871) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5d64234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x103133) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb8d6a236)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1422744d895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2ec568ab)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12681c)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb0d5a2b2)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5d03a)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x108a0f) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbdd742e6)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee35c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233464851)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121892)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe5dc4250)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec39863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021fc3d877) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x106605262))) (.fork (.fork (leaf 0x10813d) (leaf 0x20230440841)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x5602c)) (.fork (leaf 0x12223c46889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbbd702de)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6989b)) (.fork (leaf 0xf61bc3584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1be2fc4f897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021f43a85d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469853)) (.fork (leaf 0xda19422825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x114a27)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb2d5e2ba)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2844f88f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdcdb224a)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466851)) (.fork (leaf 0xea1a432825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfa1d432855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc638a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x20220438841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c470881)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10815d) (leaf 0xeddd4254)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8569236)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea35469855)) (.fork (leaf 0xde1a433847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc8589310)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1a432845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122894)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738e3)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x13a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x5b036)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xca18c22825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121812)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1288a0)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x12222408809)) (.fork (leaf 0x16a2744a815) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe05b924c)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1722dc1c837)) (.fork (leaf 0x17627c4d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744680d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x11718f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1181df)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xba56d236)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xce19431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61dc39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1be27c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43d83d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1d436865) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62744d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c336)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4b81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466891)) (.fork (leaf 0x1ca1b434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xce595242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23346588d)) (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043c841) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb6565234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e470881)) (.fork (leaf 0x13e2444788b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xed5d3254)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb956b236)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239471865)) (.fork (leaf 0xea1cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10a17b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12689c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1b432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd159b244)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb155b2b4)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x6a054)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c436851) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11d80a)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c234466891)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722844c889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcd593242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba36c6a8d3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11e23445883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb5563234)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbc5712e0)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12581a)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1a432863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee15c1b817)) (.fork (leaf 0x117197) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xd619431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433849) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e27c4b81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43685d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ef)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842e821) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb2362)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d434865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcf597242)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8d3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c7250)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da394568a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd65a5348)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x20238460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148860))) (.fork (.fork (leaf 0x10915d) (leaf 0xee5d5254)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a210cc17704320ba2185c59705ca28520e4c1c9141d0c1e509878b159e1e0a174c2e914250c160a8818c860711f453c847e860305d428181ca84af095c50a425384a6285217fc49914fe126a17eca130ea627143c042f190fa0632176c32314fa0c7a12dca15050e096a174c75305b50b9e12d8a1485cb282433642e385da0b9c0c542e1810e18d450b42df88f2120405184a5031d0b7650781750a060822151c2f305450b6e50989c70f010b660cb874b0dde1baa16bc17509250b564d4899485a70574168c3af0756063a15fc1c3141d0af64e989a312ce27a2155c9a9135a0dca154c99b15be265a153c923124a0632152c8f911fa28a2151c2ef03150a860918125031d0a7e1ad835903150a761a8834f03150a6e194832f031d0a667578ebe841f083c6864297841e342a14ac20f1a110a361078d068517083c68241b38366307a144c1b318390a160d98c1a850706cc60c427b8366305a0bcc179182109e60bc8c0e84ef05e4606426782f2302a132c179181106ee0dd8bf284c306ec5f8425f83762fba12ac1bb17d909460dd8bea849b002c5f1424784062e2a122c203171108fe1018b86847b080c5c24237827e2da20f7c1ef16b108be0f78b5683e307c45a5420583e22d220decb3b040a06f45964221840a2ca210fca030c6d05865008160843b026410dc40f0229085e17584da842b1404166831a8427347c1678d20841f34040008d02841b2fd437d8bf684171e3c3c887930f2a064442b885b145108260df8a0e80570454015811a83f7020c03e41e9868a0eac15f83a283cf2d845b181df8c6628420ddcbe7032e2fa20bccc05180e05de507817702f2284c3818a1883732fd45318bf68367304c0cd8c1481ab19bc06a8a14821f2f4c5e88ba514ba2e9a083c1071779002e0058bcd177a069c00581e504062f340878b7b17162e740058203027e2f340878bcf17662ed45d28ba717322e241048b78834f2e3c52c410f977a2dc45268b728017082c0878203171a07945bf81fb16de07bc5af81b9036606ec0ef81e7034e002c75e8ebb15dd002e0058afc834f069c58541e783ce2c520efc1df164506ee0dd8b32836706cc5a141b983d22d42087c20303ca04fc0f781f117422e8c5c78b8b16f62df45b88b6b16b22d2c08781bd03722cac5968b271636050c58c410f96762cd4087420b8406079409f8bb717722e945d38207173a2e2c5be820996d22d845238b62840f2e9c5d28b8f14a908161028b1703262c62102c1b91635080e5c081991705079609f81fb16d904fe101820503ca06f40dc8b3d167e2cdc5958b2d164e2c6c09f8b18840b07c45a6420383de2d6a0fdc1fb03e207a45a741fb83de2d720f8cb4500062d1a0f7cb53032a2d520f4c1b303ca2d020d9c1bb03662cc20ddc1df03762c820efc1e703be2c4a0f3c1e703d23aec75c8aec83d3002c57d41e7834e2c220f2c1b3037a2cba0d9c1bb03662c7a0ddc1df03762c420efc1df03ca3ae475b8aea83cb002c57c41df834e2c1a0dec1b303722c720d9c1bb03662c3a0ddc1bb037a3adc75a8ae8837b002c57b41bb834e2c120dcc1b3161a06e40dd8eb31d622b920ddc00b15e506e60d38b00836706cc0dc8eb51d662b9a0dcc00b15e906ce58181a7940a2bfa005ca0115e100260048a9f001506960048a9d0015068e0048a9b001506860048a99001506760048a8f0015001e0048a75001500160028a39000d066e0028a37000d06660028a35000d000e0028a33000d00060008a310005065e0008a2f000506560008a2d0005064e0008a2b000506465038a031449063e5028a01144506365018a071441062e5008a05143d062648b800a830f243c0054185905e001a0c1c829000d0606404800282ff2014001417d8e1e001a0bdc70d000d05ce384800682d31c1c00341638e0a001a0adc6e3000505463708002829f194c003414d8c42000a0a5c61f000d052630e8006828f186400341458c2e001a0a1c5d9000504fe2eb8002827b000c2e480008277000c2e380008273000c2e28000826f000c2e18000825b000c2e080008227000c2df800081f300242de800a81ef00242dd800a81eb16ac00440f38b060022078c51d001103be28d800881db145c00440eb88420022073c41b00110396171800481c70b7c00240e185b6001206fc2d90009037616b800481b30b5400240d785a60012068c2d100090336154800081930a9400040c585460002060c29d001102c614d8008815f0a6400440ad852e0022055c295001102a60c98004814f064400240a5831e0012051c18d000902860c48004813f061c002409d830a0012048c1830009022e0c0800481030544000407b829e000203cc14d000101de0a5800080eb02c40024073815e0012038c0ad000901be055800480d702a40024069814e0012033c0a500090196051800480c702840024061813e001202fc07b00010176035800480b701a4002405980ce0012023c06500090106031800480770184002403580be0012016c05d000900ae02d8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d2c24743b58c8e026c31f83b482a7065c0b78152880b370c6e284050891111650c856d0889105600084148a1f065c215815902a5024e0ca80b5012601f21c6c19707190f3e25383ce8a1b0654041834900f914160cb817102a513f64e18a19138e272416b8a1285270a4c50d44f9874229fc1d144f780c601cc1cf44f5874a292c1cf44f395722362277ca110ee62aac3b8436386c60472059c1990165124e2498a1889db1e2450944eb8f0a284a271c76f142113863b68a1089b71e1c50944d98f06284a26bc0070ffd0dce1b98a1689ab000440544d392822862268c9451431132e0d285b281ff03fc50444c18d0e2822156c001055912ee04d8a070c9512de0cb815286e30dc450b437586ea285a1bbc377142d0dee1bd8a1686f30de450b44b183361c42257c19500f9040e0818a0881f703ec50440fd81fa2822080c101141112b60c9802e838b07145074495892a286224ec49d1431126e24d8a188933126450c41a1834214820e0c1c1141d06c60d88a0c835706ac506406d800601b20d6c1ad141906be0d78a0c8957136450d449f89a6286a24bc4d71435124626a8a1a891f065c3754225844a284a113c227142508a61148a1289171c8c50644898e562832243c725141912160d289e888bb1f0c50a425f8ed6284212cc259142908fe00485b683e312ac2578a26807f00fc2fa8a0c834f097c0d38bdb17a62f4411f81a717b6043c5e88bd317ba1b345de8bc1175607c45c780d4847f282409541a788ba08fc5de81a7090e117424281f1175a2e4c11e841703ce08bc102805704422c9451e8b26890f11745048ba7175612140f841a7974a2eac0d381f0890b2e3c05e40279b86009c6e241a98352283223bc2f505f2062a23aca190aee28640ba81b288e7283c0b7820888e3283c0b581cd039111ae218818a88d300242c985b68603017401a830088cf0c6c18f82c100b6063a230ca1b09b22a1c26b405780ae2ce211fc23f17890c4e1898e8288bf0c4c740445d847e2f1a0f3c1e716c9105e20b8b7488ab284c04c828f0445114e50887930edd0cc66b883311ae5114665487971955058e5088a130f221dcc0b18788889f370c4538dc4889b339c1038ce4889732dc65c8ca9195632745398c94889322c451444478f02284a222c2cd09390ffe0ba849a838f071c50743cb82e2283a16dc9a3134228a2149c4d915061342126ca130c8e0b6a122c50909b908de2f48846840f0a4c5074203840207fc0c541e58796229c50b41bb885a139c23c41b9892e28620d9c51107fd05e62518302827f21ac433818c820f0464525811e820b0eb41d48a2681b735c41a08d72801706e422281b302f207bc60181bb048a08dc005813f03ca080c5f18bd117ca2e3c1038105171e2f4c5e88b6116c6036c3428a08820b2da45be8107171e2f445b88104820f2e2c5bc8b89173e2ecc0838bc8846f08dc5cc824d021e2eba122c24d021e09145d98bcb00162f92222cc21185506e661f8c3d088a30b40dc8c2e888b07bc5ff8279051209866108c2883df0984222823f179607bc1228bb4888b2f8411f8bc5177a2f7c5e98a5f17a108fe0f78bb1175e081c0f8c1bd172907be0de8237173506f611f8445088e07bc0f880570379111e0f38b66888b105c5bb4057941e2cdc02b8b34885333cc0038cf4884f34b40028d2e884734ec17d8d3c884337cc2088df4883f394c1e98e54883b3a7c0d28ea0848f3a9c0048ea8848b08dc5cf8247082e07945bd4237848a10740f38236883b105c5bc41e796c228445b181e705c22822111c2231425106e50889a70df21daa20cca0f03a2012415f441796e2026c5b941c397a22f4c36e86d7032106fe50781bf0122070a20ac2c705ea0ab2209c77114211036508817302c61db2202cdc31b8a0dbc45a8a16845708ac50942179436140410b4401873603641d043ff859a124a1fec72714190fee20783f380a20c6a1f7c4e109da289a1f6c4e9085e11e21f4c4a5094e063a061c0bf0186062a1f3c4450886062a1f1c85510be064217dc2fb14350f864468a1687bb38dc4a78e3887b322cc45b819087af2aec46c43d58abe0aec496847a87a713ac50d43cf82ba0c0a1e3c2fb09ad0ef650d84d9150a134a1ddca19058a12941dcc49d14ce125a1dac11f0322001415043b3941e0d54284832b063606fc06b8091031d0bc643f82f0876320d40c643939d0a15f474343139cfa39fc18989ab142d0ba62808392804f22bc4558190804b283c013802505d2011c1aa8a1a874f316c6384393859a0c9a174c027008e0094174434d9122285a174ca0f14f60d3450d417d93720ba20b4ca13141a05a40be8788871b1bc437543899436134454984d4869f286c280834e870b134450d437f9cce0684734436f9b860ec46e2436d9c6e38e44ab895903210da6147811e86c7292408c43619b2a36aa0cecdff033a38021a9ce8906a50d76143811886b31e2c5094357942a19b21aac509063d068e0d18e9286a7068c748432d865a285a182c9bf136e28a20c0c18106090d3e21284d082fb05f40bd872282d305a4506434d8a120c82197c32b14350cb61bb8a7906f10cae5078509057d0c660d08318865338dc2548e388633137c25084f70a410c4e73e855f1cfd068e74681a31d1d05a60b181690e450c462808a18861f0a9c4c942e99382)) (q (ReplayFast.packedGroup 6 0x177c4274337866e063a309c4df144d184650a827f04a50e061c183810771183e71f8e410652389c716460d9c5a38ea305cc5503c6315a304ca1902da129c17f4607988609520deca110f2618bc0de44e194221f5c3c784ee83cf368c6db8dca837b28442708abd09c5043e0de810f03cd13de14c803f00ad03ee62a873118ad00ee07f80fb09ee00ec0c7460581fe00ec07d4603942e02141d7832c83ab31540ea8c568783370c1e08dc4836328340c7859f006e06c20dcca19037229f424d4601941a1bd439884888bff026c22345fd98fe321a2fdc2cf0749100608e84010541095e143825687b3370c1ec8dc482e7136c0b984468bf3284437a87d7082517de40e81468beb07cc0fa818a8bdb17b42748a0c8bdb17bc4b485c28bd72854131825684d728443c8826a8bcf286471483290b0638bc71f85cc8bcb343c15d8d108af7270c2bd8a1887f3379c1fc8de88b93343c40e8d108947128c2e445e3903624ba2ecc78f0bb1178640b884f030a0d322efcaa5109916e650987910b7109ae508826b04c6104c37a8a0c8bbb123c0c645db850e04522ecc7951451175e6dd8dce80ff01fc25745d59b9e377a2e9ca1b05ee16ea2e8ca15050e094a0a2c487028a12222e7ce2f1c7d07960f2818e8b9b108414b81a30a4e09841a982888b9707c40c745c98942289a2e3c793032117166438c9c8b872124569884a8b831e4c31f84da8b7f1e442764147908e051c42745bd943613a41de45bb943614241c2455f936a157c50b4227942e18bc2d7414f84be053c2094225844a299411345b98dfe13b20d8ca0d035629840d845b7942e0adc1d5837a8b6b1c54389818c8b6705c425b45b1942e18ac4d985ae871b1c4c1c645af942e206c1f0421f942e021c10f45ad902a13521acc3591586136a2d5c55f0aae266202cc04100b204020ebc1d703ba0b42043c08703bf077c504422b942608a4527822a88d710bc23545a99432271450945a785620ab22d2c15d035d168e15982ac888307340e882d0887f110421f818a8b3f07340e8818e87730ee450c4537806612b21fcc3f911e6285a290c91f1242063228fcdcf1ba20dbc6db8d991b450f8650b88e107c1085e2738a1b084a085a15eca190946159424e41a591ca06943ed82bc820728240818a4501f9147627382eb092d146e6cf8db88a33367c6d945179aee3632109c2131ac114566a68d60885335346b344238852108a226ccaf1989109e0fd8c98883f320c64c441d9906327a0cac19518e102fe05f8c4c85c730cc626428b817e311a12acc33188d0886110844d1af1088610984271ac5084e109822104aa0a2c68b42138426353a110c27b0442148466e427b84a2147c663425184a21474658425183f6146c64d41fb83f6146464241fb832a145c6394195832a107c62e4195817e09ec6244193832a004c14e81fa817f09941288c34805f003c006819300a20b8c017407d832a02fc04181f500f9086604d82070431105e3ed81a511de259c4d889e886ff278c31c41658a2a05920dec1bd0a6d079e0de8bc103ce10745ec4265837a099420b8bc286270dfc189452b86fe14aa210c4210a55166671a8e448b1338cc72245859c6a390a2c1ce331c85160670a8e248aff385471145759bc60a322b8cdbf1ba915a66e08dd28acf36fc6e945619b2a36b22accd6d1b05154e6b78d848aa30a0c6ac420f99a2083a2a5ccd3041d15266538cba8a8f329465d4545994e32f22a1cc79191d002e0058c688a83002c6334537978209920dec537037a2e5a29bcb931759091e74b824685133a5412342799d2e3a6a130ce951d35069e0d38c50840b069c627400b834e002c62941ef840a30da0d3c53704c20a2413c81a703de300229bc205187514ce1028c38848f3a6412341a39d16068a189ce7b062514ae73c831288bf39dc22f45279cea117a1bfce5106fd1086727837e852f392c14b42959c920a52146cdf105190a166f78284833b37b40ce84211bf106760ce8e04889b357c213c2131a950a0e68e828284ef346c13b42679a32099a211cd1504a9084e1458423084e344c1098d22884f109c6984423884634fa107cce3041d08f6670823c845f337c117442999b60882145c521051610a466c844d19d110a62148cf68a43330c28fccad0a3b325c28dcc810a3331bc28bcc59083f311413dc251186109965eb81e684a3107420f827b04ca2fe45ea8250883f3084611441d977e105e5c98ba880af2c9c02b4299964a015a123c299048e10747524247848e3ab214cc299082e10747514417848e3aaa1bfc37f1cca107c72d437f86fe39ba14bc2971cc6107c72c429786fe39b214ac2951cc2107c72b429586fe39aa146c28d084237f2146c19d1c110a1614284211bf50a160ce8e0685070a0c14282131a550a162138d388507108c6a3427784ee0a0c1098d288507109c69b427788463512133c26704ee084c6934277884e34d2133c4231a85095612a826704263492133c4271a6509562118d40841f083c12a844d19e109562148cfe847b0a5c11e844d19dd08f62148cfc845f0a54117844d19d908be2148cfa84430a34110844d19d508862148cf8840b081414281a717fa09da102cc21184d079e0f3828304ce09545fd41e79842309202bc23d082e079c11782050442015a289ce5d0a16397a224c9210de6) (ReplayFast.packedGroup 6 0xe1e16784f486cb1a040cb867f031a19b450482bb10260c7a1aac3a114f60e7a18fca1706f629141ba4319904617ea170ca170572285c1fa837a83bf01541aa41a1941e16b40b7ca0f009a142418f805d065503b6025836281cb0b840ef40ad8e8e26a44cf40878ea627144cf40298052285c2cb8a1513c214b429d86810cfe021c1538a1110d228543a389a9133e271450980ad08aa283a056c16f141d02ae025811c810f14d42968625143205c4507405982e2124a023c9a904bd01060018190805300a42848a0e8077208c26a402b934e267a014c0ad010e165c50a89e10b0e163c29285350a5a14ec29c849705d6125c0768a0d01ca00ac16882fb032e28542f986810cfe063402086790cda282416880ef0cfe1a0434183ab12ca205410682cf070e016401d8101007e00a402388470c3623840d0846306e101060208365057619e4077867f0d021a0c33680590c0a040401480470c360c6450c82a709aa0b3c1c74041942a1a0c3368479090201dc02080aa871f103c18e438791d20f44427804b06820c72015c2d1142a0e3c1c386830cf203bc015811d147e283a0f6c66d0d0603bc0f541c5923e07b20a0c8230281055650781c5147e071a072c0e5096e028450781c5038e28fa076c49705f628441ab815501da196c5048037142a1d1c0cb80770ca606b450c85f30d0219fc32b818d054e0d9423c89a70df2205410689650cb2267a32dc159096d05560aa82d101ca12da32cc933125d195e34180ef01fd16b602a83b283db20d42d641eb941200e41fa81008283209424940ed83d607b408240ad8b2e28542c3858f0a6a14ec2638141096e0eb407680f90cda1a0c33c8a090ca2195c05080ad05a200b40834657838e09f450740ed89be0412020c04100520712075c0eb01da289a0a0c0e505a2195c26f81408caf2854504866c8cab23a447083728b530634153882306cf20d426a40598cda1a0c02c40e582ce283a057c07702a605c42d44087815e13a405785970b0e163c29285350a762854506854106d6021c32a84df01ca28540a082e481cb106c072815705a1039625b847b01ca0d9a266c28f041105060828141142a1a0c33c8105099a012450744cd820e09f45074367813e063a07ec321064a2902057c36b010e165c50a85250a6a14ec32a865b0a6a02bc2cb8a150caa0d9c1b580870b0e163c2928535099a284432b8a090d06049407e8659083611e424080770156010401481c4815f02bc24b465b8cb628342a0841b08f212040ab864e8cb7055425b82d102ce283a0aac15505a103c648c89c3133d03be3368125141102be2848a0e815703cc5048125020602bc055865b01de03c232dca2701d603c2055c0ab038d03c6025806c815f03c405781048cb328245068037020609b40ac81ad03da041207eca090f961f44506803701f9195e50a866c8cab1d1c508465382e2283a30dc10701560412031c11900c604522f9c68105e106164278147030a06420fcc5f303f2284a203c9c51325031e1a180c7080e186a155c2b9055519460938129144d169e1a282cb0b4d193e072818e8a1b025c286464b8b42165c4ca430f938a0c3a2f3c26509a10dc650b837115120dca1e8c8e908220f4446c45cd815e02ac15f45cb9432124c24e80910b9515d622e8aba841b14842d641ef841a310c5078a0d185e07540f78c4b18bd0a6614c85e68a670a642e643f987f215d214ac299052906761fc819c8847083429942678b92108a128c5c904cd015e106805704a2332a13bc5c904ed15462e48550840b08341024581841a07ba05fc057041a02fa0d3c20d034d084e02b820d0b92084a213c20d00ae109a110c057041a17241108d8c8517015c106828a84f7083402b827a832b083402b819484cb083402b8264821f083402b810e83f7083402b81fb193d150e005854288430a64210431385320c4a295c2990a550a5e14c829689ef13dc2c0457f89ee15fa142c3f905090a361fc8de50519192627b8e108c8f13dc70942bb903a0aec50b4229943205d41144645889631f46434051881e046c08c809500a2062a07fc101147603fa321c50302e208221c2ca1b0a120e12170c2e1142119063a989c7132518f63a98a128c772f4c3668bd083cf285c6cd836f03cd18e650a827f04b118de02b820d18860652173ca1504c60b9a31acd5d1afe36041988d651a923542319cd7b1afa0cc46a485148c5f0a64718860f0b3214ac14b86298346149c1a986288c4f136456384468be71d0450845e58f2618f427544b5929e12d450c45418f962842005c20d0a82179462085130c4e002a2f2c2050015144e0ea8c2c89ef286c70584331c1908365fa8bf709ee083450844f782be283214cc5131435015e02b84f7141217cc14c45c98b92179450b43f99bd2379c1fc88f7141118a674e82468c4f07bc0d345eb942a02e414385ea85db0f8c176462594320b34311c501092506ce0d98a188b4b07342d246218c0616dc0c7461f858a0eac27a461d901a207c26a44d197a604ac5e841838306134230dc3eb07c9186633a8677031917862f08a168bef23842fb45c18b82284a30bc0510c2b00c425645bf938e15e41d24045804a011425644e38566158a0bdc25f02f6138a2b1c2c9055910365088a13081a16fa269c3e905fd060e0c184d28a9f158c2a7854c8bbf))) (q (q (ReplayFast.packedGroup 6 0x2c63c8c9083470e4c0d1435387260d4a371c65b1b211b863688c768dbf1b4463a46dd8cb6364a2e3c7910b8d1b6e0ac84b68db3057c12f42218da2196c3508d5d044118a61c9852b0c511b5e0038a268d2b0d1c34a46d58da21a8414583a70a260652341c9a70d05016e039805b0cd11b4e40d834c889721a434343938726112c50c8e85139e3a1a1c9c3931425112e74285791d0d0766651844a83af075c0ec810484731e5c11c8a128da331ac0fc8c6c8c8b284c64a8ca10c891b3e6b888551ae511363298e2e80730fd401c41bb857206ea04bc44d04cd01f604b834900f900e601c83088d9b103c02a850905d60c6a2f3c50905ee0c6a2ddc2fb0b75099635082650bcd1a865c780bc8b93322464e86a083f307e42e48a148c9b238409f84f284470264111463b876635a21b3c87306cd0dfe1bf864c831b1d0c3a2818c84cb0994087863b17790d3650b88e106991246278849080b3286421f82cd00b106a6506803103511b2e0c782b705bd1af650481250d791b261178cb319911b1e1a2818a873b0e6c544839c8d8b079c0ce4691811e063a0bdc45302f50dee0ac847880df0dcc037837a845f1a4411742678d22099a11ec6910479152e348854a841f1a4410742138d22084a110c69104411b0e4e3873f13250de650b818f05a20ad41bc46c1942a09fc12946bf94320b34222809f092515562aa84ca8d7b282401b81028d770d2c4368a16873f21d41cf46b99436109435bc4e9092d1ad638081770966283a359c3a500ce0e6a358c56d0af2266a357c2f70d5b14241c446359ad618d216ac86905a91aae02a85da8d53276c43a89928bfb32dc22584510bf91a9602a81068c730f041ec800307d112d64d38a1080ef01dc25a818e886710cc50d4611942a18e452986108d47315439a8c568d4332d463e841e808338dc71c89590081036e6b88d7301b60cda0afc15f14211a7e00281908c47286431185010d3b027c24e428181461202111c2810445188e3118a18810f276c0434325811a047a190c32514820c8234dcd7107c635ca34cc51100aa0c6a34bc701091d0b5e50c851105ad1a560f089928d27157c2ab899a8d23335c1388cd4834f069c6218c4a8cb736246c3834b10da285a020ce37008238e2323ca11134e097a2eec5210bb9185e2af85231335038647088e906ca03841b942d7943215bc16b461588ba232a006c6570019174e04d82cf1142103c1cd45c98e9228420e9c1d3039e289a24aca19036614441668a9109290f9610183e5096d05ee0bd81908aff204c09f84d48a33284c4e2873f0b72171c276413b800204ec10185f50cb6284a227cdcb1b9a113c6d7851883c30d2c4348a1683b307640f082d08a93286c2ce85d28a8b15242a28ca91956328464a8a73192513de6b8885d1ae50a3614684f684a30a342bf422f845e0942102c20518c5069e0d38c6489ef191c27b42838c8e388213bc2770b920a0c6ad45e584ee355a1d9c2771aa90a166f0828484e30ecc50887df04e228221d9ca0d0fba28420b7c16f076515ee50481250cae0402106c13b04190b1e23b818b08d60b1a056c869015914d629a8a1a85c3157c17045758aea2852057c07b015d08a64e38a13138615ec11445a58b4a283229bc5e51425147605b861687ff147450d42f385e614da0c9ca190ade0ffa006c00d0325158e17a85628b4f013c30a42ef85de10ec2d341c590fa0712020c4c5008116ce21783450566105212cc259142910f621e85b28d1f1d0c3778713091d085e10b8a1a85c7108c171464b8c96286a346c9990d17168450d46278c4e284a344c9c31339045e08e8a57022d1a1e4d489988d0b271c4cc46838e8e2652056c9db0159158e21d85628cfb377c142405380a612b2242ca090066040221bc6f3091d10d64d8848488171cfc1cf43e5886a10dc0c540d588160f92067c0cb019e062a05ec0bd01aa282233ac11b147e04721fcc3f90afd185605b86148ce719cc33a8a26823f046c520811e8c93372c0cec6491bb606721aec05506b90e5e1cb8dae844b0894509467b97a62f4409745d59b7617541424677857613521b6c32906da286233acd71067e35ca339cd73067635c21c8c3911b5d19be207805502390ec641b83b08c0b1814507459b8b36278450a412b82561b5c504455f8abe284207fc0ff141119a6071818e8ccb284c6498451193a32ca2f3ca09174e179a331c8d91569126e24980dd0935184e4398877031907c6093812903e20a822d1c4e50c25112e65c844b1926327212cc25914a6094a163c2c7068a168a061c18b018612b232ec0cb0cb1196e39f830e82bf057c37d8a0c8cb302542574657816a02dc0c540418952130c50c818f12ae0102329c6471c3d186e16684f48c0b142410445fb94ee0dda29ac5090a3912ce50c850309250f2e50c8503093501de259894f143100a629685350b2e00a403b83ca8b5b1a0433f818c88c7285c15b831e8797165c29a853b06220f2c50a867e87970a9c50c85b3141d0e3e08a8a51022d0d9647488e106ed0c4650a868080ef2854340867f054e01dc31240298a7214b40148597142a065c2f986810cfe063429a852506ca0e3c231831110460f2c50c44638a7214942cb8a150052065c2f986810cfe06341b2883509a90e7e4e3899e871f0e1c41a84d486230e1c0a088230621) (ReplayFast.packedGroup 6 0x85450c423d851e284a11bc7530d09076e0ed818e830f1d1c3434167906e08da09fc62f0229015e38f82fb05ee0b940b387150e26015c11089db0c99015e38f82fb05d60bdc47081670e261c5409f83d70822310c284842d14220b946eb8c7d1426324c152805714221ce415d88e10bbe1c4c38a813f07ae061c3e5864d120227844ea83bd07a617dc1f2884680af2ef402a84d1021e129c2118c4b067e321c3328057017a19fc2d685390a5a08f404a808f09c108f633a839b05420b3c30482a704ed015e6a48a1108a231f40878423034e322c6508cb7047a0ecc2a185470a9635746b485531b5e1ce46218e47057623842ef87cb0b7a0ef461683d308ae11bc2fb88471c6e385c2f887190e2e2e9c277841d18ae1e44367885500ae099c1ec8d7f063a35442a885150ac20b3438285170ace389c6dd83f9086913860148476886b160c4ed840487cb1c64277841d10a617620b3c2e502ce088433c416793b6284438f82e505f2142433c8055081e059c05c82870d4a1aac04a847702ae129c1504167881e284c39c87cb08ba02f410384a70989055e0ab816707c90a9647e88f914221f2c39c82a50e36259c4b086d6854b284439c82bb11c2177c3e585f7108e1c6427084ef083a1e54429843505491c7e2848731152e015420787330e2a1c4c24b8457088a1c7c33f85ad04ee0a9a399c5090cf2015420780d10e62165c50887330e72284c11082e48e67103c02a89e10f961424336845d017a282410384c48e6314241c442dd851e0b72306ca191c520ca4306443593aa10d2396c3d3092d1cae04f80a702a91ca60bb82088e4f1f2c508460787ce137219fc6070a261bb219dc055067e0cec19846bf943215b435f422180aa0a3c11047259c8e0a5a391c16d07951c860b681ca89b313642758acd14251c7e167831a848b13c4122460785c6181c36f471d854e00ea262c1bf09891c4647083b107b5037e06884c480b328642b6805881a3034406f8326864b048c19241b983722862253c0d101be0c720dcc16d094e06e2386c7530a421c32227c0d101be0c82110c40f044110166d7844f0a3e06741428404851331f4643828914211c3e4cc8ae313291ba655b845c8dbb32cc11e4673821e09945de865f174d0d661ac8a128a17142c50d44f7941e142450d44279422109c2288096800f13dc0038672877f10b42de41af9b8a0efc0d744f999261ba45094247812a13e20d1c1a3048d1a6e2848a0e8aab0a9c0434533938602b449289230b5909761288db70b0614ca0fec0b904b9035605d80d48337066c34d409383fa024a137c26f0aa9107639c85c709dd0a2620e822e816b02d436e426184c20a22386c9db134a0e7a136c26d02051c2e332864e84bb098c12e4709821e095237ecd7f0dc114ce2998dcb0dfa38fa374ca1118fa114437447079a921542371c919010d1b7604a811c8aff36f46e7455188521b8c6ae8514811b02341c7427b850638bc1948e3f0b3209ea02cc013001e01621f2c01700260f92006c013002a003213bc835027a15fa107c20f04ed152e2a5855084f3083c2a841a3834609e2130c1a304c1158636e85608e0b1b746d446e18dba369a102c2050dc1069e0d386e0847b333c11e46df98c21b7a2bec5791432273c2be8a12827704dc09d46ff8dfe285a357c6af14351b9621985a10955083609b820c84e709c4139465f8cbe285217fc91d0dc900be05b802e815f0bfc50c4081810202ba321c643141d0e363a7891d0e020e320b0c15f02c1113e22781e68e0700dc09281d1009201b22e4c4bd097e0a82198c6510662289a076c12501d91316150811886a7131471b422f86a6172202bc057045d1b5e2ec84ee8b9f160c2e744058ca6386c7178e2d1c7e38ec14b8294876f1af416841af876e1b5c20241ad835e28ec0d641ef83de1b7a371cd7d0dc518be103845c88bf0a8433a42998ca60a621a9c62f196504d65e9813517a10a5618982950346117c13c8353048d0d6e207835a8dff205c459834c8cb31204530847a84bb0a1c12e419b8336036a317c45119290f760418658839f38bc1c985991c36385c1ee862e8357073c0d546e58e761b9237ece2f050a194a334cccd0479017602e86688ddb317c36f435b86b61bb210ec28f04390f6e20883db07ad1bee47084f28ddb02541cd44c5898a38e2258c79109610e9e1d38c888dd70e9c20f44f79ae235cc27b885914511ba620f80968dcf35ec3718da28c6718cc3714305860a267a0e1c0050385193e664822e874b0e94359864e8c5f38fc13dc2970c51099e13d82668b9f173c29944c5898613140c7444f9b4a36dc227862f1b9506ae13681aa8dcb1c0421b46d9811e19d2179c04f016e0bca198c27d02310a7e14f818a805f00cc017422181320e3a109c2130442145c1988d488da3145428b42238446284a23ec48108fa157c36c46a18ca2041a319cd5d1aa635943194199833206421dbcdc3076e371232dc15f035d18be1b78d98853f0a7c20a45278a4e0d4a1c9c3930c5d18de36886a10c6d0a661c982988a670e4c29945178cb6145a02bc6a10da2015a2b0c65b0ac10d8632d8360817f1a8405f42138d421b4410944278d421b44213428b8d420a2a13dc6a10da209ea0cac6a10da20652087c6a1021d0e9e36883a683f71b4435081fa8a871b442a1400b8da2)) (q (ReplayFast.packedGroup 6 0x285c1e3803b041a026c006821588ee11ba106ca15098a081c147862714261c042d6415b942a249449185ac813f01bc0688509082223fc02a84a702d603f4296853b0b2e2a5c2cd8a19013e14ec03782bb02d6034443a897b1432015420885091126016410a820d0699027e04f84f30cad027e02a8509057628543a3809f14260e7c4e381b90bfe0a8410386750136086431384db09261d74167845d06ce056c2d640d18822165c50a83070cf2260c4c6897b02d601bc15d8597142a1d1c07e852d152e045c50b83e10c56034434082a681a308842848a190366016435f82cd02ee195c1ad847701a10c1e2088597142a19e4284816b01fa14e42968597142a161c2c78a970442284c183816b0442284c28480fd0a7214ec2cb8a15152e007c35f8029138a02b450b820d07b90c1e08b8a1710d226a40438a190366016422282cd0c3605dc32b81f107360e9437f80510136000c2e38207060d045e07e85390a5a14ec08b837f005211dc1ee420d86fe11da0b5c597142a2824336407f942a19b2037c07f041a01fc50788e90a721494470806f005205aa106c8e7141101fe507807f10d2285c29688750a72103c08b80290b2e05ac504835682d7285c07e85390a4a14ec18f83dd05f202da01aca19059a00d203fc07f09d22a5c34d8496815713a41bd407f8b2e28542ca86790cda282405e85390a4a14ec54b859b05f613241eb83db02d601fc17c80fd088501fe03f867f0d021d1c0cb85ad06f6083444c831680ff11dc00684af00fe285c07289a90a6616bc50c84bb01de02aa18bc9a70a42267a0b5c2f901fa110c2cb8a1505f60f6c17c86790cda282433f80bd0d0203f429c852d0a760d541cd80b7059a0c5c50b8a19080226a42aa816b141d110e04780950885106e3a387cb083509b604a800c816f14ec1bf83af088500c650480b70062289c328826c81471964274847901460b4225dc4e905bd0dfe04a800c843f087c1bf84ba87bb195c2d383dd0315110e014818a81fb2a5c07e80170022005414f44158a121ada078c9a701e103f607e82b3142d03c643a80f081fb10540628597152e03f42848a0e81fb28542918a0e806b28643118501042a063c01a80fc886b142429144158a721052105ca0f0a12015421a41cb839621441054415888610522e1ca170bf60dd219fc423141e310c625833e8743321c3228ca30bf9045e00f8019011e0b441d0406980c2045c039806906e90186030806706e916c603a806b06e915e61a282cb09e915be1d7808f024602ca291c1090d6e283228bc5970d1913ce0b886da845f0b3435941fb84ca108c62586ed191207ec1178a10835706ac5064407852e101a06ac3eb01a906be0d78dc289df048c36c449b82be053a0d6c1ad141910765de84d10515105e50d84250a0612aa203c52b0c52149c4f0826086470c74542832286c7285c43585b083b7315462b8a0f0c16076a0b5ca1302d61152050c753080d022e04580a102a909c65048657020609c420780550a2e0d8c31e43e593861aa2193c1e107560c7a098c2d1063d04661f484a3009209f4098811884f738a413d8a188213284402b8433085a0a9202bc05702120bdc50882e511c20bec4ed886909e619fc34082211426064e4d4855481db1c6c38c884680af042417b8a1105ca276c50c88690e8e19e41ec841100aa0c9c0848a190a12107408482eb05ee276c17d80bd14220b9443483d9082219e404f8a1300aa1424340867f0e8e286420b87cb00ae1c3447c88fd0326072c277815f07ca145c077812301da0fa40dc852308f5107602c841c864f112c2bc81b90c4a0eec0408326883b15b4166835b08ed0f9647e871b07c90c9e23b82a10169072e2ec88530415064e39c87cb11c2177c40988170b5a1bbc20e84ef0bde17644b085c281db048c15081cb05860c7204fca1900aa14240ba836301da0a3c0c9856f0936048c04f818e82130424508832708660a92193c1091422276c193886904ed17fe50c806302320494150834187d20b0c24e4327864e19b45044337941223c42f884c0864f02f450c810914221d1c4ed8509089619e42bc81b90776015420782cd05420c9c24e82bd023219d413e8291092e023c2d1833907d10a062078214847b2694290899483970d0419b414791c20ec42794109821228443a3410982122824336413f8542063c044811e821302f450887cb0cf201544ed840f028e04fc28b8109024605ba0a3c509085a1cb44708a110f9619e402a87130a6a19fc2d683b11026051c423884f0e32077c0538855098a107411e40d7850211e2053c0d703bd027e053809f0395176e1538696827f176c09f45f78c020afa28bc05506ba18bc08c40d781ae0c6a28ac2070e5112b605b84ac89c30d842b34475852208fa239c59f039511be28e818a87cb238447c867f14221ce43e585b51026051c42383e5109d10d6147847287b30bec47083d681bf1c0434740578a120aec02b80df05f60bdc17589db10d2238433684f307ae177c50480bd0d0219fc2088055094e08845098753061e286416684250c120c7415083410d2219ba06fc05701be10cc50882a58e8e276c16a40df80ae276c06f847510d2284413bc74704cf26a438740df9426015c4ed886904ce1d4c38789a914210346207805501a20a8406f866f040e17fa133c40f00aa) (ReplayFast.packedGroup 6 0x2f415f81bf020e04a407782a10246172c06c8462808b03e407b827d0d4100d60158031141a00cc37c8a10806711dc1638a110b2e00c4506811700ee01542848a15021200d4015815f0a721494296853b0b0e163c54b86ef006601542848a15021209f419581bf016207740608047056e063c022840f0115011604780b2806701141ab867f0b5a125c50483b109be103c019805b0ced011650a8109008e0adc028850900aa06fc047818f02de04440224051881e0452023c375081e022a021c6570316013c26240358b36165c0188a0d022e28541728a1100561bbc04280290106057c29c85250a5a2a5c23b840f141e0424284805501a205bc14780431426102c04380348057283c0358a090056165c50a8031141a15045088747008e045c03a80850052005c29c85250a5a2a5c284805500e20274021c08308ee142450a8a1101ca106c042867f0b5a125c1d880010316010c0c7872b037211ec1ea803b06d60e1c26a403388f60c7c1b980f300c900ae01984c70992165c50a867f017a00c4506811714221d1c03b8525002e01ac50487270056283c29c85870b1e2a5c02b805500e202742d683b1081e0c6c26281df059e09f426a82bb00a211ec07980ea813b2854389848f0a2a15d2019c5970062283450a8a110e8e1c9c507850900aa00cc389848f0a2a15d2019ca0f0a1214e4292803306ca23042cb8a150062283400b806b14121c9c0158a9708f20acc15d81170b5a135416780b705f20fea019c597142a14940188a0d002e01ac504872700562a5c23c82bb08fe045c0198a110e8e01dc50785390a5a161c2c7850900aa0274389848f0a2a15d204ec67f017a16b41d884d507b6177c1678323067605e407983191431022e507811500aa019c0b7406587e2289a028c2bb10260c7a015c06b1412165c50a802b0ade28443a38239134e104a015c597142a00c450680510e262594507806b1412045c2968a970b3628444d3805500ee00ac1478a130b5a1b8c40a81c501162862015c02b134e283c05e85ad020e20540e28125125e0b3c4998064811724bc16784a9077101de50a867880cb01dc1dc405b859e142418d8477001a0d6c10c814080a3165c50a80510e8e2842028c06b1412165c50a859b0dd215d405e820700a2048c2b78065023d01462cb8575040e28542cd867f017a1ba40188a0d12ca121c2f48a0f00d6282408b85390a5a14ec2c3858f152e00a402d82070cfe28344b284870bd2282401f84890116283c02880a5013a01540e4408b840e19fc50785ad0bba05dc0458177141e1dfc22a408b94260e3406e86b514320f2c24180a9031e0124045405b9422269c015826d0452056c3be86e30bba286400085030c3e18240b54051838a0b3c0008a0900a228641dc81f104e101460e282cf102a000409e807f070e0154207805100b60c8a045c1e3038101be504818b004a010c2bd806f08fd010e0128043099212b2019c06b141200c4506852d0a76165c50a808b12ee261c1368075006615bc0148103141e056e5098099044901d6072854104bd00ce29d806b1412022c136898712ee0fd40188a0d0a7214942cb8a150b1e2a5c50887cb082608e43cb802914260a8c11a823b0462056c1be8033055a036403a403394120fd432b818b0066016c242415b94120ac415a8657031e0a840f54033854628241fa865703161214019812905420fbc15a83088207271450c82ef03160bcc507408b8a4a005c0dd81170b2e28542cd8a1100571d1c015407583da063a035c597142a19b200bc597142a005c504866c802f165c50a866d0b2e00c429d85250a72005c0ad806b011608bc038818f054200a432b816102ca09d42c3837f141e062c0278025020617341394071856e0eac18f406b845e166c54b85970a4a14e408b815b041a0c1c03a85b100ca01c4035837708da283c05e8675078e0f42183c597142a0b94042856e853f0a3c192422f8a12283a106ca150cf1022e50785090115045602a8115017905ae15080fc808f03940238a1082b700c45068597142a042450740dd891e05dc34b86b5141e03741e54017952e0acc00b8011002a0a7a08bca0f0b2e28540188a0d10fa21fc2da897d13222634296853b14220c443e582f10aea1bbc347841302ee1ddc22a410b90d2285c15b832681fb195c0c5804f020d00c60188a1081a3113c18f80e301b20c82056ca0f0b3e063c0b68154813f021407f407f90ea16a2037c3f1094500c60188a0e806b28641178034806305ac018807f10d2285c037407f8062027c0b58a97082a165c50a859507b2285c037c40f022d00c604f8597142a165454b8875015a166c54b85950b2e163c2c3853b0a4a03f4037816b013e01fc0188a1909e60dfc10a40ad942e0f6420a403190ea142415d8a1509d219e401884e90a12065c43a83c70d0219fc38e85ac8063195c1e383d711d2238450b82b70062034410a40318cae01544e188750a12056c018809b041a20d401d40318cae19d40948a150e8e03c427489c302b60a84056815d142e11fc00684b9097e00c2068c083001a042c07f40318062062a04fc50902d601bc15d8597142a03f429d8a970822034443a88ff00aa129c04f89c309d20c1c2cb8a1501a2027c274806f05762a5c0cb834d124616b21a6c8750a1228541e3803b0b590c1e32b815b015a)))) (q (q (q (ReplayFast.packedGroup 6 0xa843524035806a19b450486790d0219fc1278249048200ac50c842509d201b450985030f621e7c05e87ad0f72285c50886bd079e029c2f981e110ea065c02b809d0042042c25282b70776054c2af830308fa15f408a849b043d029e0158a19084a00d42748241017a19b433c806d14261ec43dc80d105f628641e786bd14120edc05383d109de1b2c0c7835f0299029e04f802107760554365409d942e0a840c780fd014e02740ab87970afa157c30b8181082505562be85aa829b16ac16285be806b1a0433f85970f621ee40bc8521142e284401a8682813b048c1d7857901f900d60a6802b14321ec405e87b50f720904124824f0cf21a0433688750be607842908a0900ae00d425a86b0806b065c5048a190a06187c01a8197013a05dc2248a10806b0f7421d82cb0af200d41db409d9432140c04e818b01fa013c0918472814713a420b406d8056286413f866d141200dc0158a1902ea140c0a9866d141219e405e829e806f07440248125006e0c04036408189f6141c513402b89d200ac2cb866d141207f40ff82010a12029423b86068057284427487b10cfe1a041538679005619b450481fd017a1eb43da87b9054a020433f8681054e19b45048679134e00c41108a12810305845048263142e1af414386bb05e2065c0408a09138a0884509408193361a4c08580810e02284c03e8155056610bc0514161861e08845094157942e0d14159812905a60c7a051c0a3063d055607e818b02ae0a82094c2b307d9020650b848f05b2057c3b085a5035206c427685f5014e0acc2d8402b89d21ec433f86810cda19e412782490b26163412080bd0f6a1ee40158a110cfe1a0415382a5142e19b45048679017a05940838123025205542cf81d3088202041a5855b08c5020650b82a70e1e0c3c34189930abe284c040850d056e118c25e83450902062c26785a682ab19fc34082a702ee19b4504867902c217cc1878221142500ae50482a70b2616340b58869142e1af45088a1705e205b40e681610e02284c1158155013208b411984fb005505b616882f1032e285c1a5805702da042c18f82a102dd05e6434823c805700ac513416b854e0c3c0b5899282df0acc07e416d8abe1a4c018816b8afa088a0b2c1770cfe1a04153866d141202f402781b702c217cc2d6830f1326000450980810a1a062a0b0c48f05b2196a0aec55f0a4a266a0adc40f059a1a620abca0f051e013c238415394321094269411f83f2047a0a8c9c30d122b2c4c9414182ee181209ec4330b79047e29e8992822f198c46c80bd11d2027a038c18f07d201c208ac17702ea111a088ca0d0b6a121a086ca1b05f20e12081ca1b0a0610e425540f98212283207bc4e9079d027e50482a1013e063a079ca0d02ba07340d640ed840a31540d38581185e30b45358c5681d704b42ed4017832a005a073c4351435038616e8a0e81bb105450d4033923600ca068c5030d71033635b8a1a81930bdc1ec40c1801e055a05bc491143502ce175824481630fdc13740a98da6285a022c3510089029e042856e814b0be428e406f80de370a00cc01d0032076a04ec0c9019a124a049ce170531022e16d830480ef2b844c9407594321274534849880e71cd41fe4071856e1962037cdc507820792035c747134e266a026c04d057d019e50782870831019621284a3060500b60e3802d0411016e0bb820880af020c32e405393b621d411b8ae10c81011e50d84e7085a127a022c0830125010e4f08a1480770dbc6e740358d3a124a019c815007500c639f89c5055100ae0948403023500a650c8341031d009626484c7064100460088a0e802f07ec3274011806228342cb8a15152e004402b8a168023004429d8597142a19b41bf8a088023165c50a8011005200940918681017a19e433f8a11002e165c50a8747022e14ec54b8153087a12dc5098a1902ee0204153855500561d8427684eb040e026c08f4025942a0b92008c031141a165c50a81090b2e00440158a1508ee0154340867f054e0a0450c40118062283400886f91421004601a815f004a00c450685250b2e00cc0dd898f0086004416340438316013c03b8a1508ee142405382e5142a1c9c0218151142a081c30a88bb119216b40bf80ec806b057c01281170062283429c85250a5a165c50a85950b0e163c54b86810cda02f433c867f141200d401981bb12f6263c4c18151054e16b41d88a19000205fc1eb85030316013c16e80451426011c103805301ca1504206857508a61c6438d884b05f20bb2029ca1906ca0384037805100e6019c33a40519432063c1f48722806b00c450686f9142100960188a0d0b2e285454b802500ae285c0288a970b2e28540188a0d00ae19fc3408539054e286401a818b0b2e285433f8681054e2864281802502a22a5c0188a0d0e2619b450480bd08ee1cb4029803f090e1f2c508405180561bc40194035942e0acc2b140258b2e285408b859b0cda282433f8679017a00c450685390a4a14b42c3858f152e16b41d8871100020f6c0c582f3009e00d44bd898f124605fc50c850305ba284c0228047040e043402881b502da009407384a30701009650b8a1506ca118c0728541010a01d422e818f0e321c6c0018025109605ec42a806c80a328641e58403094500d62cb8a15022e19fc3888035142d011e3368a090cf2) (ReplayFast.packedGroup 6 0x49e2f28d6a823f0ecc0f540ed876635aa005c0ed001504760d38c8a8227069c646410f834e002a082c637083d040e31b8c8881e7099417140eb84ca108a070c10f05c5037e17581fc81af064c50d40d185d60662063c22d1435031617b80c68183082450740b381c2286a058c3bf143502b60b58a1a80af0d2402b40ab8866047a053c0d1143500ce41a88730065024e0188a18811728343e58180807b2464018403b997e310c0768a13192600ec339820f067e00f2043c669041d00f601e86688103043c211407f82ea125203cca13192611440e140758e7204e438986ef01d500f66468ca10bf900ee6498a130016151c2a2845118fe322a016ca19084a01d200ec1710a1d005670b856907f21754049400d8542041a000c0011435002607982a0800300043368a088003283c0008011085a0432000ca11001200b400483e7007a352463e8543038a108c0d38c8b0a8a19b45d38679067e0e842a5867f0d020a9c4ed8a11026e285c1a38011046e1d4c11980bd01be16b42f98001010e0c5c0c5855f002a04ec0a6854f141e285c1a382870182003415b82a10d49003600e831f0752003200ace17054e021c2af80010316284406f83b10c3a0f9c5de89db08a231f42688a17068e0dbc6cd8011197e19a45078c4307661b540f5828906c2193c6a886350dc215a400a82bb056e01fc26a81571aba08d4167840f00aa142464980ad0bce13146eb827d0522391c0c983bd185a139426f84570426041471b8e27007500b65068a0f07ce1a0433f867913b604dc50b82370ea608cc05e811309d203cc03c8681046e19fc09b8a1702260f9c1538679068e00443a98233017a065c380812903161e9c24f80c503ca040c09882390362060c01640798b5a17cc0008317031602ac0ac82b7035a103c0e6402d8006146200aca0f142e0d1c00e831f075a0ea4006854d00f201ec23c847b09ca0054016827d0522168a00aca0f0a121caa006c3830ad60e2c33a81270542168c06b40098cfe1a04153867913b6284409b8a17068e004411b8753046602f40098015012a0114006808303da14f42948531016602c43e580df02f616b41d88a0f029e08dc33f8681054e021c01e80df076216b43e58137142e0254006853d0cf2276c0088753046602f43d383bd142e01142dc861d012a003429885290a7a020c1a3801107a613a427284df00121d842e385ef0916052c08e400986b202040d285ef023a052c42d814910ae08bc245808b0cde174c0af8009014e1352040c1910b82072426a82bb06e20dd41f883d1075a02020a7c45d040e06ac15d837106ea053c1fb83d1075a137c33a823b0ca106ae1d882a700fe072426a40b1941a13a409b8a17012a003429e80b0829f00741b880d707a2117a040c675024e19440408474814f029c1ea411d9096212415d865481671a04336867f0cf2276c508875301e20c5c4d385f30e020bfc379879d0f4e191c0a7821f088d02c600883bc807b04dc50b83470022283c1798a11007a283c1798137142e19fc34082a70cf2276c1fa8347002208dc3a98233017a037c2d685f30002021c18b855f05c20aac2db81bb01060dac21684e70316035c03c81310542153402483830716047201eca0d09e200f405881ab0166025400680830a7a14a42e183ad0752020414940b380220f9c059423b8a0e08fa09bc67f046e28443408136847302641508369009204c211bc679142602f410e8a0e846b08745074233846619b4504421d80aa0872119c9c5142619e41108a0e846300444f08276845f1f5c26b4131942e0d1c098422d89d21182115c3d309ce213a114c1d5141d038628180e0844b02f4336825283bb283c02a851103b9088e50c82c905ad074e1e483c303a50836175819884130154195419388d616f209bc8690325044e2af855700620a9a063c59d018d04465068137022625942f48110840b09842d081a283fb0ae4273842501ae0b7c14d803883f7283c02a8604830f218c0c3404b824a012c09041f185a20b041d1407594320b0c252807481ff10441e8866301fd07b61a3818b0406015a0f5c5531aba35a20f2ca17055e00720f1c26504a904162b6810509e9077e091808f02410776507817509990076011801d0262285a0e6c4ef0b3d0726167835a838f312c37641c5821e09945de8661174d04a60cb82d90892123c0c58a0d02be04a201dcdaf1b36368c6de803b04a2079c14286530b0a101202cca190a2201620e1cca1196d02b627c863280cf019c05641578d46055a05bca1b0a120bac05b41b5836a283a0e0ca0f00aa283c0b881b58a2208220b6c43307ca05b202dc05b086d00b650782d1005a012428381d7039106c628584aa835319ec07d81c303b50666273850909b905461538150832b19f40ce828d04f5060637c811082f721f450a80df0b59040e008810282df0f9450c416d884a28620b5c2eb0d5903862128460809f283c02780e0815f05c4057416594121f643188ab3066d058637a84b082af03ec0cc81da829b080c2a6411590ea0542053c5c90ca101be13484ca804f009c001806e806b157c2ab8236805700ac50c803509d2105a04eca19084a140c30483bb00a20a84036c049020d00d63368a090cf209240158a19084a140c05e860900da00d443485970056286421287b9077615f40c38a1080db)) (q (ReplayFast.packedGroup 6 0xdbc6d78d9b045e02cc509803b197e2ef40408c431896060c08980790cd2352408f83610ace0ca470b84d1192602f433684ef026a2ef40408c431896060c27780c6826b2e9c0ed870b1aa204dc72380a31b7630b411484270aa1042e50d805901af00244ed87470622284c03a82f100020c3c33f40b38166286c05b84250a6902ce50989e11436004411780b70e8e0c4405989a701ae08242be80bb8a06109430483bb05420b3420780550366127405a817108b611dc24b40b38166375c0438a1706de36bc6cd803b197e2ef40408c431896060c08980790cd2352408f83610ace286c0088e71016e385c19483f9017638a42c18e47080e38fc71786530cfa373c6dd81370e1631f464340c789a22ef40ed821b06ae2e9a05dc9e1142600243a383111436004403a82f1061e19fa059c22f017610242778a1b0b16164454380b70a06109405987471426286c00489e10622004403a82f1061e19fa059c60900aa02cc174833d034d02ce28184250c1213bc1668055057a0ba419883390666063a043c0090212286a004ca0d0012286c05b84e9082d002633c8a1b016e05ac7238009142e0dbc6d78cbf141a07546178bbd01c2278410f83a70e16160408980790cd235246cd81371b76373c043811f1aa2049c0e1822d1436004473880c7016e284c2288c9309d202cc6eb819503ce154404b8c7d0dd500264f087471436004406380b7045e112c434857d084a238450684e90776029c00482fb07b602f427786750b3e02540d6815905ea0852063ca1b016e031c212850307fd035e4f0801100d5031e50d8a0d016e028c50980c713c207bc50d801100d6385c7388a0d09d2035c6a481d5185e02dc72380b3142e0dbc6d78d9b197e284c2288c930b02043c2a38279022601e4334811f06c2159c6eb83f90cbe2e9c62181e3074e1c2c6a881371b76373c33e86530726386c0ce81e70aa2025c63e86ea818f035c50b836f1b5e366c65f8a1308a2324c6178581021e151c6a48279177a038408980790cd2047c1b08567143600444f0806b1c2e28340ea821f074e1c2c09b8dbb1b9e09446a88e71016e031c6eb867d0ca6391c1c98e1b033a079c2a8809718fa1baa06bca1b141a02dc0518869046102de0a5810b1426286450d80d713b602dc09a842d01a102de506810b016e035e4ed80d71432000206bca130e8e035c50c807506220bc4187867e81af284c0858a19141a035c50b815d068e078411a415d81ae285c1b78daf1b3632fc5de8081185e038408980790cd2352450681d5045e042c10f83a70e1604dc6dd8dcf14261144649810f0a8e09e408f83610ace286c2748e2714320574506810b01610576738806b1c2e094411b815d1bae19f43298e470b9e38dc71c84c30012003c10a8055081e02d211ac0a1086616f20aec22f0216285c06a8a1a81af284c50d8a0d09d2042c50c89c50e8e26a406b843309ee12aa085c14b143227845098a1b0022042c09ac0750e8e0c44178830f0cfd042e50981350a6a286c217810a826b284c4f087471432271450d8011089608dc0858747142628644e289e1143600442258cbf141a0754617806b1c2e08d42748e7106ae2e9c72384611bae310c09a410b8e8e28644e289e1143600441178a0d09d210cc21884cf02ba028432b85a7021611ac00480950cdd08de2d98a16846b142450d423389a22ef420e8104843f2ef462187088303056423b4135942e0dbc6d78d9b1a9203ac08780f30226151413c80790cd2047c1b0856707f2324c5de8e271432078c1d3870b1aa204dc6dd8dcf0cfa04d40c0867b033a109c10f422f941219b20dcc095074503ee07d86a3037108b66d785710ace36ec1b78d99026d04d65de8c93142636bc33e81810ca6067471781e70b321c1c20384271c7e04d41a942299b5e368c28f825c815f286421580ae843f1c1c0f340c79436140c21280c680d7271403541b98d3e076a0abc38d0371016650c815700b2056a10dc3a718860a2a0d5ca130e7218fc3c981aa81ab0bdc06a40f9943603e405885bd08660a92081c1030a260e9a0dcc2f1134e1b8a078c74713b603c20d4c1b9005104de6a8813682670e9c0d4810282330fa40998118826f049c09b421398fa1baa107ca1b085a0372035c91900d50826035899910fe14820b7c8e907d6236206bc869133d00b650c85010059004e219842502dd003e009800f01ad053e280814e83fb01e463f83a081db354407641fb850e1a92095ca09025618b426041ed82e212ca0f5c171087a11641e541e587a6105a0e7cd53085107361a486c6839314440c941c5942a02e412b41c3838604c209bc137038735746b241bb817a19e410e8a0e80ff28642bb807f141d06c62cb842d09b906ae26d851509b101b6092806c834f0cd40c741999436167435740f381e61b7c62181e281a72854069828704a501ce2f780728327283c02a8287037d060e376851301c1060614181ce820b1bac289810482f725942f1415b88ee056a0b5c2cd0d99057e507828703f5055e2b682cd06b5022e50689650115053e166840f08ee0fcc0c5408b8bd2022a0a6c0550435052e50a86788293327436e407f80fe2862070c0e10dbe310c384413b82060e9c1148c2c810f043c089854500f2021a02dc91d00b502fe04080be826f360437041319b021582094c5e503d5) (ReplayFast.packedGroup 6 0x37c6a4801707be00446eb866d174e014c20e813b1c8e044c0ec802b0e16047c09b8d5106c202f406c80b11b46154404b8c7d0209005e50d8a19001221d450b803313b6284c01a80df1a92000c01d8c43197e271c64983291c520154284874700262ef404084d11b36385c0d580fb038e044c03c8669023e0d8405e83571c8e043405186af077a03645d38c2d1bae005c21381371aa215446d180b1003314fc14e852f03d5000e5098009138e286450d85090e8e004c0d2887513b61f2c50b810300060044354801902460ffc0128207017a117433f87130b6a0ec40bf8027082223f445d86750bbe026c01f402580aa190c32b8106803300243a38a13138e286c00180110d52276c43a8a17006600d450c81a50f96037c00c820708ba19fc38985b5076205fc01288fd1176177c0e5889f09b5009650989db0cfe081c22e8713076202f443a8a17006a004c0b78025024a19bc1cc82190c4900962848024803300243a38a1b0066285c0098a190206276c43a803500aa190c32b8049003100fe0e584da804f285c0b78602804b1824310401980aa14240df8a19036a285c02b818f01c2123423180e30049000e0048875142e276c5098035138e28640d287470222081c05e8217069e0bec00c841111fa22ec00181230cea026c03084db057600fa001ca1b00aa28640048875142e276c50980350032104401387cb022222ec47e8747040e0d3c17d8013077a19fc22e85b5138e170405e8509034a1824150818f0cea000c04d817309b606440e5880d045500fe0e585de804f118c16180e3064500660888a1914361d1c1a782fb0012004c1de84e500de0a4413e887513b6285c0b78019010a0cb41e6810080331f2c50981110066286450d8747040e0d3c17d8a17001221d44ed816f197e13445de80d50cda2e9c0298c43083a04ec38582171a9235446cd8081022601e401581370026028c61681e51c8e271c2e080bd007604a41b08dd719260ca471485091c2e00640cd84270aa2368c6ae86d10a3602fc33e844d1c7e0a5c08d801b01de00fc01385690c92039208dc2fb142e05bc01a86090c4104061e28a2681cb0fe470d85830c1a0a5201fc169007e040407281628223286450d8a1700121d1c009810300aa190c32b80b6800300040a840d9872e0e441ca83bb0c12117a00cca19001221d450b89db142600d44e38c55003203ec0ed83e90356118c06c81b70931038607080230d95043e2078399071d042e28981c682070bd427140e1837e063a029c0e10a26014a07ec58901f903c61898589018e0ca4713405b80b60642058c0bb1b6e0fe405885830cfa028422681a31c7e03c207ec0a11c7e0984078c2970115035e1418e30818f194c2c240bf9b7a374205dcdbb0ae102c66dd8dd0815f043c2a3400b8016151a053c10f0a8902867388420813b39c4295408b9ce2149a043c4ff017501ce0708132802710b4009405b80e6283202cc58d00b101260928049020d015e50c85110351014e05f86ec806f0a3c01b404f938e061a022c477014d00ce00480f10066077450c40339436002407880091426014c0198a190022028a019c00900b6283400480450066013c38985ac809f283450d804f14261f2c37c811100120114019818d051e015c2d6405b80a603c45098a1903b9015e02a850900b5013e5068009008a00cc1c685ac808b283450d8109142e011450687cb0df20444004804f0e26184c5098739141a276c3e586f90222002433f89c7062d013e4ed8009141a1f2c5098739017a259437c81451436015450c8509009e286c05e867900aa28641038643016d013e22e815f050e07242fb8177076a021a022ca19009e082c0228056810f271c3134057943210fc111818a8057284c64984510291002650d8057084a06ec50c8009142601d402b8a1b085a10cc4ed80a10be500260048a1b141a00aa041c3d3095501ae041837880af286c0048057142e0424506802a80af06ec33c800900ae01ac17280bd143602741de405780ae269c50986e310fe21f40438057134e284c48c803100d602c2043ca0d0116055a037c4df09f612aa035ca130012015c1278a1b0b2e16840358a190a0601bc12480bd016e19e2037ca19015e119428240578376015a02cc4e50aba0fdc03740579436021c50c80590e8e002433c866d1412015c33c866d1412002450d8059010e02f404e8a1680af031c2f98417032e28642818a17049e015c23b8496818f02f450c850314120a1c0368a1713b618240598028816f023c0ad409d850e01b450c85030b66103c0a680b30176025404e402994321b2c0aa8028813b137c2728a190a06054c04e81710aca194407e4087810e284c03a874713b6000405b40bb8ae611a205bc67f0d0217cc18740b3881e01540ef408f812a0532043c009143628340154059943604240048a1b141a00aa00ac08f025e046a004c6790012088411740098296284c004822f13b61d1c188801502ae269c05b8a1b010e284c0048311002a055c02c8a1a810f08242be80ba802b02cc05b8217016e031c2b68e711436035c0438d9b045e285c059803b197e2ef40408c431896060c08980790cd2352408f836109a20dbc6d7866d174e1074081870b026e005450b834301a900566eb8e470029031e207810b1ce2035c05b8a1b084a0eec7148087142e))) (q (q (ReplayFast.packedGroup 6 0x4c507401b80ca2852001c01b0005009650c800f141e286c281842509ce286c00782eb092d00764d4873f00510056507817502bd00464d385210551003e012800f0616286a007c2e5004a004450a82430086007450889a91412003c50680bd02ca1f64318833703f2103c00a886905aa112c50d870f086615f42c6859314321404166849d141e04640fd402585ca0074508800f141a05940128010808b00d40184025942a286c507815f009e142403d84770711003e504866d1436283c50a801d142200440fc802503ee07cc0fa8477001e0b5421980dc804b283c2848a150022009410081ff08ee015a012ca15004a284c5078509003a28444d484e90dca01140188a18808b168402240259426283c2848a15003a284400881f91412009410081ff08ee015e27481b0804b26a40128425089615f44e2840f00ad009650c870f10d1007650d8a09003a2854336401d803a004453881ff040200dc507401d9412007450a866c803b2844031801d1412199c43a8011141e01c4021824b00660092038c01d141e00440af807b009e00da037c55f00e1018e2078a170b6628440088a0f0a12002402a8a1502be0a1c03d81bf019e01bc027835d00c611dc233406f9412198202ec05b06460ebc02e40679b5e0dbc2eb405b80ce053a024c875138e010c03b802a80230044504866c802300445084045884a16f2012ca1b143210941438a19029a02dc166839903d900460248a15002200745048a0f050e199c43a80bd0cd6286c2e8804302a2286401280b6806719ac0a8401d94121982008c011141201845074011998235246498ba501d6284c22880af04f2283c6218011022601e4334811f00921cfc6d78a0911ce285400e8a0d185a078c50d80811bae00cc5078a15050e03040af80910a1201542078643010e01140b2804f02b5011650b85b3019e096c12980f50026019c0ad40339432389c01e89c51c2e011450b8d9b06de0d842b383f91c8e00cc504866080672ef402d80730e16354409b85d70cfa00cc22686c50b121544050820501160a5c71f804106da19ec3518426808b282443489a90a2e01ba00eca0f142a0a1c02a801d185e0cbc0cf825b017900760248a1514261cfc00e89c5008a285c1b78d9b007a385c50781d5198235246498ba501d6114405782791886004408980790cd2047c6d781e3074e1c2c6a88127038608b409b85d704a2286c0408dd70cfa391c01986c500ea1542040ca150b3a034a022c8691352265c346813c803b283c5048a1b1432007450a8661009e011203acba503c607546608213012d01be143822480cf0d24123403d934e00f2032c28704a5018605e86610439015e33080bd1432283c28882870776015402b40499436018450a85971412283c0244061941219b2011c0230cf9016e50485f10fb204ac05e81fa80af018c033402386de15fa00fc0a31435003e021800f006d000e00f80230005014e50d84250a69014605680438d16010a01bca1b0a1200da026c5970099013e14380cb011d0136216820c808f286c175804680931744338403f823a029a01dc1390eaa0c3a01bc477071100d63358667054d00ce70b8e1b01ae183c14b808b01e20812016c8750d8500ae43a89c70d1900a64e388631331009e0458204804b0a1c0e04019942a07cc36040178002285450d85970a1210b41c4810d05ea080c12c82868027075c02682d08023042c07940058e5e0582000c0090002218450d800511fe03240088a1b000204245068009000a23fc43080c9041d0046152843301cd001650d800900022184084850900aa03e450689e1000a286c00080f9002100161528277000a061c2198a19142615f427e80dd006e0a3c0168051062a0232002c9db009d000600480011436004c3a340018cf208840008a13000a002439c8a0d143616f400883e5124a248c2d640058cf228640028425143500360e98462800b000450c8a0d000a1c0c0e88125143613a40d6815900aa144424b830d016a11da002c001141a285c0198a190a221d1c004887513b6286c27480f7078e00a40108461092e19b408b8411017a048c01084e900aa027c031867507ee0fc413e82910112060403240038b3e1c840c740018cf200041478055081e02641c7400180121d1c00189c300aa286c2848a1300ea000405e8287028206ac0c98019000a00342cb83e5124616b2006c055050e0cac004874700261f2c2de83bd07a6005a000c00300120c440004005800a003200cc7ab081e0bf404d86aa802f180402d400190ea276c33f80008007088400180bd050e02cc0018287017a01b450d80090006015414387470026043c02b4003801200cc50c83291c52286c284874700262ef404084d113b6366c70b8cbf188600ec0018017078200641ef80111bae19b45d38053083a04ec723811303b200ac385812906c20ffc6a481370ad20fe42c180a10346022c14b8e3f089a19f42eb80d90179006600b83c1000600ec6218cbf006628641948e2914361424004874700262ef404084d11b36285c70b80d11a9202f41ab8e47021a1abc1de80d9174e375c029841d0276044c0ec802b0e16047c09b83610ad2175c1fc867d089a006407e40178006276c509803b188632fc0048875142e00cc01a8451192628641948e29143614243a38013177a02042688d9b1c2e) (ReplayFast.packedGroup 5 0x2862005ca13002e004c0058a1b0a120ffc02884330059002e00b8a130e7e004c000800b1b3626a40158a1b02be008a005c01714261cfc00989c710ea02e41438a1b00021424059840f0326057c0d080230b42133c26485ab005e005c009887514261cfc4e38a1b000214240c9815f081e0a1c05c80b30342008c2d085ab0992133c63e817701b603146168c43007a00cc70b8115005200ec4918ba70c3203cc0f1800b00da1b2c713402f809228640e0815b0d960254025402382ee0a1c12c807b006e013c12686a68017352450984511926002c0008cc104f230b42c0811303fa19a408f8dd7141a005c39f8a1b0b8a00d436480ed0046073c04b86eb046614dc07d4013943600040178012807321a4133402f813201f405c82870a120154059840f0326082c0af804b031e048423b82c103d20e74061821101d2096a009ca1b0a12064c14380c1081e01542d9804d0002286c14380b902be03040208509032602cc509873f138a004c50d8509002e00bc1fa82eb07fe014414d82b909ce10cc235844b00721a540354013985a0a1c05c80b31436057c0bb80331426005c01e8e17138a16cc02c85090326036c062840f0e7e000466081a105f2015c63e85a10b26112c0098d9b008a103c0e0805a808b389c0224057881e015405c828704b201ec01b81cd012a048402581f10541013650c81c1059a0172020c40f01660b9c05284410b3e01ec16082c7039a06e2019ca13138a1cfc1a980410a6e01b2014c8750cce00ca010c01700fa0884010811512461862010c0b9143600042d08019006d000e50d80a504c6140c00180cd14260bd42fa4003943616842a4887500aa140c05c82870006033417d804d005200840428123022e03fc47f835c809b02e409287030d7a0c34330835c808b352450984511bae324c1b78daf143616040578279023a01e4334811f006a138402b40358dfa357431d4029809200ac07b806e804b009450d80290b2e16840048a11022a282401a4029801e02b4507402380520fe43738023004d0026012804d138a003c50d82eb141e01542848045081e282450880090e7e0a1c27380510572018c03286950d2606840348660809b28245098a0f00c101160268045142101365098a09141e0182022c04d142e009450489a9008901965088025009a271439f844a80c710cc24b4027889a031c013405787f2015a004ca150012283a02bc58300ce015c33e80710409009e0318065004d01c6038808a809b003c5078a1b142200240268a1480e31134031402986de00a201dc12d0075019671f809c80c738fc39240579c8e0282021c361017500a609885688027)) (q (ReplayFast.packedGroup 4 0x105c2dd801f010606141158a0d02ce1e4437b85f903120694290801102f6256c0be40059436001400b8003142e26a40038534800b0664002400788661094049400598fa005c39f8003142e26a46cc8a1b0002330443480150b42164c2c6802b0c96145c01c8daf086615f44e089b9143238a42818d5d059a01fc31282bd077205dc0b8800501ba0bec23b8013009d001625084a90652375c6a48e171436283461681a50b02047401f827900f2001c3348559006a010c1fc80270cfa175c31c8005035d005605c80170006285c00a8a191436000400c801b009e00dc03d815e803326a401889251246186200ac001003e000c50d84250b76285c4d484170e7e28340de81c5059a000c50b89a911c221a450d83d30bc2140c39f826b032217b41f1840f00aa0c72009c8690df5003601c874d028d002e50d85090c220e240f981f508ed000e50d80030016005450c400b8006002c00b8013022a2494010400b800602e40008a1b0b420064143825903ea00da001ca1b0016005c509873f002600042f588750b42271c05c828705ce02ac0018a130002286c00580170e7e004c2f585a1003a00ac2af802d10ea271c05c828705ce02ac2c6859304c600ec49180290c321af405c8287143614240c9815f0182037403d847700be003409f40038006) (q (ReplayFast.packedGroup 2 0x283c0cc8a1b001616840028a130006001c50b400b800a284c000800a800f005c434807f044200e43a5800c800b005c0028007007a014c50c4007800a005c0018a1710d226a41b182270152238440d88690e7e26a450d80070b42192c0bc8929106e050c4234007943626a400388e1103600f450c85030e7e) (ReplayFast.packedGroup 1 0x28440008a1b141e14240018005152e0ffc00740058006011c007400380061d1c0078a0f0012286c0b685348007009450a4001800628540008a0e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000000040000800000000000020008080000010040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000000040000800000000000020008080000010040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000000040000800000000000020008080000010040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 79, 87, 101, 155, 174, 205, 206, 219, 234, 243] 0x8040008006000000040000800000000000020008080000010040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
