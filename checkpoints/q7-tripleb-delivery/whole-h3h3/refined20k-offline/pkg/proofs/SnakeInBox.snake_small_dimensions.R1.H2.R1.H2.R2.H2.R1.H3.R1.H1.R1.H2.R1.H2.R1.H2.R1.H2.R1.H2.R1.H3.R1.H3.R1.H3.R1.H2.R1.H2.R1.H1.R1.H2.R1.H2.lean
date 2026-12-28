import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346584d)) (.fork (leaf 0x10616d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10e1b9)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11718f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc598a7)) (.fork (leaf 0xba1542681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xd219c32849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1922a444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21742a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1be17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10e1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469895)) (.fork (leaf 0xf61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca35462845)) (.fork (leaf 0xf61bc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1101df)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21e42c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19626c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d432835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10317b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x104151) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1e23a472869)) (.fork (leaf 0x10f195) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32829) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0xe618c29833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239c728e3)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x10a17b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1c62ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1c61cc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239464869)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1181df)) (.fork (leaf 0x19226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc59837)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x117197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45688d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2844e895) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842c851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x20238460881)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a23346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc19a8b9906750cd619f8b3286631f9c59e432f840616da0bcc1790e7a2cda190c56516790c7e21984e885db0bb417481ba85c70bc4171431587c60f7c0e2430183a62cb217ec6d716510bee4f389eb16910b9e4c682e685f327344e28b4885df2ce457588dd14d629420cfc19f12d60b9e4c881ca85cb1b6c59442e385de06ea170cb2d0f622f6c3d542df827e05040e242dd8ac20b6e1b983710375067e59a8967033e25aa16cc36f06da06ea16bc42505ab24ac4de42d3868a0d2c0e242d19f963f6a115c22b1c3d0b361158e1c858708ac70d42bd8456386215dc22b1c2d08261048d388573082469b42b7841234d215ac2091a650ace1048d308417082c69542b1841634a2157c20b1a4d0ab61058d248543082c691420d841a343a14cc20d1a190a561068d0a852708346844291841a341a147c00b19fd0a361168ca6851308b46524287845a328a142c22d19410a0e0958c84844f089c63a4281844e31ca114c22918cd08c61148c64841f315c118820f189109fe1188c4482f72c840bd427d855a235459b427b85d613b213cc7430f5d09b6599850b05960cda129c1351655094671a8e37045f0b34599422b9c26000470a4225839e2cb2111c799177a1e5a108cc7d18fe028e33580a31669083668181d91a09082e68f8d2103271d3c59681930ea22ce2104cd2d03d634ba103c6b5165d04866778ced19822de4661411999ae046466c400b801633a466b8cd9025a002c110822d19d2048464b8ca71972002c116812b19d204846758ccf19a233046618cb5194a094464a412d99562ddc656412199b2335c6468b71191d002e1298121045a32a41108c9b0456322c1138c7b025a0824105820d0422081c0058fd91fae302a005c00b1831081e1038c268423088c618420d842230fa105c20d189d08261048c5e825b08946364121845a08840958227045232f465f8cab195a329c64b8c99191a323c6438c7518ce0484107820b188e31246218c37025a30d2090cc5718a2314c090822e84a708b4110812b19a633546608cc3047e32e46538c9904a3321463e8b6918fd08fe6618cc119562dd46564231846230cc0e68c348463082c61b422f8dda2caa116cc9d03b6327a110c12b04563222095c22d045e0884107820b18b2316c6298c471892310c61b812b186908be1148c68845b089c63b422b845608a41128c6a8457089c63c422998c2000c631422798de074463842258412088462e4209841a0824626420d8422083461e4211844608446174223844608947eb8fd5181108960058c168447081c61242218412083c6254209841a082461d420d842208346164211842208847ea8fd3180d08860058c148423081c611420f8412082c61c4209841a0824615420d841a083c7e98fd11809083e0058c12841b081c610420b841230a4105820d1f9e3f34600420d8016303a105c20718390826104820b1fa23f3c601420b80163042104cc1f040f2c9460d400b96423032004c0091776002a102c0091772002a101c009176e002a100c009176a002a0f6c0091756002a003c009171e002a002c00516b2001a0f5c00516ae001a0edc00516aa001a001c00516a6001a000c00116a2000a0ecc001169e000a0e8c001169a000a0e6c0011696000a0e5cb2716462d120e2cb2516422d0a0dfcb23164e2d020ddcb21164a2cfa0dbc00b163e00220d4c00b163a00220d3c00b163600220d2c00b162e00220d1ca99001506864fd800a833f23b4003419d916a000a0cdc8b3000506664578002832f22a400141958ec6001a0c3c75d000d06063ac800682e71d54003416d8d42001a0b5c69f000d05a634c800682cf1a4c00341658c8a001a0b1c641000d056e31d800682af18e4003414f8c6e001a0a6c635000d04f63028002825f1804001412d8bfa000a095c5fb000504a600385f90009048e00385f70009047600385f50009046e00385f30009045600385f10009041e00385ef0009041600185eb0001040e00185e90001040600185e7000103fe00185e5000103f600185e3000103ee00485df001503de2eb800881eb175400440f38b9e0022078c5cb001103b62e4800881d716cc00440e98b620022073c5af0011038e294800881bf149c00440d98a46002206bc42f00110336173800481970b9400240c985c60012063c2e10009031616f800481870b7400240c185ae001205fc2d5000902f614a800081770a4400040b9851a000205bc289001102b6143800881430a14004409385060022045c2810011022613f8008810f09e40044085834e0012041c1a1000902060cf800480ff066c002407d8332001203dc197000901de0ca800480eb05a4000407382ce0002038c165000101be066800480db032c002406b81920012034c0c70009019e062800480cb030c002406381820012030c0bf0009013e05e8004809702ec002404781120002022c07f0001010e03e8000807701ec000403980ee001201bc075000900ce035800480630194002402f80660002016c031000100ae0178000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e2272c4e5167513a62748b3a89cf139c59d428b800e0a2a19cc339166513b62768b3a8b0f28cc59b4585946a2cda2c1ca37166d16061028b0c86830d045994337866e2cca004c009162915f65168b36826704cc595413182622caa2b1c563167915d63808b2a8ae31c14595456f8dfa2caa2a3c70316550a5637f8b2a850f218c59742298012176a096c295025a33dc67c8cef19da0484143812d19ee04846768cef19f21c3c66c8cdd198e08a4655820719590a1e59481471656335c66e8cc7045232ac3618cac825b151c1438cd919ae04b41438cd70ae2151c2b78229199232bc14281d304220a04118852104fe31045ae8c428ae30a1c66b85471652330c663856f045104b66608cc7025a08a22b7ccab01aa32b22b3cde710fa37922b2c3d5062a0f841ee81e303ce2d1a17ac2f305ea06ea2afcb3d0fcd157659c85a516720644105455b965221d433482fc8ab326dc5f989bc8a472cec29184e88aa735b43dd8d6e826f04dc5954279965a1ecc13c4173965a0b840b985518f6e072a2a6c99d13462d222a5cb33066e0cec15f8037806e0712290c52118a90a1e1438ce086f70dec7cf454986f63e722a3c28719c508461088c8083a7074c6484545842e2df410d454382ee021410c453d9d160d34746453b9b7221046dd45399dba264c76f453793da2caa29ac32301860c92299c2f7137114be59688950c461ec2295cdf904de37da294cdc71b722e346dd4527933e2d22292cb2902162dcc084452385ee26da28ac515166513ae16584a089c70cac5ad8326844b01cc038822483af075c596449b89d62e7c271449385f226f21dbcb370552162423b435d931e262c5a4433d9652044c5ad810e84df2cbc19e826f11322cb219ec89d16550a3e34286fc85130edc59e4283965a1d34216423f8c5208b619e8b3284432cdc21d84f708ed083624d8b38841714642494209839a181a09dc937126606fa095cb2b04a62dbc09d411987c20f745a341179d160d7474640db93762fd44db400b8a461494104820b044e347410682890506002c0958221045a33fc6768d01195608fc08b8cad195633bc6768c7d18fe036c3658b28822f321464c8119195a32ac6778ced191a323c08b86df165504666538c95194a32ec667811919c90a0e1418cb5051e04846654289851e04841448ccf19ce002c680452589fe351a291cd491aad0a6627f8d44844f0a64291828719ce089c1448cd08a4733f41438ce119ae336467d8cef16f633b2143c227199a332c11f8229841e32c2113c20f050632da107c2870a46149411382290a42083a292c2111905148e0e98c928a432ccc29185211656314c3148c508a472cb4629805f18a11486628805d18a5147e70280071c0d146e72180051c89145e72882f71ca5142678583bb1e19122e2458b371ede2a1c7b8448b9ede10bc7b8437b86f63e6c2458f9886f72cdc1bd8f9b098a3e621bdc37b167914067dd82051f790a367e180091f890a261418cbb051a074c1108c9685070a242808211050514060e98c94842331f41088b29013e31fa27fcd3b165e1dc469e44f98136025c59a89cf1651093e6dc824f1b75074e64680b5191d073e30686d280f72cb40e7807b03a513be16282f3052d1386309879a89bf1a94306860689bb3d4c2598f5489b32cdc5198bf1146905ce596842d02e61eaa26bc0ab0389135676e8edf07ca269459a44cf8096018410a44c780de01a410a427b9676142c13d44c58afa13062458b36896b159c59e44af912a1bf224acb3305a60714028833e89270b2c24b44919666106c247c057066d12363b88b2e89172b442c08b3c89132cac37f8463090f1c2c0e541f583e607d40dd448589e613ec5a344838db22ca223ac6d104b2043a237c4a909560712236c45508a606ea235cb3307760d0217bcb3b05ee2cca234cb3512d62fc44b6446396561bfc0b386fc88bf0b4c192445d92ce2cd222dca2f166d116611c81c488af21e443e8b2908120274085444b8e361c745a4443f94c6297c52e8a6103961c5438b8b48887b3d4c5328f54887326844d381ca886f08545b28218885f13e459d442d8f4e2cb21d6c3670759017602e8b3288571f3c3e58b4888531f343e98b4881832cb459983cd0a260e0c19b81cf018201ec0e243c1878221e459744278fca1f8c212c8f9037d103e5978879081d0dee7cc8f9b06f62b5459a44218f5e2f0c3d6441d965e1f9a207cb2f0ed21a9c44a8862881b0cec59944059ae6361a11ecdb9047a36ea09cc1391655100e4b78b3488031c343e388a687ff1e7c3d0879487fb138c59d43fb9f0608047c243e59dba0f9476f43f99ea63d545378a7103950fde1b38564826b2cac5b68134816b02d43438b2a87bf3abc76243db9e2e07b478c43bf9f4a0efa1e6cb330a260cea1e0cb2f0d4e1da41b0437586ea3eba1dfc3751f590ef652f8a5d16910eee20e8b32876f15ac5c585608763295459c43ad8af215921d0c73703950e7e2bf838b83ee159a1c3c57f0acd0e163b488890f6a1eba1c1cb2d0a260c021c0c7b50f722d221bec20106f90dfe7a984ad1ea90df627884a50a0614b21bdcf990b163e6a1bacfa904063eaa1b6cb2910f21a9c369418782d6061c0e543698f4e2f7c3d443658f262f7c3c84363967a07dc1b1419f833e2cd21b1c57b0ad10d8644a8862867f) (ReplayFast.packedGroup 6 0x2ca2327c26104d22d1a164c2c9052d158659e857f0fd212d2228cb3d0afe07ec25a439f873e2cf20fecb3d0b3e15840ff81fd0375113e228844f0375193604e838e8b1700f40d6858a881727442058b348c973ba477583e51da23acc75e464989ee2cec219827a8b272ce425385930941044e594811316ce0432323c4f705d613a2156cb390b4a063c24b42818bc217fc6e285e70456376414085e90c0a36c41568e6b0a3e183c6e385171d2e17b41ef8ddd1d563afc14282af1cda3a0c74c8ead1d8218ac76b86311dd218cc77b8637057a17c479583751e720ac47a5828d1eb60efc28485f28133026408746459e663d22321cf331e890ade7938f03056d19067708ef28c7f147476945f99d723b4a2f7ceb91d9917b67488ea68bd7094473d451f9cca39ea28bce651d010ab628f82ac84ff09fc28b45e98a3e145a2f3cdbf1ba917966df8dda8bc336546d445df9b2a36ba19dc33b1b0d0a461488d648bbb35346b245db8522357a2eccd4d1abd171629385ef1dc5149e28e85ed1d9d147628e85eb1d75147615d85e91d510aee14985e71d250a4e12885e51cf90946128827f05260aec714425184a2399a13fc50104fe17846f6450189fe177c6eb44ff891617746e0448b8802176c6d54401880217646cb44018676149c6c4433b856613fc6ba42f381a6049459980d1024e06ec179833a85670a441598d6085230a841488d4e806b003c00681cd00ae0bb401a43fb90fe001c20041f18a3a07c20d9c51d036505f628e817c84eb171413a420f841e17e2108c20f19ba08442808cf48543083c150848b19bd0dee1fd837a8beb0fec2fa45f18be217d231ecf511ec118ee7a78f608c733d447af46379e9e3d7a31acf2d1e7d18ce7968f3c8c633bec161462f9db63bba316ced91ddd18ae76d8eec8c433b64776461d9d5e3b1a30dceb11d8d18567588ec48c1f3a1c74e460b9d123a72303ce891d3d181615a8e708bc7178c739422b9bc208aa301cde3045518066db8dca8bff36d46e545fd9b6e37322fdcd8f1b41002e0058d7e8bf33374150420f8bf2083c65945f9995e3322146cfb305190ae67d8828c85633ecc7db42999f623eda096c12d1ad108c60968d66801704b40058d6a844f08c46a8412d8bf20a6415c82b1025a089c68d45f9846235522fbc2311aa50a367da828c86eb3e9c1ba437b9f2e0dea2facf9506f515267c985488be73e442a443fb9eda0fea2f8cf6b07f514867b485208a133d9c29042cd9eca0b32161cf0905850af678382bc87b73c141ed85091e210f6e1ed8f1c8bdf3b2c2f6ceb70bd73a942f4ce8f0bcf39e42f2c2511cc50ad671882b48bc738cc15a42af9c5e0aba156ce2d0559146e71582ac8a2f389c14942518576145c28d8e2504a238e228dc51b1c8d145e28b8e54845737d411542859be60a12140cdf1050114ae6f782808a3f37ac13f42bb8bc20aec28f8de90a5637ea28fc51f1c1117866e985df9b7a17766d385db9b2617666c285279ae213fe6ae82b38522352a150ccf304210a4628084ff05660a8468a8cf1052113fe27f8d3e8a03336c245ccaf1989074e62181d285a331040e9428d85a20a342808fc0851b0a347e442d185a2122c2808fbe89170a347e343fb87f63e042458f7687f70fec7c545218a423dfc2458f748a430fec7c442cd859a3df42458f72859b0fec7c342c38586142478a42c387b63c8215ec2bd0a123c4a15ec3db1e3d0ade15b85091e1d0ade1ed8f1a856b0ad415b82511c810ade28d8e4e856b145c72e42af855e0ad41288e3e856b146c72642af8a2e396a156c2ad055e094471e42af8a36392a156c5171cb10a4e14982ad04a238ea156c51b1c910a4e28b8e56845708ac149852b1c050a4e28f8e10850b0b34142852b1c010a1628f8e0e85030b0c140852b1bfd0a0628f8e0c84ff0af413f852b1bf909fe28f8e0a846308c415b812d1a320aba118c4ff1a85084610882b5055a0a4c68b421189fe35020e9c28503a60844140823104fe1482226c61b00822ca2220c44d167211045048b3689df3de428a8f7a85bb3c0477f82dd1dfe102c78042dd93a22cd20c5cb3d0b360b720b7c1d90356062c0b741d19dba3b7c26a8526811b0744048808c89d72ce42cd84ea89c3000427744df8f6e13821d6c3ad1679112e0e684de887f297452f844b087d09c6137827084e709bc139449b89362cea2ebc04f00da0f4a172cb290daa2f1417245d593722f544e04135826a04e21c2c3851659174e4318b2e819f076c06745d18f562cb22e7c7b1165915a62b48b3c8ac3158459e456b8ad62cf224bc4971671173600388a68b971eb459645c98f5e2cb21c7c38f1669171e00088b88b8328c459b45bf94a22ce22dbca59167116d65298b388b67080c58345b1800a23da2d7ca4f167116b652b8b38840b08142e8410f821e2ca22d5c6d3165116a636a8b288b4725b459a45a192d22cd214bc001052d11de23b8b36886307640b7438d871a2cd21c8c39116690e4e1c98b34872f0e5c59a41ed83da10c21cac395166916560f587648b1f0744046410982122ca2089c1131651042e0858b28821b0434594411182222ca22c5c1cd006907560ea8b2c88ff11fc59b447b88f62cda23cc479166d11f623e8b368933126459c44a189422ce224fc49f1671127624e8b388a5b080429640798006))) (q (ReplayFast.packedGroup 6 0x39a415b85171d2a3aac75e85f91dca3bd41ed87291e763cdc7a58f471eb63d5c28482cd06f615241ba86e88b6f08bc1658383967216dc5ed85b480732ccc59680530a26103401c83828eeb014409a40a3966e2b34501876c813f027c0514773881a0cd428a822f0b5d1dc623589bc8edb17045eb85828007000c1f781c48ecf0b4c1a0445f85d6117a0c6c18d092d1d9601f86fa8ec705d410947618006072a3afc8df0b8d1d762898b328eb7095408446898d661b24344874e8eb3016c5954757965a07545af81d68eab1acc4ea89b88ea705d423b475191f2194a3a7cb29007e1024088432388120c8a3a5c48d09d11d261ac8b468e8f0964109473f8ed2024a361cb33045a0d042358b610ab21b0459546898d661b043448b2882ff05c40bf843081ab03543618b2a8e7b2cac09f80a9026d042e08580650219151e11885f7025a154c6bd44878e12121a191c2a909ee0c8a14acb2b052a2f242a340818426020410b4143828605145a3418382e2060c2184739819a0712390ca8709ce0baa02fc05f16650ede59b84f7076d114659e872108aa11442364721967a15fc2b4856b03f20b62228c2d908a10b3e1678b328db70484150814719ad1b2e59a809d0e4216245d1838e8cf7102c1dd89c084ff089c6b18d771b1636646d68dc31bb214ac28d827f0bd639ac2f68e7f1d2a3aac7618ebf0c563b5c3188ee90c660d8677b8637057a17c435783751e721b7c7a583bf1eb614242f940938d820d82043c093010e0c022d0c1eb039513be59a86cb0b410b7622686da85a30b4416e84ef1d363ab474a867a84631134118467585a219d2318c2dd0c610ade27782dd056d0b3616882cc87b70b741ed45f7889a17da2f4c6810bd10946226868103a60944740451b8d02146a27fc44d03a613fc6ed42af8d020aba302c6810c09089e22682268523074c2268290825b1134096451d83a61a04226851d1d990a4e226868103a60a4a13fc1d30d02113413f45eb83a6113434085ea891711340e9848a8a4f074c340844d0a4d0aee0e9844d0d020aec75345db83a611342ed4501889a074c280473583a6113427f8dd4867711340e9833a856711340e982b2854311340e982a0824311340e98120850313bc34082d105ba0a02200c44d03a610046d745fb801617ea31fc44d0d02074c31f45f185a217c21bdc2d106f517d616885f48a430b44290450985a2142231ac4ef0c6918ce2778632857b0b7415e42c385ba3bf4161472989de3ca2357c4ef1e551aae35586af037d13c659b8b47094e13c423e44899656046c311848889bf137c30987b70e511cce1dd89ed16660b2c1e7472f8e0207b45a3472d8e4603140e2472b8f361ca65eb87948e4f2cec28981ad07f91c966dc824d1b751c8e1f483f1168d0ca61a5803f06511c8659a809d0b120e321c5cb3d0b3e0e2a38fccef0e1e33b2108cb351d6a0f94108471d82f21cec10d471b965e1f9a38cca030ca2161238bcf5b1eba10f47a18f468e2b23340e5470d9ea61b547aa470583a6113415984050676154c6ad4703939e1ac44dc4325864a1c061a38349168d1bfe04e809f08b91bf647d89cb13711bee594810d16ca0442304c61f0c12082237cc0970472086a37bcb331d3214f237ac7cd1ad91bce27782dd1e622cdc73b8b331cd639fc74d8ead1d823b547748ef7057a3cac79c86ef1e6a3ca41ed8ef51dca3b4475e8eab0de33a5429e46ef85a23d3435a863d0bea1424376c3750dd717cc374c3bf0dbd1b9e53284bd16711b961dd83368dc321e404e8b28801711346a486db001513be59d8f2308823c92226cd1102f2344a168c4ef1675074e0e9844d05a11b7e7dc828c8db7089c09646bf8d7e189432d46d996720b2c36bc50b092d082e1058b388dab29e453b81ca8da702d434283d28da30eec4f683d88d9f1afc3128208828f33bc0a38cec8d9b016459946698aea05342b7427d966a09f4334845c8d972f14201442f885e2cda163c2c7052d0da61b48b2c8d772cb43d987410b9d19ee7558ec31daa19ea1a9c35303891ae62788b468d6f1ecc0e546b59eb63d741bf8f411e8d1a9645e85c683d335b40f48d6e8d4736e44238dba8d4335dc6bc869f8aa6356c2ec469d9af235242ec42119d7a083e7688ee48243083c09082108463356c1188d7d1ac63524113469b9d2a1a667348e7e8d2f35b43e48d6e8d2b3d4c53c8f548d273b741fa8ede8d232ce41068b99093d1a3e79a8f468d1b025c1218544829f2cb4141874d029d1a2e6c88d988d13050459546879b72212c6dd44399dba10e476f4673814e033a253c4a70ce5053e0a785c88cf718bc32586311dee18cc15e867a8d0702d41e7415d99de33b40ac815d0389059676a8ee882af05940ab85ce8d0338841558e228cf718dc79586750cef3ce47a58f5a8ceb17c428483750be60a641df82b88ce712945a346719b3236b2337cb2b0e1219ec2ba458d965219a444085aa8983163426042ab84fa0aac59a466d967a167c144466b82c2057c5a344c5959a2cf426281f70969199e594843f0ca2184c1724663966e2d241de8a7b0b0d19863c7878b09b1197e3b7876d037d196e30882088cb30c945c983288caf1b0459489cf0cca1c2443c82fc8cab281450381be8ca7230c2e341e383ba078c18a41f5837607d40b7465194c2298c0e540a38146) (q (ReplayFast.packedGroup 6 0x17fc0358ced0486092c1268d49044e131c76e84cf03b61fac751853f1f423bc42ab8f8f165e373c36285670d821b1c35986c910fa08ac5958cd9198632ac09082910e0a151c35085e11b1a362c2f38d9d1b3217a46d885291b5a37746e182851bb20abc29585e30a3639bc7358e850c0e0b3407a8293077604dc09c826f00ba2d7c5968d5904e61da42a9827704ea1aec12887e30366170c74d87870b7a3ab430d81b106ae010408887eb07762cb402083570aa635646558cc319da35243f781cb0e1a1fc42938f631e861912088cb3702221edc1708b391e860dfc73b8f6304fd044659b86bb07761fac29f853103961fc43fa81111e823d0c1418a450b8e0aac11041118a7e3bc42aa8d810aae3e3c7b181108363373c6d285551b0204842a38d8d1b3a36c46a4822705221a846c58d990a52377414282af1b5a370c6ec852b0a3639bc38285e10bce17a47358e851ab22cb42a982511d3617ec2ff822b0bc6181c3f58ea31d5a186c59787690d763b7429f8fa11de2155c7c785310a9e2d1c7b182cf07f2137427885030a4e3d0c2a887bb06b6191479784f5094a0df424f848103620bfc27445519e8613746ac8fa10b9e064c24f84a701be3cbc745855087f304842a38d8d1b3a36c411382910d42362c6cc85291bba0a141578dad1b863764295851b1cde1c142f085e70bd239ac7428d59165a154c1288e9b0bf617fc11585e30c0e3a8c756861b0d762ce47a082e11cee1edc0e583f906ee2cdc79884f504fe11f406f8e8a852714c42aa84cf00d62cbc36086c91b22076c39284c700ce092c12182391b4a084c0798567059a1acc66182928fef10dc59486b3165d1fd61bf83f916711fce77285f906ce3aca088c1210a8e36346ce8db1044e0a443508d8b1b3214a46ee8285055e36b46e18dd90a56146c73787050bc2179c2f48e6b1d0a3564596855304a23a6c2fd85ff0456178c30387eb1d463ab430d8edd1f4239dc13f40419e621fbc0e587f11e623cbc59488bf0b8e285c51187930082044420347f191ae236c1e847ef96521edc39580410222101a322c1210a8e36346ce8db1044e0a443508d8b1b3214a46ee8285055e36b46e18dd90a56146c73787050bc2179c2f48e6b1d0a094474d85fb0bfe08ac2f186070fd63a8c756861b1dba3e8473b827e86b73a2c1ad8e8c8aa339dc13f4527965a0b842a883778caa22fc2e342cf8776149c1dd8503059e0f4446f83768a4f2ce446f822f07a10dde1dd83d1092e25f44bf8193105903de46385c681eb03dc07a813686af3a34745835716650a4e5978567047236442aa806b0e4a14c426384cf0a7e155c7c7836716561fbc7788edd1b9e36946c08cab19b204842a38d8d1b3a36c46a48ced044e0a443508d8b1b3214a46ee8285055e36b46e18dd90a56146c73785fb0bfe08ac2f187050bc2179c2f48e6b1d0a181c3f58ea31d660f7c4e08b351396398428b8e9b1d5a3b0431586311ec62cac7d083770aa62ccc02d853d1ab23a541498eab0bda3af42fc8ed71dd63b9477b8ef5057a0f6c35787290c6a3cec73b86450a4e19023f7c13908362cca375c40b1cc2272c18e838c86b70d6c59946418c820ada1bbcb2b165a016c59942cd965e1acc59486c116561b1c3628b3b0b760b347598eb506f20ddc37582f711f22ccc38087a306551bae0df87e2859b2cbc36086c91ec632ac67686b31986352466c82b302422cac6e782dd1dba1fac751853f1f4215546c08ef1059a2cbc59d85bb05ee1b0459586c910ba216459987010772106c1a081390a261454285805d0dd50b3676482cd0fde2cca166cb2d0ed222343f1878711f22ccc73b8e61083614f409c83d100ba0b2c59c8f4105c20b343db83f88fdf2cac20d805b02711bae1418b388c8b3cdc7a686ef0c7a3cbc2f8864506ea3d7437547eb92721faa3f6c0db0fd70d9c59a47e19cc2240a3efcb2f0fc91bae28486ea8fbb2cbc1438bea8eab1d54212c8fb08491f6e289876916591f6603582148faf2cf42b18ba70ad11a762fb8d5b1ac61a72348cb3909560624348461f9656187c38982948fa703240e247cf8426019c10c47cd9b4a14ec3e5cdad1b851b6e5948cc30db51f263028ddd0c1e0a141ef82af0c4239b43188e830c663a6431b8ead0be23b041ba8ed50dbe3ba41df8ef70be60af428486778d5e19da339c2df0ce5116611b84588f8b2cdc39b845a8e832cb43d987410b911ae649f8943037d06c603a802b036113d627a86b88a5337242948da51b591f0659982eb04d91ec632885ac88932ccc1168b9708190b2622482c88f5f1dac30682088d471a8c34381ca8f5b273c4dc47ab84b2024e0498b2e8603134c26683008f5313dc22f4761815e163a264c0d101a606ea256c4ad09922ce40e28a6f0ec11e9e2038b468f4b1abc79c47a389e612140a18407082e07b23d0cb9107251e3e33281ca8f1b144c323450d9672143424b44bb8976299459c47878d8e1b140df413182622dcc099478182f215f23bec65d118e06fa1e9c3d5172e0f4a3b6cb35072e2d9c1c846e980b60f322a4c76d166d0b3611385dd0bf617fc11586050c1e0f7c31086310aa635ec6c68d9d1b62371c6ee8285055e39b47418e991d5a3b0476a8ee91dee0af435786350c6e1a842028d8b0bc2366c2f38dad0bd2370c28f8dd90bda14ac2f7851b0c82) (ReplayFast.packedGroup 6 0x2ccc59d85b90b76153c5978769165a016c59d851305d61d2c04384170909021e59d82eb081a1c02038cb2f0ed2153c0208025167616ec2dc804f16562cb43b78be102f21fac599851300b601c41dd82cd026609941b38b3500da033c1ce872305d61d2c06c834280e32cbc3b48b2d1676144c02785b90b7612343f585310aaa153c4de852309f213cc10b80cf010e1c8a036cb3703b6027c04b84f905fa16ac4dc853302b61e0c0ce826d09b2194459c40659ada10a46b7404f966604446e78d910aaa36045978769046236346ce8cad00ce14c403280f905421a746c58d991b6614a46ee8285055e1fac2a7853f0aae3e3c0208025167616ec2dc804f0ab2398473689bd0e4a17ec300822b0bc635240368edd1ec63cbc7518fa11de214f4305807119ae1c142ef8dc31bb214ac28d8e691d0a3a64756861b0142273c594815906ce3acc760862b0c6218cc07b8b2b165e3694447881d0ae903de2f085e70bd2145c74a8eab1d7a3b5c7748ef7057a1abc79c80450e520f6c77a8ee50bf217b473b851e81430d9c59a407196761fac2a785550a6214fc2ab8f8f008200942dd85b9009e26f4010801f05be2ca44e783671669013e597806501f201ac027806d17c22cdc010801f00e2028416f8b29139e0d9c59a40a193520eec3f58b2b13da0f445998367045e0b2c59a8b390116281407b4071877604446e78d911b022cbc3b482311b1a3674656806705421a746c58d991b6614a46ee82850e4a17ec300822b055e178c6a4806d1dba013c5968f6316763cbc59b81790fd63a8c77889b905ee2ccc73b85130e9601c409f8b2b19ae27b43828ec907a2177c1b382cb1b863acc59c8dd9087a14ac28d8e6f1d06181c37b83df1d5a188476086310c660a4a038c0a1165e1da45968b3b17c2123400f80191652096c0a5825f04ba16a40be81f104ea1dec0bd84f303de01c43ab81d703aa09c4137805f103a15c21b0c305079900962a78b33004a2cec5978273091a1da4596878c8297052c3878b2a804b14c42aa849f0aaa14c43f58025166601040ba854f167616ec2dc83f9012e0d8459443f9967601ac4de83bb1666085c125824306c22ca4380833d0906011c4dc82f709b61dc401683f88907120c323449f80d201bc10b44838a0a1e9c39743f9817a06ea1bec8fb11f20b321b0cb2f167621e45f58287091a1da43c68b2c80d701940358216865f21e43ee42ff96520bf45de8482859f1edc35b42cd965e09fa149cedd1f423b241e88ed505963ba47a08360852308c42a98d7a804b2cec2a78b2f004a12343b48b2d0f1a2cca087c7eb13da1d74291408b81162cba012c4f90aaa14c40d982910aaa14c427c8215081601040ba827306ce0b6c59a8025139e043a148c29109f20854205827302110a4620589cf166a0e34154427f8fca1f8c0df41b3965e01bc0d94215965e01ac0d9c21710fa1f7207cccc1198601ac07c821683633cbc5998e770dee14f473f8ead1d2a3b047558ed51d7a3ba47688ef71dca0af477a86af07b63ce4394804481e7008400f801901e504462b38b2e81e71164339408b911e06c2033c021003e33bc676815d02962ca438f8b2a808b2cdc7978f351e9a18f42f883750dbe0efc2f987170a11010659785550a62022c3e780f3008a010429f854f00ce16ec59d406796660d9c3f587cf16762cd4263887d04e612343b48b2d0a26021c08882730ed212345968513010e2cd417b8067137a13e410a824b0e021122088c0db13720eec20584f9042a092c1758110811701943ec406784e61da4596851305ee1d2c246808710fa131c0ed83bb13521f7c1e6865f033a191c59b8701150e092c1978437042a027c17e85ab02b61dfc36a84d8808b01042988555004200642a7806708b2086421b8215165201144428b2f0fba1da459d8b2d0d9a1f7c14981f480cf2cec298855500ce0854035824b042603cc045827f1b0236443928da5036601046a484c7099e1fac29f8ef10aae3e3c2a785bb165e159c43e8769165a0b345978769046236346ce82271ab6358c5968f631b9e33b424683bb195a3b742fd87eb1d463e8417b8b331cee1f7c02d8b630cbe2cac66b874b11f2191c4f681211cc22cdc79783d10d4214f4088848506ce0b2c6c584071d662ce47a08d99198210f414842cd93722ccc20583bb00b62cac4f683d106660442149c0010cbd0a466d687050501019e13f848d1b4a01046568d49044e155429884c71dba1c940ed8d811b2217ec3f58ea30a7e3e8477885571f1e153c04f809b012e13e40328067166a3acc5948cc1137233b410c888505422ccc73b8de705fa16ac2a385dd0d42056c3f0853d0f061dfc3bd8d8d1b1635bc6ce8d991b5a2cec5978dcf0fbe3d8c3b487db0cbe356c323819d0bb22cdc79784d9080a1c343288f43050109fe02085550a6209fc0338273043109fe2aa80410a6209cc109427795b61602139cb2f10fa09420d9c0410aaa14c43f5854f0fda26f427c8213042a022c079824b167616ec597887d04e6094459787eb091a1da459681b3168e104c599427389f20854597821310fa01ac125808b08160bdc2638111166509461438bea836713cc283852283632cbc14387e50cbd0446597872f17d6141427980f58e960a1a020c5310aaa1fdc2aa853100ce084c0798d811b2217ec39282391b4a)))) (q (q (ReplayFast.packedGroup 6 0x35ba295c23d1b8508162bb82048a4f2ce42d78bfb0b7d0d4e7ab8f59087a3cc432141ef9ea63d5453881ee822f3a2c746811706a5148e2e785c9009e145419b451b97821e6228cc86f10f62d220cfc19f16690bee3da87b905f513c600281ca80d701ac020449f9672127c28584e580fe1282267c50b0945088659b822109ee132e041847e833f1e3c0cf44ad965e1f9a079c09701e5127e36b8b38847704fc04b8108846b08ec11a8b4689332ccc1a08b61045912263d9859489072ca409f804088eb10443d342b59bce04446f2412d856a04b422d8d62825b04b46bd445b9ada35bc6ad8b871ab10dae7518ea106d624e459a41ef9ea607bc7aa4429966e1cec46783f98afa2fec22d43db8e221c4c0e543b38a2a142c2d643978d0a19a2025c06b093e012c06743959672082c28c82cb175a12621becec11eb63b547a58ee9029a1e921bbc13b0f590d6e57c800886af03e419fcee51dce14e476485ee80bb1ecc39b8798809f013c02e8b2a865f0dac49a8b3485071d142da425d8c4e10320f3cb2d113e0a0a051cb37159a194412e80a30e6e1c520efc1df03ce0c52192cdb9049236ea17ecb35072a2dac1cb42f187761f0216ecb3d0af61f5a16ac6010bfa36e46dd8db1171a36920b4c5a902d216aa166c48506490abe31882ae85870b0c15742c7858618ca15ec52b0a350ad60968d7c855f1abc31a42938d5e3cea148c2af0d020ad47394275855e39ba138c2af1cd9096677c82bc822309644428b2881830cfc3b940398072030200ac0150221097e46c837684bb1c6459b425b8f1a2cea11ccb350b121932118c76b0d7d085608a8488840f191c59d41f185e2162a0f7c4cb0959075e3248b3a83ab17dc2ee41b3939e1aa44de409981322ca209bcb2b014e04da0d8c46d052d05f62238b3882f72cec171815b89ee13920a6cef70579044622782c681ef015c09c40d582c605342e740bd888611140dd40a1939e0b52045c0d5040e2ca2043cb2b026e2d7c09c40718c6218ca036c43d1671017e1ab835b168d013e02f86291659012e0258061042d01065948097067900960128f2f195a019c39281110aaa36046c885fb0fd63a8c29f8fa11de2155c7c78531165e373c02780711dba352411382dd052236346ce8601045603dc43c887d1986022c1508da50bba36c43508dc71b1637746cc82851b5a0abc6e185e31bb214ac28d8e6f02fa013c0888dcf0e4a36442aa8d811a920b741488d8d1b3a14c429f8087165e03dc43e808b1b4a36c46e38ddd050a0abc656806710f2330c15082270bba1a846c58d991b5a370c6ec852b0a3639bc2fd86010456178c05082170486092c594821500e23b7401287eb1d463e8477885571f1e102c29284750dd639a4742860700da14c42aa804f00e201040508b2f010e03dc43c887d08162ca410a847501a6011c10b82430496153c59d85bb0b722cec1dd8b330e021cbc17587a30a0a11ac27480bd02b501b63f6836705ee3acc1ef8b331cee1bdc73f8ead00da17a42f385e10e0a3364092812702f62cea0bec9b9137a2ccc73b837d1d06398430386f70a7a39a47568e7f0c3601b474a85e91d56179c76185e10c561c143188cd90c6627b476483671d663d8c0d8417b966616ec2dc87010e5e1414206415b80e606ea087cee501f31ca477a83da81ef2cbc1438bea81b321e412840a1965e025c1978b2881172cbc010801908b2085c3ee809710f22ca2043cb330aaa14c429f804f0aae3e3c0128d491cee04446e78d911b0232b466b81210a8e36346ce85f70bba1a846c58d991b6614a46ee82850e4a17ec300822b055e178c5958b2f00ce1fac7518fa11de209cc447828710f22ca466180970e0a06cc10b85df1dba08e46e18da51bb2178429585e70a3617a47378e6b1d0639fc30386f71d5a186c03689b7137227b47648367166a3acc7b180a080e301a40d9406d9e5e1fac75180711e5e1fac75188fb00d901c613f88f900db3d8c730853d0a3e3a542f68eab1d7e3b0c76b862b1dd218c477b8633057a1abc79c80450e520f6c3f98ef4809f01b466b8071165e1da45968b3b17c2123401280410a7e3e842aa8d810aae3e3c2a7808b111e2ccc28980d9165e1da45968b3b0fd62ccc289804f0b7216ec246854f077626f429184f909e6104c1d9839b010d036606c89ed021e1a14268856f00be0ee419b40d9965e1da45968b3b0fd62ccc2898e770222373c6c882311b1a367465681210d3a362c6cc8db30a52377414287250bf6180411582af0bc6356c7b18f2f166e05e47518ef11d920d9c3498b351d660bac463874b150e35242ec80d913de27a405089b911f20674730845b0a7a39b456d8ad70c1e3a0c1ef8e990c423ab43188ec10c663b547748ef7057a1abc79c80450e520f6c77a8ee51da23af47558e951cfe39a428d852b1bb2370c6d685df1b4a10142ae8d6f0dea198a050ce7716663cbc0338725022236444e580a081b339dc5998f2f195a019c39281111b223a8c7788559137a028673089cf0a7a39b4661860f1d061c141ef85df0c42370c3188dd90c6614ac28d8e69036101b6599841b165e1da45968b3300b62cec289804117c201c4054808b009e16e42dd802502f21fac2a782eb066e10343a580d9068e0d9c1ce8b3500da021e067824b04862d1a038cb2b01522cac038824b0486) (q (ReplayFast.packedGroup 6 0x2be20d80ae8207040c26b4153852e07f20a8cced02a2054a002c00507b504c60988b2a8ddf05343d286ee8fff0a4c7a547fd9cc22ccc73b853d0ee11fee2c883208ff339fc3f4416199de058467647f78e2208f46e147f58bba181430547f39dba3b7c1f583f3168d1fc60a687ad1dd11a566ee85ea89773d4c25d8f548b430fd42d0464b9aee1cea00ac2ed002912f67978ec91daa18bc0388b371d7a192c768814d1e5e0adc3d28f531eaa1a5402284bd0006043a057c373015d1fbe0a68ee50f4a03e402243f78afe0fda31ec3730c79005616d801503751fa674a875c8fc3025c16947df8b8a33bc676815d134207ac1ed4087965616441e38143010d1f6e1af82348fb3176420246f383f207ec0dd46ad80c201bc1e945ad8776270226bc6ad06ed07be79886f70e523b047648ed50c5e01c47a08b390b5a1bcc3ae8edd1dbe1a4c26b89a703dd02be05783ce8fa710146cd47d1880a17823e4c31507a91eb676e8edf0d2616823d4ce6b1cfd16864d385a08f4f3b443d1ce950eba3af21d8c65107611e3e59982bf068a0cd23c6c589000a1a8a305cec91b62153c6ee85eb04e236b46e1860b1d06376474c82850e5239a430e8e7f05a11c466cd87108f070a146cd8dd90e2336943e68dad0e21135e7648ec30ee50f561ec83d5057e135a3bec6011cd1163e6ec8284811f023c2c7406387b2018c39c477b809e079c59547739daa18bc32580710ddb053431b87a51e963d6c28486ec82a7054c5a34297858a0a5a36ac5910ae612d2340c6810eb9140628085e889c33d4c36a8f54889b1ecc39b879685930dc416441f19d7e3b4419f84e11dc9015602a80d303e1094e1328252882311340dd4035807a00d2098c0b3026104ae027812a840b095c20882048ea72cdc2bd87528bdb22545f382868b9f173c2f6853c8ee3147c2f6476b82622caa004c89700111bc659787e68db705d421846a58c261c2c172469b91b21a9223dc47b166d05ce13c8b2d0396188c0b9416782ce05ac41646819cee2ccc730853d0d351926173866508d1148629086ec8be71a4c0e285c59dba0fbc76f45ad9cee2ccc7358e7f0de1000e76e8edf0d26000c21c4583966e23342c145899b7209246dd4215890e08543118bcb0ae1155e76e83eb1dbd074e32081d309c30f94759444d85b613821a9cb391e823d1c1a943bf8be60efa1b5c92b13da06ca126c36b049a162215bc24d0aad0ad61b5824d0b59074e1b586490db60ad415b868103a611342e28ef284570dac126822a808b093402246ef849a1bba168c36b049a0b42379c24d06d61bca382c6db0c921c122f6c36b0bd913fe32486db09fd18761b5861c87bf0dac1ef451d86d6192436d82b50a39173e32486db0b9d122e32486db0915176e32485da8a03192436d85008e6b192436d87348677192436d833a8567192415941218c920482140c24d06d60a02202c6db0809100636d8649080117ee36d85fa80171b6c0058d8f1b4518fe1b586db0c920ad431f4375849a0dd21dfc24d077d1d761b58eaa8eaf1b6c6c6473b8db6362a394c36b1d59029e0538132826f098c0a4813685771b6c1b586491cee0aea376c24d0bea1bb238cc23d1b491b5625d81db0da91c5e1268f2f0bf23bac0a687a506ae011238acb3d051207e416d47119b8a36442f0470f862a2cd237ac6db0c92352419d46eb848a2d1a2f2c5e505091ba61dd89ed07a11b9e20c82288c53233c31446df8b361f9c59e424d849a2ce47d08afd1f4509367d085a71f45078e6d9852883bf1ba4599411983c6077c08c4249849a09240e246db9b0218ce3f48b2e88ff18cc16e447b88fe2df423d46d788b2151215ecee505791b363d28f4a8d972cf42cf83ac8b072cdc53085828d5f102435745e78bce17a2364c1c5007e1ea235fcb37055215e423f46b785d61c045a3850506811abe01f832c8d432cdc53085488d3b0c541b383988c07102430146778c922cac66c8147056519d6599841b00b619ca313c6b30c4d171e0df86b90b8d19ce599851305d60cda326c17502dd0a8632482a10db51926655808b195914ae6cd8dad0a5519164e5813b0ba9190e1388e82873f167c1b3857f06422ecc1cf463d81620f3a31ac43b05b918ce3f48b2e8c630b4c121870085430a84090871f19b118a659a89cb0805189e43c8286846323ec118461b8d0a262230acb33057e10641a0444f966a13bc3be8468831b2ce422782cb031900c60198031064d180e59a82a90d9516861f789a10b4118061428dc31bb117f64218594857b03e479a4285856a0af2115c2b505aa36cc1158dc70c0a3774307828507be09c43108e8300e23a6431b8ead06fa19d22f4c2b50bd117ae15a82848bc70ad430145dd856a08aa2e7c2b50bd50aee15a82ba85030ad414045a18b4207122e1cb39059613ac03f84968b7f0b6c19045bd87761b4403187d28b5f2cec22384e8884f23ec21345ad856a367c16a8db10456153c3e445a98322128a2c5c9ed01b5018e1ec8063079d16267348e850b02181c75686151d82188476a80711dd218dc0a686770ce9160674286f68acf07ec1b980af0119155e75e8ed70c5e01c431b85f106ea1b7c1df85f30a123d6c7a587a5029a3ba432585518a723b222a7cdc70a5214ec34544bb89761b9c0e2444188822cea2a3c4fd09ee1362299cd6d0fa2) (ReplayFast.packedGroup 6 0x17fc1ba882a8a63013c360805b111e15bc4368ec9052a335c09085f7025a002c02c80531de21f9c7c78287036615646e7827310e6330c730880b1b2214f473b8dbb1b3a08147b185ff1b6210f41a98d4906ea371c79784030c1e1a546cc82711b5a3a0c6e18e990b1e187473487c3100e1dcc76a8f410c5e1b7c03883f71d661bb475e8edd1dbe1c5c2d087fd0e2614862f38ced0e0a1782232cb37087a3cbc7c78dcf0faa36446cc8f6307fa20ac0d587151e8110c628983d913da3b24062888f1b4a016c66b812100b2014c77886c10fce0a1c1398dcf10f221cc0b78cc31b22398429e820506a63d8c0c18d491b5a100c6cc43d9817e030c23541839e5e10f473b805b19ae04842fb812d001636446ce82d51b9e0dd429e860f1b4a36c44f68ec9111e014c3608f8f0b12371c34a82711d063a6430e81830dbe3d043b9877d0f85060e02989ed1cee016c66b81210bee04b40058d911b3a0b546e783750a7a183c6d885891b8e1a541388e831d321874797843d1d923e3c0738f411ec61dcc6a487c3080639a46cc87cb0b1d05fe16d8025035605fc0e240e78b7216ec4f683bb00b2016c029804f0a260b2c2358349068e039c16d80250356060a073c32107b21ccc2de857301ce02d431881dd0ae219ac14543538af611cc14f82a5086e1f3c3ed81c5037601f40d58430840b39dc09085f7025a002c6c88d9d05aa39841ba860f1b623e3c59b8f310af62e4c15482a510d23acc2c483df0be607140ae8dc70c4200943e7869500e220f423282711e8235247a98e830c6e100c3828e990a5617843ab858f0bce3b5473487fd1dd21f0c2f781f1029a190407c87a51e6a3d2c35a83530a4105be3f186c10dfa109c32240c58aba1f9c062816e82e313ec102416f8cda02ec1b9885a818b167c438805b009e0fd42dc85bb03ee016402d8053009e1b043f382ab0a260eec4f689e913de0e7c326869f098215cc298888f04e60a1c3ea880f103e207443d886f0ae20ef406282f90df205c40b746f98776016402982ab08b20be40c28233016206ec05c834106921c0433583d48d3f07dc02c80530d82144c19085bf02de05c43ea8025038a0b4c05f846a88070754325869f0e750fd6360888f103a15ba062c02301890f560ee828a85f30f540e283f50df2100c2d9878114f60be2326c1f70af619342df487183ee01643f38b370af619342df486d911e0a3a2dfc59f0b7d21ae28982d3089116b64e584250b5921a659b8177086e021423e48679672166c0c64865817e030c1a14863860a13b2430ca8709d908de11b884a867b02e40dd408d81520b4a01dcb29099206ec046803b01020b7c19e485f9656106c098485d891a0ff242dc5130e4e21341fe48598e5a0f52062c0c507a9214e029885186961122427cb290d6621e432b86a50ca121360d581ba909705dc21b48459b8617aa3fdc5730ff5202615088089083130425a483f901636ea28ac515167519de5948cc30ced147674c861c83a714740e9483d967a10d42cd832090130754325419b833620220f7c1ef166d1fe6467891482f710ec0bd46ed9e5e1d5c76a862d00e21bb2158c7c30ee5067e158819e8f872ccc73b853d0ff113be17387c306b90ac646484ee851b0ac4146483b815204e20a8c15119dd085629d85e483cf04bc09e81e6822b045410a41838306071241cc2751d051d8616d8760906f11b4208435b93de0d6a3a8c6550ea206fa41ac63309692006332880090672cb43a6814f0b921ef40e5483189822b343eb482f81161b042418b2a85732ce414485a70e9a149a14cc299057120ae5998e770a7a182a0a9c2db02a520a659787d4904f04841508cd7198220962b3805508d91f362cf863c870f0d9c1c347158b361c540c547bf8f9a163a1edccef07b633b23dec7bd0f7e2d22411c1210bb1208674c8756903315fc04e8216902f33bc3358cec8503177c7598280902b159c20843578bf20d5a409c39f1d651bfe37f82129023014403c4773900e1dca3fbcd911b32177c3fb480d9dae3ba22f4cd910916179c38c85e8901304bc13f46318c6209043804729823a041c0cf46eb9b7236ec12786ea86fb3a0c1df8e9906fa1422376cebd0dd9178e3fe8716831b004c007818c820703f4081425f8202041412f42918bc60a422eec5dd052118162f1860486eb177430242b186ea0ac214cc37505311876394861c900f1ca476147578e523b02096c12d0ead17ae6ef85ea8e7735e439d45a78b4e2bf459c42818bf60a0215ac00b05691ade35b8b328b7b27b42de47ef8faa2cba36ac6d516790fde1fb8b3c8d4b1a9459445ed8bda2cba1cfc39f16791d6659983bb13da1d6420647118faa2cba01ac0d30069159e068856684231f5459741f183e20842295c52b0e2101163d2804484a72cac0a18253168d1dd659581410ee91f6e0fd8091042500166778ced000a0572052caeb1311023e052808e8e6b278413b45e98e6a17a2376cee91da21fba0a5c0711dd21bb2053cb2b0296029a004caf7001104de09b8b2a89ff1f6c22c425985ce194412c81ca86fb1ca41be42159656046c10a428589fe0a12402c2e71311200e33e8988900326442d1475d880a177a2d8c66b0ae9135e4c189810a4d096646e88cd0b61083e107825883fb3a5c3ae40ed8a76370a073c0ed01ce2d1a037c06f07a1))) (q (ReplayFast.packedGroup 6 0x36c21342058af609344478da50d82144c1dd89b107b20c642dd85b91b9e18cc139828706421f5413f8591039a21e429e8b9310a6330c1a98869038a1a343e7806b0e0205d4179825d19ae196c10243198c660b72126c1f70b3e0c8203bc2eb00ed04261cd839d066d01de289807717660be422a8ef10d821f9c319824d036626f42ac888f1986102c73082a102e21f542fb8d91025a36746a484031b320c6434282b108920c14183834909ce06b4246846d05b609cc2b380910daa16c4084431999860a842898bb31a92100c22a8dcf0bee04b400582d506ea3d8c429817108762cdc2238b39087a3cbc7a08f8f052a0ac422480c3060a0c1c1a4858909ce20ac0d6848d1b4a11b416d82730b3e159c04886d502121b9c2d842f98b2e1b9a158c04f00b615ba14ac81d101636946dd882a849b1b0403b86331de227b44f489ef111e05bc730823b8a260f641dd8bb30fce0aac10e81ad00b20d84273421d9ec6373c41385f7025a002c28988530faa36446ce82d506ea162429e8e771d9210ec59b8447167210f47978f4108aa2ecc2208f8f08da0b6c06287211a92100c6cc882b1b4a167c1cf84590162131475982330f8a08ac0c28002818b373c2fb812d00161f546c88d9d05aa0dd459b843d1e5e12346a48287080621ec4378d99077a20ac2a48da50b3e131203bc2eb0a26031403b874b060a11220f2c7050f06093203bc0c500ee00ec28980c683bb0c1422440c790c6112201dc88f1de21b043f385bb0b720a1c06d81b3137a15646e782730c6621cc2058e610076330c0e0403b9b4a364466182a10a2635242018d991b5a39dc29e8e610bf617dc0968d9d05aa0dd43078db30a521a541388e831d3218747b18f8f10a611240618305060e0d242c484e91b8606b40d5858f05b639a43e1880700760b6c061857b053e0c840dd8591012218c4063403b966e3cbc0e38b391e8210f43b982b71d923acc3428389013a0fdc14e803b021216442d841c79e5e14f473b8e61054217dc0968d9d080636646d985290d2a09c47418e991b5a370c2c78e690f86201c2fd82d506ea183c30e8f8f04da166c20d83f70642335c75985731d7a205c76b87050c5e178403885e70bc5070673b853d1b9e36442fd82a10bee04b46ce82d506ea183c2898d49080636646d985290d2a09c47418e990c3a3d8c31987e71f1e0aac2ae839f08923acc18283490eae13a40d681ab0c9a16fc59b8f2f098215cc21e881703822cdc2ae87e50a2609b4165841b02aa0fd4532812f0caa15220e0cf41056e1f0c734858f0fee1c1466b8567067a19d20c6c38906f2158a0aac59d0b51031e183870104aa042410e8155018d01de06283bb0a2610340c6888f018a0eec4f6826d1e822ce428986e501723b24206886513de27a477886c10fce0aac14382730c6621e4439816f198614f41a583050b120704437887b10e609cc289880f103e13a422c839f0b3e0eec0d681ab0c9a05fc2df81bb166e130404880b1077a086c119807705f107066d280f0831b0c14276415f860e0c0c182834b0a7a330c102886919ae08ec16940f19cee39846e78d910bf60a842fb812d1b3a0b541ba860f1b62371c34a82711d063a6430e8f8f1ec613a46a481ad0356100c0dd8d990ace36b466b8dc3040a163c1a9843d1cd23cbc15840c782ee0712062c6c10a26013c029805b00b20314246876f0e960ff407885bb036a06cc4de840b063213cc06380c5091a144c1fe86c1036a15647308dcf00b6335c09085f7025a002c6a484031b3e0b541ba874b17263cbc59b84f30a7a18cc2dd80f11ec6014c0278ef10fce3e3c21e888f052a21b42b78ec91cee1f5440e880b0c1e36446d28dbb1b3236c42948dad0d2a370c138858f1d0639a437b87c30c3a1dcc7a0859b07ee3acc37685f30fe6095412081dd02bd031e59c888f10da15bc13f86df09d60b2c000818d0b86031c16d81bb038a1b4c04885d70eb61cb20afc15f051506d6289863300b6335c090805900a61a7c28983d90b1239dc4f68ec9077612341fe8dcf0b761d2c07887691ab63d8c2fb812d00163bc436087e71f1e1f540b78d9102fe39846ce853d060a2e4c27982d51a9211ac59b8f2f06ea100c2ec82cb087a183c6cc8f411b6614a434a82711d063a6430e87730f8639a42c78dc30fee36b42028da51ada35bc2cf81e503c22162062c05900b6014c02786c10fce144c44781c10c6603144478da500b6335c09085f7025a002c02c8053009e3bc436087e71f1e144c0da80c50fce27b421882dd1b4a016c66b81210bee04b400580530a260f642c485ff00b23bc40b78e611a92100c6cf8db11b8e181423241b5852a21b42b78ec90cfe14c416e87d7166e3cbc1c485730aee10f43f18eb31ec60ff42768dcf0356071c0da8d4905b61c546ad8d6d08060a247a085d91b3e165c20282d51b6214ac2a785eb0b1e0a4413a85ef1cc213cc126866b0be61fcc12a864083832ce434f886d0ade13ac2cd82cb018e063410585c305b61c540e081b9038a1b4c2dd85d70d5a0fa41f8827305161214274469f96720164029859b059606342e1846b05b616f2320c241051517be4e58425137d168602786c100b6223c2b7886d19ae04842fb812d001601647788f8f0a2615647308f6307fa373c0d58d490faa202c38a84031b2236ec7a08d9f1b32) (q (ReplayFast.packedGroup 6 0x197c495893904de3bc436087e70a2616ec2dc828701b6373c319887910e60bdc0cd842704fe330c6c883190306214c7b18b371b4a35242188f531eaa10f425d8b390e4a0b2c2cd84b30a1a07240e3403b8a260bac044885307b216244f789e913da0eec01d88270bee04b41558bb3087601dc22087d51b2236740b884471e822ce429e87e71a92100c6cc8db30a5235242018f631cee3b242fb812d00160b5459b843d1e5e09bc77886c11f1e373c319869502de0a44730882b1b4a09a4130839f1d6608ac76e8edf0aae1fcc1f986b709e60e7406284e6811300ec36089bd0816156473081b3104e17dc096800b176610ec03b87d51b22367416a8b37088e2ce421e81711e5e3d0422a8ef10fce3d8c6a484031b3236cc294860501120bac137851303ee09a4130881d05621124182870109ce1b540d682da8113369429e8e770c1e36b46d9852902e20bac13787e71f1e144c6e786330d2a09c47418e990c3a057c6e1882b0b1e1a1473482b10f8611240738807060e0d241a386d5056e3acc04e8387037a02243ad41bd8b2e2d1a0afc2eb1b760c94392880b056221aa01dc07700760bac28980c681eb13b424d830503860f32063c49b0386031a01dc15f1e5e2cdc175853d00ee09bc77886c10fce3e3c2898dcf02de1f547308d910bf600ec1dd89ed07b23b2473b885306c2162421e8f631a92089c0968d9d05aa0dd430781611b4a36c46e3869504e23a0c74c861d03e23d043b987c31cd2163c6e18dad1b32100c09082a119ae330c0ef8879060a03d201dc07704de1b0473b853d02de39846e787d51b2217ec0d98cc3054217dc09682eb0a2635242018d9f05aa0dd43078d991b6614a434a82711d063a6430e8f630b7216ec0af8ef10fce3e3c0e08da500761da43a58d5b060a1764224804f00b606f41588d6d101610146dd852b0bc2163c2f38e690ffa1f0c75f88071dae18bc022886d1d9100ee2dd85b900ee05bc73081b3198607046d2863305d600ec0e48531052907c6175851305960bc423581c3060a13a20b0c6330fce3e3c1cf8eb31cee14f46e78d910bf6099c66b81210bee04b46ce82d506ea183c1ef82610a260bac42985b90b763cbc1378f631a92100c6cc8db30a521a541388e831d321d5c1458ed50f8618bc73480710b1e1fdc0f8851305d6214c6778ced02c2057438987ad1dd205343d286390be20a341df85091eb63d2c7a082cb02aa12dc35b41f18e0a330c43c83c1050e356c3a585d9060a101422481bd1ad9011675f8f2f03e23b4407c8eeb029a0b1c02242959672166c36c41c180ee09bc36080db0faa0bac778881d05620702145cb370aba10f479787730dda3d042f987f3096205520afcb9305d6144c27687e70d8201dc5c982eb0a261d2c137816f050e09cc319887910e60a2c5c982eb1de2144c1dd89ed1d9213a428982eb10a6373c2bd81ad038619341a983cd1b4a057a145c03b0386081a11dc84b0389039e1dc83b5066d01de175807701ce1f8c09d81cd08da159c49587e708762ecc2238b39104e17dc096800b0d82223c3ea8d911b3a0b5459b87e30276373c21e8f2f1e8224dc5fa8ef11f1e0a2c49b89330cbe1b0409d81cd08da07ec4958513077626c44f489ef0736398411d428b937610940978e611ec615bc1ba8d490806366414a420b8cb606e6027844881cf0bac03b833d1de21b0407380db01ce223c59b89371266197c49589390d821f9c289828b0a2624ac42980e7111e2cdc49b89330cbe24e436087e70b7616e46e7863304e60a1c3ea8427033609fc43c8d9119863d8c6a481831b4a10c47a98f55087a12ec59c87250596166c1be84dd0972175c10586ad0826071c0dc8b4685170be4144866d02e2166c6d28d4916721f8c21e813b084a04bc7b18dcf0c660a1c3f788791b22330c21841b983720a2a218c2a1080636646d6853d1cee39842fd85f7025a367c16a83750c1e36cc294869504e23a0c74c861d0a26214c7978ec91f1e10c420d8cd70ade202c6dd8dc30b1e39a43e18773100e3d0476a859b0c5e0fdc0388eb30dda3af43d687170c3e14843fe44318a26214c764837d1e821dcc3e18e690b1e370c6dc824f0b1218c405f834086fb09b4165859b0d060ac20c1c88f126e24cc32f86c1050e21e466184271cc21f542dc85bb103a0ac40e040e78a7a24dc499865f12563b2436087e70a260eec4d88e7710a60d843f1813b0c120e6c3d68e610862398459b8361087a144c1ec888f0cbe1b043f38273050e1fbc0c1853d1cee36442fd86c1050e21e466182a10bee04b46ce82d51b9e0dd430786331e5e3e3c2cf839f06fa0eec073826c86fb3acc7b18f4107be3524310840300e2366431b8db30a5217c434a828d04e20df20c1cda51cc221e466182a11b221b04319851307b2214c2c483bb0a7a2cdc3f38f631a92100c6cc8dad03061f0437284491e8202e418280f088633524113812d125624e4144859b1e8219b46d28b37087a223c79789371266197c76486c11f1e373c3198287031a21e47598cc31ec60ad4150840286c30eec289836087370c2412e865a82ab0b2c0aa436196721a7c136433d80ee0c66152829f172614f43f38ef1127224cc4958ec9126e197c102857b049a223c6d286c10a260c64179863304e60a1c41e87d510f22ce47a088531986162407842f38d82) (ReplayFast.packedGroup 6 0x19a413f8197033203d44024233841618441a687f8830b2cf40b888270bee04b40058d9f05aa144c429853d1cee27b41dd8447167210ec59b843d1e5e3d042298f631f1e11b4115805909ce1b94224878f09e6373c1a383110b1239843fa8da50b3e07dc22c81c31dba3b7c2f983f3075206143278232838739dc76482d51b6614a43028f8f038505a649b89330cbe04ec5fa8b37165221e40b1860d02d225442d541c3838620aa1b6c0bb0c610d4e02d853682a72cf4289872707fa06ac0a94343844e04b400585ff06ea39dc29e8b2b19ae1f5444781211b22100c6ce8d990c160f241e18685056219ca19ecdb90dd61624318841306350c761dd89ed10a620ac6dc85890c620c6e15f834086332cf459c88670e290c5e4958ad7131e18a2183c599084608a217cc30b061e149217bc8170e090b363db8796858f14643cd4195931e0652134cae104d10a2e59b86510b0a160c1d0427d8e021214195403b8076157a134cb37150610a2025c4590096071212ec5a504b909863e187c11e821dca12ec2cb0b5107860f081c484971f0c376419593160b9c30b8194842f03e43d38ee4829739a42c08e850eae181c76a861d0c5e052a081cb47046a095410b4053838a0b4c0298342817327b43608558807700ec43c80b905ee273c35989b9020624cc32f8beb050d02e601d8879017210ec2898b930e961acc5f58286848f2fac143403b80762cac5948567017210ec14f825b045706b442641c990e61d1a0b0c317063a1bea05dc24b048e071205cc2eb00762cac02d851301762ecc05c88790d661124182874b050e2faa05cc0b90177058405d803b165608ac594853d0a26016c20d886519b204843f38e7701ce214c224858906120c1473081c8817705841b980bb10b508ae1b980bb104a216a102c18504650586175816100762cac10288790d66144c02d8bb308920c143a5828717d508160b080b883e3352420141ed84ca0b3431987fa83cb2ce42cd85c2817300ec5948b2b0ace01545d9805b0a2619d422480b9060a06ec0d584e883bb2cac02d826710bd070631883d50e0105160a281ec831b3d8c284416185d600ec5958161104a0634289805b0836219429e8cd902421f9c1558e770cea214c224858906120c1473081c90d66273c43c83c91256111c59c8441166e139c0d6848d08da11440b181fb100212d432881c083933b244128ef10d6621e459b8447167210f47a08f2f0bee04b40058f8f1ec6139c6a481ad091a100c2368dcf02c6367c0fd87ad05aa1f546c88d990fea070e11588131b4905a64e78b37027618340b485ab0ca225542a441c1898215220b1c61305ca058c39541b58cce10fc33282fe831b00ec5958161165201542b3846c82c30bac3f382891e5e2cdc01d8cd9024217dc096800b16563e3c289859b0b22165c3368b391e82369421e8d4902c2100c05c83c9074e367c7648edd05aa36c42a78ef109da0c6c27984fb1cc205443028f6310b6373c0fd85670d2a063466082711d6607920cac42b0f2906064168bea82c3106c02d851306860c1427640c58d8e1b143a8403b8a2600ec59480c508761a9c43c888f050e123432340c580762ca459b80c512720de44e781950a2600ec59489cf05d61a9c062893902c226f41ec8555176621e444782870e96214c182818102fd0656570827c830715545d9805300b205fa0c0c0590891058606282eb0176144c1b9885b08da06b402c84e703b903d659b873714c6161a062c03b1652273c17580c50d4e2ecc43c8513111e1f8c143876f0e9604ec4de8305036a1122078cbb30d4e21e41b081b3126624dc447865f050d031659b803b0a261f9c07a8b39109e3d047788b290d4e21e435286570e1a3cbc6608f8f0556223c3f18181088215243ea84c115ae2b6c0628d9107161f946d2853d030627b44f489ef07b2214c2c480f1054217dc0968d9d1cee002c16a84251cc23d8c6a484031b32373c3fa40f181e2072c39b81610cc5060e1558b29166e1f8c4278549018a06ca0c0c5130076223c59486a710f20ff4246828682c3210c1fd40f196521a9c43c80f082bf1a1417388dd15f6262207ac4470b360a22078c25f0cbe06fc306844b0dc60b92062cb29139e04ec4aa860d06d9022612484368097025c025407783020654416403b8fce3e3c2898ef100ee09bc01d8939125624cc49b865f01120eec4d889e913de03c4220844708762ecc59c8f410fc60bac413885302760f642c486c10736398459b82ab050e21ec4378f63077a031433084e702be0822078c08900ee03c41dd851305d603d20afc30504b903c6044803b126624dc32f892b1d9224e477887e701e2081417540f19e5e2cdc03b826f007624cc49b865f0d820a1c43c8cc3054217dc0968089136209fc304886f10f621cc13986331b9e39dc4f789e9077624ac7648ef10fce3e3c15585130a7a0bac1cd885307b20d8473084e10f5a16241de8f6303e205846a48f411b4a100c15a8eb312ae0e2404e829d042603c427e8780811302245d9843b00ee09bc01d87d51b221f9c2238b39104e2cdc3f1813b039a11b42b3843d1e5e3d047c780c79b9e17ec2fb812d1b3a0b544958ef10d82036c0cd84270ade0fd47308f63101636941ba8d491b76100c6cc882a8113022403b86c10a26036c17b80c6811301dc01d8933126e))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec31981711e5e2cdc01d80db084a3d8c73080f51a92089c0968d9d05aa0dd40e3843d02a6335c06381210b3e0e7c40f881d1036100c75982b10cd215bc6cc84490f5a066c0978db30a520d3427f81b304fe195434a8cc3118e066413881e5166e29942a484c1064210dc012818483cb09747a082830b6a3b245318a6102960f6c2c787050fed071e0588bb3167215741658675018d061604182d282a7144c4298bb30b7605c402d80550836159c0ef878f08220db40bf81ab0ff613a4380814304aa09940e082d3012e0be410d83c1044902c67978b370076071c0a98447167210f43f181e50fce3e3c41385f7025a002c77884471e82144c4298e7713da18cc0b8853d1b9e1f9421287d51ec6398407a8d911a92062c6ce840305aa36641ba860b038606146d28edd1dbe155c2e285f30162167c1f9864f040907960a988270bee04b40058ef1166e111c59c87e3087a3d040e389e913da27bc1dd86c10c66223c0b8853d1e5e00ec1048da5047a167c6e787e50e361f5440f881b1b22367410e844716721104499813b0cbe0734143846d10f621bc31e83bd03c908762ea816f1cc203d46a48f63080636640e181851dba3b7c2ab85c5001a0fcc4ac864f043908260a988270bee04b40058ef1088e3d0459c8513038e214c0b8803b063a054c778844716721f8c4128cd71e82209c2208513038e214c360853d126e24cc09d865f0c121e342fb812d001617fc49b89330cbe1b0459b87e3027624d47c7843d1cee27b476489e913de223c7978dcf050e1fbc43c887b10de364466183bd1b3a19846d886cf0412371c6ad86e30d2a33bc14881f10dea183c29585e10b1e179c13a8e6b0b021f0c30e8f630ee50c763f385d51f1e272c73080f51a92100c6cf82d51b62153c302818b1396398459b843d13da3cbc7b1839a840b116410241e5845e16d20c5c3250e4a093c19e858905a618520a9c03b031600ec3f381528317062c66b80550ace0de4208418b9b4a07943f38d490242100c0b78e611a92089c0968d9f1b62153c00582d50c0a18cc3eb85731f1e071c7788b3706c210f428981711e5e373c3ea8d911b323d8c393837903160b6c7a082890b2e0c720f2cd490242100c113812d1b3e36c42a7800b05aa1b040e38ef1166e0d843f1851310c2217442989ed13622fd409d860904661e3473086050fc604ec0e6893508c9071e3608633111e14f47978b370a263bc406d81c70882111c412882716723d0406385f7087a1f8c11e812d0716373c3f2871b0016156442987d5103a39847b18d91056219a46a48d9d08921eb4201834d1b320a0c0e141c78076071c02a856706f210420e3c03b018e1f9c0a940c799ae04842fb812d0016223c0b8853d1e5e2cdc01d85131b4a031c2dd8bb31de2373c360863301b61f9438d8f8f0faa109c6c88e7710a639847b18d9d1a920b546d8840306ea153c6cc860f0d2a36b41388e831d32187407a83190366330c0f2843d038e223c6d280c70b762ecc7788dcf0d8218cc38d80db084e1f546c887e50fc63d8c2898d49007603d40b88cd710a614f473b8e610242100c2fb812d1b3a36c42a7869504e23a0c74c83190366330c0f28b370d0a21b419482b1025e112432a834d0505071e76481090562202c6dd8dc30b1e39a43e188070ee63b547a0862f008a166c3fe83f70bce3acc2f086ed0e0a3b743ef8ede821339847c781711e5e11241a386eb1b86163c73487c30ee63d042cd81c707ee04247598edd0dd9079673b853d1cc2335c09085f7025a002c6ce82d506ea183c2018db10a9e1a541388e831d3218746cc8dad0a26214c7c781711e5e2cdc59c8f4303ca166c2f983f71d661d5c1948ec9097a0ad43e184bb1cd21c9430043298a261a14158866901ce1e340e343199cee14f47308dcf024217dc096800b1b3a0b541ba860f0c3a100c6cc8dad1f1e24e449589330ff63b2432f833d102e0a1c6e188790b1e330c73487050f86178440385e71daa1ff4317804481eb13cc1a484e2818f369466b81210bee04b4005888f1e5e2cdc36080c70d82223c59b85130d0a21b449582b101ea110422387e301b604bc224827f069a041414140f58a260c642898b3710c21b04495886d01b603d409787e50ca90c6638d87270631031e063844716723d0421e8ef107161f9c2ac8f8f1cc235247b184031b3e0b546d8854f0c0a0ca4158883f07350ca63608b370ab2398466b81210bee04b4005803b137a35242018d9f05aa36c42a786051ec6102c19487e71f1e3bc421e8f2f0a2611241a285890735031e3608da51e5e2cdc2898d490686335c090888f1e5e2cdc49c893505123e3c2cd8b391e8210f43ea8d91018d0d0e77885591cc2214c1c4843d0fce3e3c2d08449068a16247b1872706f2373c16d871505123d041a1439b9b9e20ac3ea868a8717111c7a08cd70242223c49a8f8f018e1fbc6c843898a260ff428981ad0e360c620b8c5b902e10df6546851886f3004c00b837886db0d141a5836c849739a474c824a86f3115442d435588b20d5411a42d19b7236ec1278589048a0d543a440b9925602e2141cb2b111e2ce457d886d0d0a04bc33481bf03320b44531828285a32bec173880304b1065e59c8b37087a3cbc7a08f8f0fee17ac1388e831d3218741688e7f1cd2373c2c740f590da04bc4478afb0d0a) (q (ReplayFast.packedGroup 6 0x2a42b240a7816a0d9c75982b51b4a099c01c8025014e156a05acb2b0836077c188830b061e0d1c02d85b9176616ec3fd81ed090a0c0401c80b7015204ca051c0451652021c5d980650d663b241e080f11ab6028a058c3450635028e66082a10bee04b400581f11b3e0b5459b884f0cae2ca443c86a5139e373c778853d0a261f8c12887e70fca1c443b7874b1f1e197c6c883770caa3d8c6a484fd0a8e39dc42988f91b32176414587790efe1eb47308db30a5235bc2d583750d2a10144b1860f04e21fdc7598e830b1e0f7c1254087966e144c0228b2900ca021c595805b0836028421e86b310f214f477889cf0fce02c442982511656077c66082a11a92100c7b1848d0ed2139c6ad83110bb239846e7878f0b12330415085f7025a002c6cf82d51cee111c7648b2906ea183c05185330c2610142c68d9b1b6614a40cb40a385aa39dc2238f411f1e3cbc3ea87ad1b2236643fa80a3038502c6289804516521acc43c885d04a1028e0fb8da481431f0459c4087810e111c59c8045166e2ca4778843d1e82110403286b30c6621e43528cc1054217dc096800b0a7a3cbc28987e30faa1f9c6c88d9d1ec635240b484030fca366442987550f1a1eb47308dcf038502361ef8620810f011459486b310f2144c42e824680cb0114594808d139e21e4359892b137a27ac59b808706d62cac16b805b0f822ce40da843d0ce60f244c185b90a261d641a485bb068e1bac73b89e719b23bc45d98539198214f479787e30fce1f943aa8f631cc235240328a050cbe1f72032c2a10bee04b42018d9f1f1e3d041178dcf0b6e16d46ad85d900ca366c31987d510360fdc6c88da50501023659b8045165221e40438513011a2cac02d841b0d66028c2208447167224ac4e780a10eb226044b9898313d619cc073834d036a0f242da8b2910f21f8c3f387450ac211a4332825902c61dbc22784c11069028e59b804516521acc0468b2b0836016c43c851310ba2184058863302c620c44e7892b0ce6039c1e482890ada280c051857f0b061ca2058c41b00b61f0459c408d808a0dac594408795021cd2032c705080a05441018064808b0114046804519b204842fb812d00162cdc289803b165620942b380550822219c21e81f903b2373c0ee8da50836051c02d81711e5e022c35986c7198604ec3f388530cea077c3e0878f03e23e3c1178349068e3d042c48d9f018a17fc6d88e611ec60de41ba8dc71a9216ec77886950e0a094c04382710a5603ec3fd83f70b1e1fcc1dc8eb31d92052a046c03b165602c459588250ace015420881ab0836016c289885303be1e3c274831106160c3c1a383490b762cac412856700aa10440fc841b00b605c43f387d502fe1fec0f6827d02861dac12a81c1011902c601d88250ace0154208801710b501160b8853d1e5e2cdc01d8513111e1b0431980b10b762ecc7788dcf0fca1c6c7c787e30faa364473b88530bf6031c4f683611d9210f408484251ec6398407a8d4902a6089c66b812d0242367420182d51b320dd46d985290c1e1a541388e831d3218740228da5073e05547598f410eae1dcc76a87c30c5e39a4038858f0c6e1fdc2f8828d077e14247ad8f4b0f4a05347748edd1dbe1eb41f98533102e101438285d919860f046ad40459cee14f47308dcf1b2217ec113812d1b3a0b541ba860f19ae04842018d991b6614a434a82711d063a6430e851302e2214c0c58b3717660d8421e89ed1d920eec7c78ef10b763cbc6d68dc30b1e39a43e18261100e1dcc0278ed51e8218bc165859b008a11ac1fb87fd068a3acc2f381830dda17843fd87330da216f476f8817016a07ac4d08705033615c2084cb3701622ecc0638361087a27b476486c10faa36442fd851310a639dc38d8f8f1b9e3bc4319853d1e5e00ec0848da5073e3acc0d986c101621c6c31981091b4a0e7c75980c713da3b245d9888f0faa36442fd85130fca1f8c4298e771f1e373c77885bb02e214f459b803b127224cc5fa813b0ff6197c3048f63050e06143d68d4910f2398407a82271986054c40b812d0542335c3828d9d0806366c3fb82d51b6614a42f5858f06ea09c4734860f0b0206620d9c16f0baa398407a89cf02a6330c6a48f6319ae0a841138403025a367c6cc82d51b6614a41ba86950c1e09c41ef8e831d321d5c76a862f00e205547a086370ee617c43e1828d1cd20efc2c785090fee3d6c3828f4b19de33b43d287130fe1066e2438cc282ab167c4f683bb0a26214c5d982cb0592055417887cd08d601640fa83450106060c2de41998f860f7c3764109966e02c45d980c706c210f44f68ec90d821f546c885fb0a26214c73b871b1f1e373c77885bb0c6605c429e8f2f007604240588bb30a261b043f2888f0fc6214c73b87d51b221c6c6e78ef10b7618cc0b8853d166e00ec4998bf50276197c30482870f1a21e466182a10bee04b46ce8db11b8e1a547b18d49080636646d68dc30b1e09d47418e99030a03d40a98cd7063104260b785d51cc203d44e7818b02a6330c6a48f630bfe335c150822708060dd40968d9f1b32183c6d885291b5a1a546e182710b1e3a0c7348e990f861874403877302123b547a0862f0596011423587fd068a179c0c185e10ff60bda0c2ca830465031e360888f01621f546c885fb0a261f943f188530e363e3c6e78ef11766) (ReplayFast.packedGroup 6 0xee60bc834e86170b4c18580a0846f07dc11b437786ee2cca0d2c88903490ed62228752810b021421b433f8bf20cfa09acb33083606ec17a805700fe152c09c40499656071416f804902690b4675a8b350bf20b421d4c48d09cd0cbe3d88b3886331fac1978b3c814f2cf42bd843503ee029a0fec1fd1cee147a125c09d010108762f3821b849614cc3c641b7966a102410e41a9966a086c37941a7967a15ec41e41a5836e06a40d381a50f6a14642e6429595f6186a106c3190f2d036659786b301b1064e0c9874d02fb05f414a418996720624255820c827b04f409782e087433b744cf8ede873739dc599860f0a7908a613582288437102410d435186a2066a0c5c879165d007600e818a87332cb46ac855306c109ee0c186948407080c13d43919256251459a857f064312d45d9832081370c5404d81c483e307c42f0438f8b3e0d9c3e4438b85d6099a1c4c2eb01610e1e01981c485832ce416084a904490de63038e771d050dde02d8513066d081620d80b3058a08121b5c2a10bb10426011801d02122cd21b0cd630c950d6e3548cc2821b1cfc5974037821a14d401b434f87f22cda1a6cdb11b8d0a3e595889f051d061659a83670afe06121a1c5150ecd0cf64e689c507010bf618582fc846710645a341b983b6118c16981b882d72cac342888f021627b40b5823285ef06fc21282f682df1cdc0b7421b966a02742bf821a867726ec5fc89b8822b225408a4339966a0c540c243298c321e4a0adc15b16750c7e2bd8762863b0bac599431b89ee0c7a18ccbe10f210c5e59c8503094a089200bc175002e1bcc2bd87ce8623180c59a429f9672142c22384ea817b02f40dd82db052f0a7c14b430f8042008c59982eb05a60b042858498859303f421282c886032cb431187b705c10be633e89911311042e595868513da223c3608574806f042c01b865885ef1ae40f442f38a0e14445a342f1967a15e421a80a685af2ce42ce84350d210b461f28ee485931dbc32d42c78b4e166c29342b580022cea0dec59103790ab659c82cb055907c615081f0853b007c00c832f126a1c3c1e942899652132424142858d4e19944ee87090c3221e436e4283825a3524113427d85d609f20b4c169018d067e59a89dd033d03b619d80ec838f0cec0e34215842a2cd20f4ca0503d1070643981c0816302c459940a381462cca140c7e5165d09361268b3c84ef1fec59e426990da2caa133c8531665099644d835a84c30e1c59e425d8d6620ba004ca8f001109663148b3484a70c5c59a425184a22cba04dc09b0309092e00e801902a1091e011801f02a100ce1a08033066d086e10d8b3484772a341ae42238e6e088a11ccad715b62d2211ac879012508ce33481ca844b2ce42508b830939088659586250d7a12ba10ecb35055208e210dc29d071d026609f8098843307dc11a8218842b026c1f1839284170eec2ac420990f21da426f42078ed201720d8c1b10375081600b801105b6167c1e74203950e10ba0fac777165d07c66ac8b2d1a92154c3ec41ed89ca125a0f4c8c30ebd079659c82cb093d0786594803f028204320e3c0ed0b1d070e3928150838304443708212836b2cdc154822083670a8c12441ab838a0b4c160849883370d3c11a419996920ef453a84ea80ff2cac09f883a80c701fc0314197950203c20c5c2a30d39029e0538b3c811f24d40478b3c830b2cd43d08390830736646d9854e82ff013c136417b85520e62076c2a10bee358c3258d9b080203b4063416f8c322a0c3ce4169891608520b1cb2b19b2051c2ed415596660ce45d0833482a70e043b481530a32146a0a9c76907020b1a0a8cd6d1ade154c59681e903c1052e59e87e682130c543b640fb82f62cea07accc316522cac66c81470bd103c64e68276818f0a842fb8d630c96176420287f71b22122c14287190bc9031630b872a816f0c94002400180020baa05ac269166d029e2ce8320800300042af40a3883609b2048c237009500e6375834f05a100062898039087613dc3a5800116521acc43c8250811f24e449a824c80cb05d421b4001800200e421d8513040d00ee4e584250ba900060d581ad05b6024401d8039091a0004048803b007212343ea80a280031f5459584f709c6019408881710af60d141a5863308761f9c3f182510ac61e1c2dd800106da023c11d40a38d8209cc032c1710af613dc319843b00ca16ec3f38562812306ac0d682db007206b4246809101462cac0d5843b00762052051c6c104a102460d581ad007210ec01d80a302de00e442b887305e6029c2dc85bb022218cc01d843b035606b420880910a8a12342898933136209fc105836c814f00e42bd863308761c6c2b140a3902a2caa050c4cb08ed021e04381ba811f06ac0d6822b010f1bcc264808e80f70b04251406589c60db421b854502ee1f82022cb37119a1a8201cc55f166e144c0228b2900ca028c595805b0836028421e80870b722ecc2dd86b310f23cbc12887e7091a1da43a584f300f61a4c3f98265007101ee2898bb3165221e435982510e962cac20d81df0622398402d826d1e820c2c18783471cee33041508d4908063d8c7c78769091a273c6e78ef11d9217dc096853d014e398402d841b04da3d0473b8f8f1b9e3bc42dc8bb30b763b2428981f70aaa15046d281ed056a01ec18080391d66))) (q (ReplayFast.packedGroup 6 0x1f0c75e8ed70c5e10a47c78f311de201c47b187fd064d00ae5978189035a2cb4446802f004e00b40628069001e044c3138b2908521d341088b370af613dc21d802b039a09cc0b4863300d624cc4348037081626f44dc8b3307760674176840d0182136c2d3856882272cdc0078b2f035a2cb40168027005e062459a832308ae2ca4359888d050d003e0c4800f166e03645948310801f06240d68b2d1ab22cbc0e6800f01b20d54008400f965e0734008800f0c65004621387e30c89003e7788b2f027221e45948027005a084459581111b9e06b45968d49044e0e641ec823d0d2a356400582d50522062411a81e304ea39ac1fc80ab166e03142bd843b005e10a47c783210b7616e426984db10d23d8c0088eb3001d00465948367022609dc0a1400f96560044007800d05a207bc09a4139831203640628b37042218cc595857b031210ec597802d005600bc0e68b2904da08a42c885970852094413f87e306421b1449985b909a6136c2d68869028604e41e3833684db3acc59480c5035a2cb410886331656373c6a4822707320f6411e86951ab2002c16a8291031208d40f182751cd60fe40558b370af610ec597802d005600bc008800f039a0034778842904a209fc3f18f8f06421b1449984d309b616b44348f6300fe152c09c82d103dd050e59b82df02860a9c25f847a83df12441e581ee846b2cbc1b58823198608d466c423d830608446c8420b904214f20f1c5530fa6078a0faca8d0b9101a61b18b29166e01a418841e38aa6373c10881f4838f08f430040699a92089c0d6839907b22cb42a98d5906c6330c1b587d303c6002c16a8dcf0d2a0a4419f8f8f166e2ce4062802b004e00bc008800f001a06247b1806904160b4459540699de2330c5948b370aa63524730832304e23acc1ef8b3706463acc730836b16720dfc7988dcf166639dc034853d0c86208415b868103ea1efc16d82d719b2071a105cb2f0d8218cc13681a71272082a0e3c15d038d07d66c8847c81f307d407c4363831203621aac5531b9e352410880f4867f2cbc3f340c5967a1bc202eca8300ba0b3c06281ca864f3cc459b81f50bf203e47758f350ddd0c5e29c82f19d923b4216dcb2f0d8217b2024cb2b01a60122168cb330a160d52160c3cf1b22060a14ece6907e9098e0278462845b0f445d383d6845310ec38d83ac844b2cdc50285c083ff39ac28b41f5867e0b420d7cb3b0e962ecc1d44191911e0e5a0c4c1af03ea2cb20b9c53d1665045e08b8b32815702ac1bc41498aa604de41187d082670ff4055ce771cfd01a627b8068814f0d141e64069868a0a94193404d884a1a6c0df4031965a22543b4817280530bac0348b3d16720b2c2198225005211bc28582ad0b4a06240188b39165e04cc20d8b2b0d820eec03480ab17e626f418c80a6806313dc169822d009a00c405e846103fd04ce59c82cb08660894014846f0a1600ca055cb39165e01a459e86c101b61fb459a863305e101a659787e680532ce42d28191165a142c16082cb003202ac0148b2f112a1b04099829d0ed2174c2f6863302221b5c03484f90dd226f2099c029165e1b0459c85a503222cb42198b3d165e1da409985ed004a029a099c5a506c500a61758b390a162cac01485a5045216ec59e84ac80532ce428582cb0866164c18b802902660fa439184f509da16e459e84ac82672ce42d28191165a2cbc3b4813316521acc43c87dc826703cc59540299656106c09b81490156098c0998029167210cc28582ad09160b6c59e84ac89172ce425680a6868f2ccc1a384130681122659e81f70641116e59a813b08d107560ea864b0e76116c1b542b79d662cd47a182b6890f179c0a887d088fb1d7430083e308f308f421a44779a920482235cd490615089659c850b0449119659e859b07ee18ca231c05b085902be2cd82cb015d114e0008b3a888b11145974359931e1ef427741cf8d5621e40e743539676292c5228a05165e114c1a98b350c66280c220844e86a72ccc0008b2d111a0da413f804f0c4a0d62158c3530561114e5998b3b05d5113e59e859b07ed0d660518b2a86ab0b2c20d844e8337066c1ac84588337066c1aa44518a9a0b3a227cb3305ea123c0dd444b8b6626644ca81ca883f0dac3e84229883e08a2222c65f01b110fe4238594886b36943e844318e6e1222217ca630f8e17f2215c47d172611e2214cb2f0fcd028635f80a10e7106460c88b3888231bcc1904405926a2cf42bd808e82430484325873b08b6208a201c395073110066a48553101109ee2fd827a826b04d459541b983722cca1fece9b0ead0fee74d880686f33a6c30e427584ea0de21fcc2751d0909c6138837887eb09c474243f39b8a17aa1f1cdc50b1d0a0e1418d9c87b70a0c6cf400b8506002a096c12d1b390f660968d9e87ab04b400543918e0a177a185c7050bc10a863828d9a83ab0a840ea4303854217da090c12103a9026e04d8b3485db0c0c18542e987222cf20b4c27f165d02f617680bc81db03b40b4429785d20a5a04cc09916510c8631a8b3c859303fc164429d92820a720ffcb3d0b3e07fc1b9832087a70c8459e4017801e005a0f4c8f9127e07a213dc2d504f617721cac1210bed0dd66e783750506002c16a8d9d1b222cbc3ea419183220e521e7cda50a760d321e6c2a509c50b0659c84330581) (q (ReplayFast.packedGroup 6 0x39dc21e8f2f016205b42c48dcf04221a546c88291073619c43008839088601c431b8323053207c417485e708f21ea41ff402b88a62cb43a68b29166e2cec59786b30fc621e44468769005a06c4133851504f20da40e5803906e624e40228831005611b446c81cd04fd011659b84530fc600b40e588cd0ca22ca44e7854908ba197432a812f0e0500e65968b2f111a114c3a6876904ce145459b87e3005a2ca43598879036209e40e5843901362ccc1318b3b0a1e14141078f410ca21f9c7598cc100160f6c1e5841b05d639dc21e8f2f1d92011422087d70cda0ae42bb8da5058208bc6e78211066a1a546c8803905220e6c3388ef1011a180403880c10915011659d8453076610a4022426796662cdc59784530fc600b4596874d16521acc43c888d0ed206c41078f410fce3acc6608d5900160f6c2a983cb16760bac29e8e77013610f47978ec902da1eb47788d491b9e08f41b58695016a0a441cd83df02ca0ec2107cb371676114c1a98447040620c414541b19652184c06a82e4816b030441081890c86364405a8e6082db2ccc0288850805b2ca435989cf0cca00b417f816d08b5026e2298b37087a3cbc7648cc106062cec5948b2b19ae1c7c1d483d9086a06c459a8eb50afe0d9c1f28b2f1b9e1f546c8841d030609ec3eb8069006e1a5422a8f411b4a2ccc73b839b013614f404683251a9209dc21980c10bce05943d4820e80b32cec599851305d62cd41b38185012a11b402c8449060a0bf20d8c43516660ad4597409b966a0d9c2bf8b3b16660bac289826701360ce41a282bf054602542248059036110d65958b29081e2cb2107c7a3041e10d224bc6cd08f10ec6038814d076110be2178f308017002c1edc3bf07b5121e23b83da886b0b0c1d8c6cd06b20ec20e3c699031302ac0e3843507c5050e0c481430b1111f62d38af304c1110e76483e5166614f4231442182ca10ac29c847c801327ac00443ff8d9a031424343719b4a19c2147c28f165507fe2108b2c81ff07fc07f429788860dc414b437987fe15441bc448f86fe3d0434743b588f20bb41da43b188f20bb41d8448b8c6e0594191814d09160a6223eceb50f45114e229847c84470b3c11181ca88c302ac1ea445388c22cec59c844708a618cc227445396662ca459a8b2f08a60f3c596448b8d9a11e41744487888a05320afc11b0252057a23ec7e7165d06367ae818c85db3d6c17644799eb606321fcce6b07f10c8e7b18322867f147419f437986f20cfa1efc3df067d118e28e862087ff0de431541fd83fa3afa1ebc7e91d7d0e5e2e78b3286570cac3644013872e2caa006c01300190ab635882ac879f0f3c59742ad8c1a0ffc3d7419f87ae2cd2057cb39088e2ccc05782050a160ab4168416f966a082443c876902de067a147c625051d11463da87b908a1118638d8b3c88af22245a444459d920f940b2443399822ca45958cd70e3e0c2a208c189082100ce1658032841f3b241f2820e885f01b4797442b87ca2032214c5a710810996547826482df1ecc0b7441f965627b433741398e4a04e210ecd911a923694185821d0bd110460a180bb00bd0d46165859b09450ace1408444835706ac599407b88de01ec0e242779b2235240ea8d9904ee0acc30087251b2211f430081398d0e04e20d7cb33166e1c6c59e835116522cbc43c86b316760bac27b8513035e094204dc36701350d465978b2d079e2ca215ecf311ec60d4477882bc865713dc17582a5068a0caa1fec8df07050fee6c88cc1079636646d28dad05ce0f8a1face770c850fce137826285cf35641738b2c8007364434985c5090e0644192800287af19240e543d5908a11e41f942d78ed20b5a173cd490aa6107a0cfc2e7033d0f3e3b480d886c73cdc1b1406d86fe01b21e6cb29165a2cbc3b480d881f7003c07d43cb86060e621e3c34b0d5d0dee239837a872f27b41cb415f93da24ac0af43bf9a9207521bdc47109c50d467988351166d05ee2bc817a86a30d4435a850905d20dec14643b585d20a321d8c2e905310eb676881730f450ea66a4812086f70dec1cfc63b06b20dfc7a043919e6a0d42149c2930c710d8e1498f4c86b31e9431c43518f4a3d321a3ced71dd50cfe76a862c864f3b5477542d587aa0b52005c00b05a90c8e7c785f085db3e3c2fa42e99f1e0efa015c44100550036006876085b7262c1ac41cf839e2cda0cdc35103350b5e3138b2e85932504174402d805a2ca201bc03716790ade1da8b36833b1cdc0ce42a788562cda13bc27707210a8636382c881830304599427783aa0a82136c7bb0f2908d646f829483df0f7c31541cf919a29dc2be41ad95d6112a0d4c347094d051620a8144833b1d1421741398d2e14cc09c40db8776036a0c8cdbb108e36e20c4c0230042045a0a1c0190036045a09cc4f102a104de59a81f905b206a209ac191165504ce12380048227056408541019a921a5c09b404d8276013207fc1fd1d7903163f483fa818320e4105406b9cd201aa055c7d30eb901ae1fc813280d32cf42cd84470ad500de0fb839e805f104459e402d81fe04040e7402b8876111c1d88b36804f2cb43db852e801f06b45968d49044e0e640c48d59005e009c007823503c6373c1ec823d0d2a398473483f9166e2cbc446862716520c8c759802b0d820d5428b83fd00160b5414882710156) (ReplayFast.packedGroup 6 0x5cc3b841f59b2206240fa41ff9b4a18fa0f7c57f049505ee360858a810b14f410b87251b22398400f8019104203147598699071e0212025c1f70095059e76485f302c90526062837882573b24222816681df36441eb87fd0292179a03cc03f0e9a084c06e80ef02561eec0e6877b00f104ae0ff85c90b9609bc09540898046006c41686330111044e1ef855103dd02863f18786810f2cdc1548409013a15fc15b82d9010e02840bd40dd81ca0372020c483022601021a3cb2d1ab20d521a2cf2f072211e41464103813e040a19fc41507ce08b2176cf4116722cdc797843d05d90c8e062833e84c73ad459a83e503dd00ae6a481d506d600aa104c209033d07e620d819304c61f020e8c519032e115c14340fb96660bac0e8402f96762cdc190802f03f203ea176c637092e0aba015c6710055084623b821083571acc0d5401d80460072146c28d05d90abe1468322841f0abc38d820e85cb111c38d846483230efc0c842d7913e0b9215ac2b5035d05060a08b2884d70b5c5974035806a06ba115c26b04550cfe2108444847b08f459941e183c22cca055cd9101550ce613d839a85d33524037428d851a1c6c174421b8e36086a117c71b045d01ae38d806a80731c6c01c402d8e3600b2191c71b06450bb638d82ec857b1c6c15e40378e3600da19ac71b089d0cbe38d8488805f1c6c01741a78e36069a194c71b07a50c8638d8320849b1c6c12643278e3620f218dc71b07ed0c5e38d86ca861f1c6c23f42dd8e360b720c5cb2d0796100c6618cd90316024a185c7a31cee1a62144c0170511097615584730dfd06ae599808b04ba06aa06ec0dd04250746169844883570bac285830f0356074424a4199877a0664539829e83e721e4194406583e601920a0c1410ec903b659685531ab235241858dd10d821acc5958cd91986051c076430b965a154c6a4822707323564037818919b20d6c1b541f58d320b02031cb2d131a11440fa835c80672ccc59c829f02fa00cc2cd82cb00c500ce599850b006500c6596837d0061012e00c801f0042012a183ccd907510c1619c82ff9666144c1c542338aee15cc11942fd8e9a227c33c882c828b2d1c23a835f028908ce209823285cb27b431186850e0d0b3629c880d0f46135c34c85ef1cc10b161f18601016e0c2a160c7a302e50ae6421823884432cac342822104fd04e632882cf03961d0c21f40ab815604e215acb37010605dc1534123820e048a14cc23105ed056e730853d06ea183a037c121165a35642a9815a80c3018403741c3825a060c1a681c306c1064666b8b2b1b22062430085db016f064405b41399b22211409c83d4851736441ca812d0806060c6ac8b2d1a92154c411846084c307543388d9104c102161b886008107020c04242618faa2cba0b7ca2b02dd048e59a800b12562ca44e781af023a048c0cf411588a6002c57d87e516562ca43538115035e27b4130828f0ca219541fe827e84f31cdc407859484cf2cbc3ea426180162ca45958895083d04560058b2916561a9c08a418d88f2123c0c6423d8f5208f212dce77018108f6062853c845f05940a686cd08f20ba414682ed0c6e01c429e833e845716ec2878306829335640a48b2c842f2cbc3ea406b80d61a640b287a3029a3b4410b421b96723d0c1bf821a842f043c10b41b1888a06c20a7cb2d00d21eb4547814e842f0b0c3ff8293042d086e31b86cd042f0c8c10b4035801e00d210bc47905d20a32108cdcf090e08f434a88211cee190a0d8cec90361083e7688039087a0af20f0c7a90a7a1e8a04ac095167505266a4814883a319ec0f041cd828200fc1a58810838f1eec2e4413382662caa0d8ceb300d61a640b3ceb3064e0eb20adc8230311054606583868297185c16641438a160b2c24c413380fe0fcc39e412f901a0c5c1a3410186362cea058ccd71a92208c08080b081b3090420840b199ae2cac3e8813308d5026e48389031381025621d815a80d32cb476e8edf09aa0e840e889a713422a34419400b80162cbc0a54003800605cc10b40598286179a022c479031a10bc347400b9d9233041818b3b08a62ca40058bb30e362cbc6e78ef1008a1f546c881af025a10f402c8b351d6a0f9401b8da5079e03646ad848d077e060c13d86710d2a2ccc73b839b04b602346a48f2f06d601c401580c102ca05341ac8323051a0ba423c86cd1e82113c319405996762cbc0228001166500e67688347029a00e2022cb29079e2cb201cc2c3021e0a4c3ff83b4805b3b24321882107be01c431b8323051a0ba423c86cd029a059419386930b8a3b440a881c70f45002e3198b3b00160c843f38b2e8017002c319402b8c02086c0c4400b9676026c0158b350afe002c599867505d6144c1628b2f005a1f9c13083a7030a016404a822b09cd00b63eb87e68017114c0158b3507ca0d9c2bf8eb5166e10f47978ec9167633041e583db00162cbc3f3803700d20b047a08e771de2373c414869505220e6c04680710c6e0c8c14c82e908f21b340a6816507f60302015cb3b166600ac0008b2e80572ca44e78b371676114c596874d005615fc1b3847d165e1acc3f38879111a1da401b80690fae06c4220802d0a2a0cbc332816705fd00b6599809b00560d9c59d857f08a62cdc59787e71de201a47a08cc107960f6c01b82c11b4a002c20d82eb0a7a)))) (q (q (ReplayFast.packedGroup 6 0x3bc473b8217064a2cec6e785e70f5204ac0a6859b1e82165c2c8843b166600640bb857b00163b2419081ef086e16e475982410582083c76e8557074e1ada00ccb390b360792007c00f16662cec0c9888d0ed2000400bcb3300a2006400580fb039a14540e3400f8c662ccc59d8193083610ec2bd832100c600bc599841b001a085c0058567167615ec0018097027e02a43b48049002e002c0068b33083604fc0548049042e2cec19085b90b76159c2bd80bd02ea131c1168333111a2cec135876903b62ccc0c9841b001a002c0018217052e0a24088825504e6003c02e808b0d8e09fc213813304be145459c829f059606a200bc07f0116094413981c9002e11cc41b4063838a0afc031817500ca013c02d888d16662cec1b485150711019605f81550196120426684d1066d018e599841b0016159c17a806300ae1e3a031c837053606ea024c0d301ed00be2f9803f111a3694599841b1cee003466c800b028e2cec6e7800300da3b2410b8d911de239840ad84f7005e14f417580a70d2a16240e2864308c635242a9800104d601bc0908d5919861a6404281d301de059c768814d0586043c149836308f20a3201fcb330836003459d843b042e15ec00581f7046e0cbc126822b0b7200fc59d8217065e16e421d8405166608ac102857b049a07dc18b800b046e106c00685670006233c4e580491676373c10b8d9119b20e54096800b1666077420181830d2a0ce40fb843b062e3acc10280af0b3e15ec11b841b1cee159c0a38ec91de2022c3598775198617cc13b808d0182059c0a680631666106c00582d10596142c032818f00c201ea031cf41041e0d1c0f04049804a0bac0318049038a06ec02880650262066c10f840d09b61b6a01fc4f705d6029c01f81c5012203cc1f483f104aa0e7435b403f85d613dc10b857b046e07dc00180190eea00fc1a5845f06f60372031cb3b166608ac059859f042e07dc20d800b057e0cfc1e880c907de0fb436185a30a0a040a017c2171b220e5409683a9030500a606c8116801b085c0058b3b0af62254086826b0c6621bc43d8cc3001a00a40e084371d6600bc18e8b3b09ee398410b8d91060604b419085b90b76002c6e78003166639dc000853d06da056c1cc84e30306119c34a829f0c86208408980351e822cec6e782171b220c0c09680010732060c34a8d590a7a1da444a800300da3b24778826500d201ac0f18d4906d500d60a18b3280572cec10b88950c6609ac6618303021a21ec43787691b9e10ec001806d0af6002c7648d911de209341938da516723d0400882651cc22ccc73b80010a7a0bac0fa815b1ab201a40e1808d0d2a00ac035402f80220032014c00308e611c410b817502ee003459d889500161da43d5826b0ace004459982e3052e138c14482d2801b002c188400396762ccc10b8b37087615ec597802f16561b040508b2d112a18cc15a8769012621ec4378cd70a7a373c6c882830316060c34a80871d662cd400681af1e623bc473b8339002239840018643012a012c014808f10420cac132830b0226102c034803d00e226f40a689ed05e20af2001cb3701422cb4597802f16560f046618d5919ae06bc10b843b0af6225431982b509ee0bac0438b350022029c0ae85db1cc21da40c58dcf1b220a0c19c8e770326024c43d886f0a7a060c34a85531d663cc47788da50ce20644060811300e21a643d1803d029a086c0b98265000624ac4f6822100c608d2008c231002100be59b8297005e16ec27b8217035e05c421d8087166a00342bd8567006a106c05e86f3002e05d418f82b7056a0b4c1538437013e0aac15280eb05be071402881cd01c602b423a8b4706561cbc1f589cb0b4624e419483a702a900be59b832103f62ccc14b802e8143021c59a8b2f00022cca04ac087166a000410b8d911b9e0ba2043cb37167610ec0d7809d0af613dc20481b505522ccc17583c70d3900360068632807b04bc2158b34801f2cbc49989370cbe09cc050400d835e2cbc59d8b3305d6003407080e50116085c59b843b0af60ad427b8111001e00f40078b33035e2cbc59d800d01162cdc29f81b700022cb43b48272807b0ca418c802505a60cac19682a9054a2cd40e2800103da272c5968b2b13721da40e68903120209b2007cb37167610ec16e400d966e003414b8b32801b2cdc0d78b3b087615ec27b8b6504aa095c0078111001a07b4599400d835e373c10b8d911a92089c0968151198607540c1869504f62cdc5978b3b087615ec15a84f716ca09547988ef1165633640a3827704ea033416f8321001a16ec599800105d600d420d8b2d1ab20d1c04381bb0aa63acc0ba82b704b6044c153843702c201c40758e6101fe04bc0a681451b4a05042c482bb0319003e59a81b708120edc15486bf06de05d41c681bb05c603a4007803d065a035c06f8b470b7602520f6cb2f167600040868b2c828305040e680e308e905163ba8458810f06bc59b82a9078e021a066cb2b166e06bc59d84f708760a9423d84bf019a130c12a8257064216ec0a24151965e2cec5998001079e2cb209cc2671b2200aa094c4a103da02de0a88340816336946c880b1016d030e0948737027102fe05f80c302a902de66b8b2b0bce02dc10e41f589ee029a0c6c35702e73cc459b8391073e063415740039d9207d434c83570006) (q (ReplayFast.packedGroup 6 0x85c6c8801d1ab20a0c0c581830d2a0f3c66185530e9a22340058ec9028e005c3608cd902c609dc00f8cc30016051c10b8dcf19b209dc222834707f239dc11e401f966a3acc73b80c1003e0594730802f150610944e5861702ae1fe200bc00b028e3bc40068f2f003601c43b482ed029a373c10b8d91003a3564141818b03061a541e78cc3167600a466c8277002e00dc2228da51cee0d1c01c823c802f0f3c661801d0016051c10b8dcf0052336413b876904a221ec4378ef1001a3cbc00d807116720bb40a68d910506062c0c186950e9a223459d8ec9166a3acc73b80c102ca005c0a7402b9656335c13280931cee21bc43d802b006e11146d28671032220e4058823c805739dc76482171b222cd4759806902ca0ba406040298ed2094443d886f111a085c778800d1e5e006c0388b3905da05346e78d91003a3564141818b03061a541e78cc30aa63b241328e770076007473b87691de20034797801b00e20bb40a68dcf042e36446ac82830316060c34a83cf1986154c59d8ec9006e11146d2803904163ad46a482e706d600a47308231005500ee59a8eb300d2059406081891a920daa01cccc3027220e200ec7691676002c10b8001166a15fc04e8367003a33643d5863301020c12018c0fd020a05a200ec2171b220e54096801d1676000459a83e51d6a000c59c843d1e820034797800b1d923bc473b80311676085c0008b3506ce002c04e857f0ed21eac3198081060900c659581471b9e0f3c661830704ee060c34a8839018208ba00dcec900362cd475a83e5011a00766e783cf1986085c6c88303025a100419c401b803a2cec00d87e31cee056c118813b050200ea00dccd9001e006a00ecb3b0002000c59c87690e9a22340058ec9042e00c466c8cd70f560c0420d863302e20bac00b87ad011a3acc2bf809d006e0d9c204881903de0ca400e80bb04920c540e282df0b4e165c17e80a904860db4328822d0e5e16dc2828a0508920acc092809880632cec0008769167222340018039007e00c401f80391cc22cec00782eb0a7a085c6c880010506060c3b48b390e9a22340058ec900923b2428a8e7702da1eb423186431b9e1a52024c7410b9210e43dd808d08c60734759878d006e3694338884507e900c659582651cee012476e8edf0742135421c89a713420674018819700d1006e10b8d910506373c19c40178036005a024ce610a7a085c76484630516190a01fc0391cc22cec007853d042e3644000828303061da459c874d111a035473b8cef1b9e0f3c34a8cc30c8609dc34c814880732cec29e800100062ce43b4874d111a272c54180390c2e055c3fc84268073000c54188cf0ed2154c59c888d001a2cec0058ec9042e00bc04684631d6615fc04e80370812369400e80390c6609cc01f821312ae0ee201fc6fd005500e610b809d1ab2364435986c10d12330c5958d49051603b42c481470a020fe2017ca83119e1d341d0843914c61cdc3a087b30b2a0d3c5468a8f057100ae3f1813b139626e447c8168805336440c48699047a0164191401f8c8636440c4820b0361003e0008402801b0034595800f002239840058b3b1b9e085c0078b33000235640068b2b0782330c36086330ed21eac086886f064216ec2dc801f0162335c6c882e91cee1a6429e877103fa0e54096840103061a5414e827b04ea0524062800300da3b2477880290d26009401c81a71e8100a60068b2b0ed2003c59d8b330002002c10b86330f560c840c980270a7a373c6c88cd7072a04b41e08cc30802060c34a82e91cc20a7413d82751cee1a640a4843b000601b42bd8ec91de200a40f5817703de150c21c84371d6601ac015807d1e8214fc16584ce8053003459586c11676002c00782170c661da43d5810d16660bac0fa84f7000215ec001832b05a60714204840b06f6138c75987470556119c015809f053e0c6422e846904ca01e44de8ad703420df200fc2eb09ee10ec10b857b000608dc202804b06560b4c205840706f6138c4de821904ba27bc4f482010471003e0058310801b002c188803f111a003c0018b3b166600bc0248f411de239dc6e78da5042e36440068cd9072a04b4192834d0d2a0004005814704d6330c13b883903e2179c11e87a90256053403682d505220e6c1bc82c30c6e0abc23c87ff00a200bc0068cd9072a085c6c8812d05aa00fc6d2800f064a0d3459d8dcf0d2a0a441cd8e77166600040058147111a09ac6618277107207c42f3823d0f520de4778812b029a0b0c6ac8003087605dc123801f00da15ec12b86331a920c3c041843704520e5c2dd807d00523acc1eb80f905260abc23c87ff1e82142c1a840519ab2091c31981ef1d660b0407c8d49072d012610b8177003e006c599800b167610ec2bd82cb08de133c03e84370c6500be778800f03d639dc59d8dcf007e369410b8d91001a33641ca812d064a0d3434a8b330002002c0a3888d04d6330c13b883903e2179c11e87a90256053416a829107360de46ac8769000610ec00c8177048e006c0c9857b1d92169c2c885970b3602247a0802f0222095c12a81971a92017c405839707ae083c21c814f01aa0692017c00d19b20e5410b8d91025a0b5401f8da5001e0c941a68b3b1b9e1a54148839b1cee2ccc000800b028e22341358cc304ee20e40f885e7047a1ea41bc841b0c66) (ReplayFast.packedGroup 6 0x140098b291982010c20082171b222ccc6e7871f16760bac0068d4904ee154c66b8189024e0dac5978d5906ee00041d5818480371c2c16b4015801a24ac59a8b3b16660bac00182171b2210043a68979006e369433886330c020b24392832507920b1c1e1834280232cec008800c8027010c023821703f6373c59d800d1b2203445978cd7004e004659a81850afe0ebc194400596662cec00281270022034c2368b2f16762ccc175800d081e330c20086331a92078c1b58d5906ee00041e4831b166900462078b28800b373c10b8cd70026335c6e7800516722cbc59d82171b22009c0088b3480272ca4660871f04ed00165978895042e335c6e7800d0006006c59a86330ed2103c3d58cc3103207bc13b8013002a001200dcb2f1676085c6c88026801f003c5974015823a030a007c00f166a2cec01b802516720034319802b13a6000c0078b350afe2a0c3b48907002a00244e3838115d600b4226801b003a00a417781cb0cfa21240c0402d804a1d3459c402b801a009459c802b067623ec00e402b804a2ce4363801c8053000c5418769001e2cd42bf82a10c221e7c00a40258c66003c59a8b3b088e0cd200dc10700510056106801b0e55003e0078015004900a654187690236052c02e801b82f2070200ac0151671003e006800315061da412989cb125600b4017800d00062a0c4e5892b0d8a00c400680b916563acc10b8cd90aa639dc3598cc316662cec0008b29028e006c6a4828b00523644113812d05aa35641b0818305220e6c089800f00062a0c49589b3005607ac1038111035500ae006800304a62a0c01682fb01722cac759821719b2154c73b86b319862ccc59d80011652051c00d8d49051600a46c88227025a0b546ac836103060a441cd8113001e26cc36286c70ed200cc00680b916563acc10b8cd90aa639dc3598cc316662cec0008b29028e006c6a4828b00523644113812d05aa35641b0818305220e6c089800f1366279c4f5844700062a0c3b4825312560bec01c800d1366279c4f586c50d8e000c541876904a6233c4e5802b0a321e2c0d1891480731e640a98111151a00640d54033806602e45958b331676000417588550ba2013c051403380561e62018c9c101361094398836510ad00be19d89bd0dfa240c47c82fb0f2e1cc401881be805b000c43d80f08057000c006873113d62a0c467892b032a096450d89810b8d00a6001800d125600a40158b29167613dc59982eb002a2ce428585af052e159c0be807505a100ae00680b916550056006800303d224ac3f18787002900a6541876902de07ca007cef11e5e01c4176800f0299009e00082e8803b00343f2801d0005009659d8447066a18ca00fcdcf1a9233640908553042e36440c483cf0ced00763f182f6802f1ffc31d8045055d00461728b3a801f007400b8b391b9e3984599853d1cee00441138d59042e364417485530ed20e6405a8cd906d6227c00740179cee190c00b8820803b2ccc01e8025003a14f459d8193003d009600e853d0f462ce46ac8e770d32078473087e5001a000c1aa87e30531007e01e87a30006003473b86991cc21f943598b39125621e454187e3059a109415682f6803b089c59c8d59001a24ac59d8003042e36446e78b330732064c44682e90ed2078c66c836b0602057c66186a3139e18043388da5006e203c1048a630861005e29e8b32802b1bf40b440119cee0302007ccc306021f9400187e30ed22a0c1188655009a0a14111400d965e005c59d8b330326223400680030ed200541728b350002007c1dd841b01b62cac00783530fc609940088a8d147a009459d82e5166a1da4446801c804b04f409d89bd138a05a4463854915ae0742008c26500061f8c3b4888d0b920e140f387b90276124c56b8a5f0a92231c13f400f80062cec59981930ed2005c10b801505ca2cd4000801f08362cac01383bb0a1622341758447003206e43868f431b2235641418cd7001e060c73b8eb30a7a00347978ef1004a1aec02780fb00ce0042012c00316762ccc0c98769002e085c00a82e5166a000400f841b1656009c1dd850b111a0bac223801903721c347a18d911ab20a0c66b800f030639dc759800b0a7a00347978ef1000a00461e780111b9e330c730815b0d2a176c016401f911a2ccc59d81930ed2005400b821705ca2cd4000800b04e618cc175850b0596166c223800d0006148c3db87b30f82013c216801d053e00cc094802503b6025c03082031062072c38e81ce803b000c1a98a3d050e1e143c484d8802b2cec59982eb0a7a1da42a980170596064c446800d1e5e002c7648003042e364477886b30d8200746618b2b19b20c1c59a8eb30606106c000812d1ab2148c16a818302c61edc3dd87b30156073421c829109c200547308271011a01c40f18211068e059407f814d1da20d640878344802b1b1c3608b2b00161da420d8b3b111a0bac165801f0ace1b14359808b0a16166c223800303f21264248830906260c3400a86fb03b204fc3c38425025228145268652803f04ec3f1401d802e2cec22383350c65005e00b8b32803735646a4828b018e030200bc2171b2200746ac8283001a3cbc778801b00e22ce43b48553111a2cec0058dcf079e062c66181830d2a0bb40a6802b1de20034797801b00e22ce400187e30ed200c4176814d1b9e))) (q (ReplayFast.packedGroup 5 0x18cc194859b022a2cba001cb3b0006114c0b88b33001e111c00c82cb0a1600145958b2f0d820bac00689ed04d2042c027817f047e03ec20c83a5078a0db404b8159019d000e007859b16662cec285800516562cbc360889505d600344f680030c66004c001800f06a60034597800916660b2c59d850b088e001459586c105d624ac4f6819304d22bec147804f02fe08fc0738349049a08cc4de8007138a27340cc827f11be0a5411d8a5a8027064c134810b026a1a1457d815f051e09fc027882d118e039c0b58187034e0ca403b84c10449003e0028b2b165e1b04006892b13da000c09a828f001d0016009800516762ccc0008b2e802700540028b3b002500561e78b288027015409b8010800b0f3459780050c660042002cb330ed2004c59d8015088e003400282eb0a160f043d5859b05960a7c0f2841b014602dc09280408027001400686851676001418e8015112a1da41808017001a24ac36089ed137a27344e2800900061ecc3dc87b505b60cf411c83bd002606b200bc2e1009e028a00ac00d12560014360889513da000c59c80090ed20c0408689bd10f621bc4e283bd002a0014342800c802b00543d987b9067a08e4575844b05b6004a00ac0051672003449589ed0ed205ec44a8301000604f40074013801a002449586c113da26f419e884912560b3c19e88dd0149003e59c87e515f609fc32a88df07060be432840059b9e003c6ac83cf1cc2001410b8d910506336420181830d2a0a74599853d1cee1a64062837504e2004c002800f1cc239dc34c8b330a7a336410b8ef11a92154c07a87fd07ae00f40a682c31986006c002800f1cc239dc34c8b330a7a0f5c2a98b3b05d6051c00682171b223bc429c80151d66005c59d84470c660cd200bcf4105da005c27b80a70552043c1e380370b1207fa00dceb5002b00140078e611cee1a64599853d07ae2cec175821702e2000c77880f9002e3d047a1850b087a0a4c157847907223cbc2bd81d7020216ec2b380a3052e00d402b82d10de60db4039843680270de41314005803e00143608b2e800b0f046618217000a07dc6e78b2f00262cec6c8855316663524200818906d635640008010800b2cbc6e78b3b042e003c0098171000a36446d28d49002a2cbc44a826a802b330c09c82611ab218041628db91b761c94192824f19ae091459982eb00020b4c59a81df013a1024211811f082e1d3c0d9827c80232cd404e83670021004e59d800d042e36445948cc10026369400d8dcf080219c430083e30f1a0bfc173401388a61d340068b290036330459d80031b9e005401b8b350246273c0af8651033e0b3c13c40059666) (q (ReplayFast.packedGroup 3 0x2cec2bf80070c660ca2003c00507860f245978b2b0d8227b4342888f0ade013c59d8003165a19ca002c001166a002c204863300022cd4005809d0afe0d9c1c98b3b06520e9c1d18215000a000c5968b33000e144c1758052800f000c0008b351676085c2bf83670652165c005809d07262cb40b8811907ba0f840f7808304aa06f424282f30a5a0d245994005800200140058b3506ce15fc08482a2800b00145978685111e1b0401080231676000c5968b330a260ac407d40058046008459d8003165a2cac599851300b603ea000cb2f00062cb459d80011665000e0028b3b00062cd42bf8367000e000c0088632800f) (ReplayFast.packedGroup 1 0xb2f0662001400083c9000e2cec0018b2d0ce900060008b3506ce15fc59d83290c65001e0008b3506ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008004000008820000000000000000000048020000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008004000008820000000000000000000048020000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008004000008820000000000000000000048020000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 77, 87, 90, 173, 179, 183, 206, 219, 234, 250] 0x400040008004000008820000000000000000000048020000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
