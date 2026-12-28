import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb355f2bc)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c436831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe0dba24c)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11318f) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcb58f240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac668cb)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141f5)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x108153) (leaf 0xc758730c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x104147) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x116a2b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101163) (leaf 0x12681c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39462865)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x1298a2)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2402803004003004)) (.fork (leaf 0x10d1ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x20220438861) (leaf 0x13583a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe25bd24e)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c72869)) (.fork (leaf 0x16224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x142854))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdc5b1360)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x111197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104169) (leaf 0xe75c738c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb956b236)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x114a27)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd8daa248)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120890)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce38c51863)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x128820)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0x108a0f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c54869)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd219431825) (leaf 0xdfdb824c)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb155b2b4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xeadce252)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c718a7)) (.fork (leaf 0x10f18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ed)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd45a1246)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12781e)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdbdb035e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x121812)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac678cb)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe6dc638a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb8569236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2d459895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c124e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc53897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdf5b724c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe9dcc252)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a8ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4346)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439853) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbf57723a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d239462865)) (.fork (leaf 0x13a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe7dc838e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x1101a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11018f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba56d236)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x133836))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd9dac248)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xca58d240)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe5dc4250)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 7 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe05b924c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10e1ed)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x123896)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x79072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe0dba372)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11518f) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbcd722e2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2844f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcbd9031e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc6250)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3282d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb7d68236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124898)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d639c71863)) (.fork (leaf 0x14624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe3dc037e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5702e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xdedb624c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe95cb252)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x1358ba))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1ee39c5b8a7)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe2dbe24e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10616d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4781f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462855)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d18f) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x104177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x17a2d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd95ab248)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc9d8c240)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1288a0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xdfdb836e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11518d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1161ed)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd4da2246)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x610a212422843084)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f80e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12789e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224447889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdc5b124a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a472865)) (.fork (leaf 0x15623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe75c7250)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8d6a236)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d452895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd85a9248)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120810)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10c147) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe45c1380)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1be3646b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d239c64869)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdf5b736c)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xea5cd252)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd65a5348)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc758723e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac568ab)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a473869)) (.fork (leaf 0x16224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdd5b324a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1d239c728e3)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x129822)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11218f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbbd702de)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d452895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12589a)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0x130830))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcad8e240)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c668cb)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10f1f5)) (.fork (leaf 0x1422744c821) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5250)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6d05a)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744a88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x814424443b946e056410f442f854617ec31b85f288571dc4421442984ba2a4c12b4413932e103e0e58a32880b235446b8298833328e425b81fb0332094a1ffc1b7053223121fcc897113e293a1f8c49713fa28da1efc3df104e215c14e43ef85e20a5a1f4c09b042d0f9e089811505350f863ed8a3a87bf28f44118221104d0f7624586a287b70d341a58296864328fc3fa832087b30e5451f83d58fea21d21e9c33b06820a6a1e8ceb51d890c061808d18879f0c0468b43cd860234521e5c3011a250f261808d10858b0b1461343c5858a30921e1c2c518450f061628c2087730b1460f42d785ae30621dbc2d7182d0ed616b8c1487670b5c60943b185ae304216ec2dd17f50ebe16e8bf8873b0b745fb439b85ba2fd21ccc2dd17e50e3e0058bea85c30b845cd438d85c22e621c2c2e1172d0d761708b9485a70b4c5bd42d985b22daa1adc2d916d10b6e16d8b5c859f0b6c5ad42cb969a0b2c1678b3e86ab0b2c59d4353945a14621a8ca2d0a290d3e51485028293289c0a440a19456028204fca2b013d022e513808a808b289c022432d947e21c2195c77312250c9e4f689ac864b28fc4048321913a21ba18ec5d70bb2293a18dc753124a23ea18ac2a10a8e200c29d4311821628ba181cd2d0eea34ba180cd0d0002343a17ec1c71465057e515815d02bd0bee4c88a3305eb017c51d42e991b6237414c4049860e012418742e79462196c55a865885cb2dcc5ba82e38a9e28d216ecbef05462fc216bcc0d181e0576519815d0c3228da16acbfd15062ffa168cc2918560b360c98a32858b306c1538c1c856f2f6c5ec8a7d176103e65e280f9178d002e5cf800b05be0b845ea82b717162e6c5d5800b05c20b4c5ea82b717ae2ef45df8bb1174e2e641718b88856f2f1c5e28b8114ea2e0a005c2e505ce0b845ce82df171e0b745bf82d916e20b5c16282cd05a20b5415b800b1d863b04580400b80162c3a15bc2b716390b5616a8b2685a30b4459a42cd859a2d12162c2c516a90b5e16b8b6285cf2e7c5d742e585c20b7c1698bc117862ec45cf8bab17362e34171cb7b16e629c45ba42cb85962ca414f8b2a85970b2c59642e197220a945c942df85a60b745be42d385be0b8416982cf05962d3c5a88b49167a2cfc59c8b2d024a2caa170c2db16bd0b7e16c8b6c85bb0b7416d82d716c10b7616c8b6e85b72d5c0018b5885b32d941508b6685af0b141698b52858b0b341628b42859b0b441668b3285a30b541688b2485ab0b5416b8ec11d7e2bfa16bc00b16190b5615b8b1a85a70b141678b40858b0b341628b30859b0b441668b2285a30b441698ebf1d7a2bf2169c00b16150b4615b8b18859f0b141658b2e858b0b341628b20859b0b341678ebd1d762bea167c00b16110b3615b8b1685970b1458f82cb059a3ae475b8af6859b002c58242cb856e2c4a162c2c505963aec75c8af88597002c58342c5962a0ade5158b108017289c581400980122acc00542b380122ac400542af80122abc00542ab80122ab400542a980122a9c005400780122a640054005800a297c00342a7800a297400342a5800a296c0034003800a296400340018002295c00142a38002295400142a18002294c001429f80022944001429d945a28a4525429b9456289c5244299945228b45234297944e28ac52242958016289400442939432002a148ca1700150a2650a800a8507283c00542799406002a137c99d0015093e45d800a849722e40054249916e002a120c787000d08de3c28006846b1e0c00342218f02001a10ac77d000d08163bd800683c31de400341c38eee001a0dbc749000506c63a1800a835f1d0400541ad8c62001a0d1c62f000d067e3168006833718ac00341838c52001a0bac625000d05ce311800682e3187c003416f8be2000a0b6c57b000d05ae2bc800682d315dc00341678aea001a0b2c573000d058e2b8800682a715bc003414f8ada001a0a6c56b000d052e29b8006828f14d400341458a62001a0a0c52f000d04e62968006826f14ac00341358a52001a099c527000d04c62928006825f139c001412589ca000a08fc00709c6001208dc00709c2001208cc00709be001208bc00709ba0012082c00709b6001207ec00709b2001207dc00309ae000207bc00309aa000207ac00309a60002078c00309a20002077c003099e0002075c003099a0002074c0090992002a073c4a300110386221800881bf0e6c00440dd85c6001206cc2df0009035e16e800481a30b6c00240cf85b2001205ec2a9000102ee153800081730a9400040b78546000205ac2a1000102ce14c800881630a4400440af82da0012056c169000902ae0b38004814f05940024091826e0002046c13500010206098800080ff04bc000407d817a001203dc0bb000901e605c800480eb02dc0024073816a0012038c0b3000901be058800480db02bc002406b815a0012034c0ab0009019e040800080cb01f4000405180f60002027c0750009012e0398004809301bc002404780da001201bc06b000900be0348004805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x28fa312c873147d04ee151813a86cf0d9c51e436b86d628f21b6c36d14790dc61b88a3c873f0aa41cf436f86de28f2311c2a70c65188615080828c3f0a7c01641cd839a28ca30ec877147d111615584448393072451941c1838228c20ddc1bb146101de0018076837b06f451841bf837e28c22f9c2a30be5086610c8a368437086c51b421d843a28da30dc86f147d0cc61988a3a8c33194c51846118cb628c2307c655146118361598a1286730ce451d432f865e28ea304c9b3148500260048a1a8bfb26b452145f98d4628d22fac9b5148517c64d78a42821304245174107820e28ba239c473148517be12c8a3884b7096c51c4429885228e22e2c5c5145d14ee150853a8b93172451745bf8b7e28ba2e3c5c7145d17b63808a388b87170c51744c58df628e21cec6f714710e1600484c485b70e741c28be3056e2f645ed8be50baa2f1c5e58bb5173e0b6a1c2c3850bda0e145cf82db176e2e841ae857305ca0d6c167858106aa2cdc5328b388bdb2ec45da8b9f05b517ae13e825e865b37342678dce837306e451842f9947e221c19642f785ee0be414b45e98e1615342cb45e3946606340ad82fc8bc328fc43745dd946605640ea81d0874b0e9414b410d821a28ba2c0c581169515de2bb8e888bb715dc7434385870a2f42172c2e516ed15ce2b98b848bb326244b045d7807a013c18445c1946a1b4c35345bd9cca264c73345b59b020d0c6c145b399661b5c65a45b19b9a21646e745ad914228ba2d5c30701b20c222d4c00505351696679827f19e1168e6608cc3196632d46538a95193d16866c087e71b05167e3608a36886710cc4cb8a3a8b3b0c3c531830a8103020403f82fc8a230b041b4406180c2144451741cf839e28ca2c5c85510a2293a146c43102fa102a142c6370c7e0a6213fc27f050a0a3451942858e5a28ba13fca3904fe0a1451b8731145d162651c82650971095651c826504aa16160fe81fb052d13ae2b085be871f0dec42c8a3c866b0cd451d42df8c82190c14c42dd853e13aa16bca350d562b2435342d5946e185436886c485a7200c3ff8298858b28fc4398ae910dd002e16a8585058a0b5c16c8c0b05ba002c5cf82d3174e0e3c15b8bb880170e3c15b82df177a2f4c0058bec8b0b0b4461a42d59892311c2c28c3705aa30e22c2c2d9180e0edc1e283af85a230ca16cc3af0b0a0e145e982d905be2efa2c2cbe9070a2f3c5e28bc717ce2f6c53f8bd8870b0b645dd8b9f05b70b2c5d142d985960b4c5d442cb870a16142c482d905b61604165458985ca2de22c2c573170d16062c28581145e2d1c2888b488b0b28ec5198b4900c62d1a2c0cb4700c22d222bfccff000e34022becd3b000a34f22bdca3f1bf6228c6fc45798af2396c4be8e5c8af328c472d84271cb915de74285231d050e3675282b31d4d0b8675680091d5d0b7e1698bad05c215cc16f8b8a85a70e342bb82e505a515de2b98b8885a330a41688a390c8a30aa10bc217146d15d651981d900a6103a2b9cb81013a2e0a2b8cbd917b617942ef829c839735ec6c78d911b02360c6ba8aa31ad5071e51981c70156072a2b7c29d0adb0a9414d456b9486270c33c89b28ad3148c4d4847a8acf1fc4527456594761f543ef850d0a820a743f58a4e8a831fa42a045638a921ab22a8c6a91469153e30386a88a831fbc14e453d92e2257a29cc4f109d514de47d8ad911f914d64108a3c8a671a8451a453186920d1414d452f807a0d24184452d996632d43738a34843f087c51b447788ee290a295ca4313da23344d645299462061c20b81ba8a4f232446582988a4b195c51842cd859a18f451c452393ae28d228fca2f0b86053428dc5cf05391466068829a881b103420a8a4c8a2f1dcc426406180c228ca28ac0c701920a5a289c3ad07560a5a283ca3b066a0ce453588af145d140e51e882715b220a20a6ca2f0b8605342df450187a60c22274c1dd1465139e12a825f152e1c0a272c8231479138e43a8a3e89c317842f18a4e89bf249c4918921124a0a742ed85dd149d137671f89291c81136e469895889b328e414084d782f210a2118ccb3046232d226ac5e70bd2293a269c6690cda293a244ca33147612242188463065e071c06880ab0535112e40b844a89a31c4437c44cf90d2218c14e44cd950a0732265c8d1119e0a62199c333147513266328c7a898f21345618846821f043c51744c387222932260c82b147912f63b882988973095451c44b5922e2b6c48d4111945e0a04088440593da101448b44af9cde0aac73844a9945e09f408844a7947209ec22c44a59c7e390449b89390539128e0888a2e821728bc539810a813b02742b18a2e894336946dc449d9c0a0aa470344839d1e120a24dca2f0502042a24bcaa508f112463658a3689170e842394489947610c4199445d88ba3a62241c45d1d2d11fe4918921149d11be51d8431066911ae43a8a3e88cb059c2264463946610c4207445d9d260abc74a445b8d221a3c14c40a38c76258200cc0190145116651c81f304a507460e88a3288ab05ac14e444d84420a7212bc25714710f7e1ef8a3c84a7094c51c444b902a0a6219bc3371475110e15784a8813b02742b28a3684bb097451c443f94621c4431d843e888311d4521409f946e159404f443f946213f44ba8654887b0bbc175829687df0bcc1f742059086) (ReplayFast.packedGroup 6 0x9f422c41418c1e0504308478b92d625cc5274789850a256a3c3ce270f0b38dc72347838ee626443154781871e0a6a3bfc6c70af6117433783af09060f1226cca3904ca13623bec76d0e9e2324323477b8da60a723bccc91194d11563358618840b28bc2b08849040a11542e247778a8614ea2f7ca3904a62a242f74761835a05d432b475f89f2173c2cc474592de22fc3a2475d945e17342ab85c48eb7157429d42779472098c13b842882cb17e40b285508eb317342a485968e8b1cdc3a2473d882e28c4303897d11f9082639e8a36840f081c10482fc85871d641618a3c8eaf2204447847e886710cc21884be8ea7262c4b389628e97105c01f830684330864542821a8e93185432b44f389e60b7231ac6390c6a0a623a3c309153a0c323a2c8ff11fa1d4c3a1c605053908d647e823511ed194630286508e83230c46282988e7f1c2431d87028bdb06440be8a310e120b342f6473d8aaa1b4c39dc4911596193239bc9250e6b249c14e4733832205f451882cd09a1133651984cd081d0e9631d897112c90e8e1d183a48e6327bc51b472d856a18ba38bc143037d1c56319870303e61c9c51b470f88e21c360fc81f7052d1c0601a86f68dff0ae431746fd82f205fc1ce46fb82b604ea37cc1d503b20a6a37bc2c108420c1a376c3a90dcf121c23e46e384f609940bc825e8db728dc0ac822b04311b2e518803d03b206f2364c033032a187a345c889071628f2338ce211c610f2e70a8df1079519b66e88de08cd336b46e146679b5a36fa32ecd871b39196e1818d708c17356c6b8457f9ab635da2bec57f0af9169665c8cce8b0332e466a45798772328a2b9cc8d194515be6468ca887630ec463d42d185a2315a290cc3d18ad14761688c50879330f462843b386b619a46c4435b860616946b9430386060d6c1d983c91a450c0e1818d5c86b712ec1ad866719cd12ee21c865d19a110e61e8865b19750f461dc860b19490ee61dc8581191d0ee61d8857918f90ec61a483b918cd0d2616883b118a50b461cc82d1187d00b6007800d053e016c21e802c864f0d345218813064d0d161a487ed0fe60d142b7439793321482147ca0b0a3902a614780a8809b0e5c0264151887205420b0c4bb02c10b2e165868a85cb0b2c5e582e50ae62f821ccc2cb07320f445e645778cda15da257c4af0ce11b1e33686708d8b38f472646c39c763932360ce3d1c951aee71d8e4a8d6f386c71646b59c3638aa358cde9079d1abe6e58ddc8d5737246ee46a99b96376a353cdc91bb51a966d28dba8d47369c6dc46a19afa364a34fcd7f1b251a766bf8d948d370f0c6b3430199b60c0234cccdd06011a5e6588cc48d2732c4663468f99063262005c00b18e51a360058c708d172f2c1cc42cb8d160b2c5d2468b97422eda170ce9d05c10f1674d82e0876f3a7475043af9d363a8216cc2d918b50d5616c8c5880170b640058c5c85b70d5462042d98d160ebc1e283b705b60b64604468b86aa3112344c35518850b8674f82e088bb3a4422e45779d0215da338ce7f0aed176e73e85da8cdf39ec2ed44af9cb212ba336ce57095d159e72a85668af7394c2b345659ca215921e7cdf7079d0f366fa83cc893b37cc24e857b1bfd127624e8e0a8cd335bc2d2c3031ab10f0e69583c2878334a41e043b59a4a0ed22becd2107650c0e1e485a50afa347c1818d308afb15f469f45a59a963532180ccef06010e6e676839a86bb33a41ae457f99ca0d6a1e4c667079215fc67185a519e915fe2bf8d028ccf333432eccb70cb73284305cc8b0b0331e42bccc630773313c1d8c2d118750e665ef82e485a315cc16883b9076230045ee839885a30b44616457397920f465d08bb2859f2ce4167438d966e0b3a170c3d105c20e3475542e185c23aca1e8c3d10ae60e34754457385c23ac2257c4af1cda15e473144af895e39da2b3c5671cd615e47304567895e39d22b2c5651cd215e472f4565895e39ca1e7c3cf0af6380a1e7c49d1c1d0f361e6857b1c010f3624e8e0c87970f2c2bd8dfc8797127470443c387860f2c1818d38879715f46a343c39a9635521e0c3c107860c0c69b43c38afa35121e0cd4b1aa50ed61da83c1060634d21e0c57d1a850ed66a58d5087670ecc1da83031a650ed62be8d408767352c6a7430186020ecc2d28cfc876715fc685439b879e0e6c2d28cfa873715fc684435d879a0d742d28cf886bb15fc683435b87960d6c2d28cf686b715fc682435586aa0f0c16d8c0507690d561688c3085cb0b941e083b30736300a172c2d1185d0b3e1ae857305ca0d6c16783550b0115063058a34872b22bc5178395115628ea28cc6cf14761b4c36a86d10aca1da414e850d0fb215042b342ad80020c3c0248519055914e635886af1225020e15080c10136020a270c29f0a71137e490892309c2137a23dc27f0e65096651c84b91516096223aca4308f62a4c23a410b8216043a05fc2a5017d11e623c8a4288e311c4521465988f6290a32bc6c9146d19563628a368ca71a9c51a46518d4a28d2327c6ab146919363638a368c971b0c51b4007800e1d12324c65d14610da61b48a3c8c8f00043a542ab8556269a322c2af140d12fe3ea8a3a85670acc25f463d8dfa28e2319c6f9147118c64128a3c81430274050462f80020ab2316c827147918ae3ef8a3a8c5321e451f462790e2))) (q (ReplayFast.packedGroup 6 0x175609085d5145d126e517805f0935086610c8a3692e71a2c4438a3d05820d9a4b5c1a305390e066e683811b9d25a65ed8bd902422074517495f947e2034450861a92af1c9c5174953898a2b5c31947cf9ada1f3c6b549518e821d34323494d8a4e1d44323466d9b022a8c6c143cb8cda0f2a4a5ca3f101a186a4a3ca4d085a076c207494594721314319827f15ae086a49fc05f021124f602f8a32915728cc0c888aa927728e439087070c7924de32088d112b1070651881c114ce06fa49ac9070c3524c65cf82b7178e2f1440e80c517620e62195c991065524be2a18677120524ae303897111ed247e5688532921f037414d490d946e32742d98909994e32f2408ca3109fa20423f8c57b0f0f20e43c341cb83961fc2437c86f147d1f163e28a3c85d30ba432340bf87ce02fa483c80710160a62482c8070c4d240e405855f0a75206e4e1881a920300cc18345a39986168c64e8ca691bb096c53c825291b71cdc48d45e1947e202445085e091b3033430f48d789e20b72400ca3f100223564438626917b1a2c44686b0917732cc4148cb4917328c413281ba916f0c2c54d83088a231a2c4438511147922d606080c3052d175e2d585d7053522ce34584e29163375c7238de51c6e0f34457c8391c4d22ae21882fc91472a6c1b6454b8a960a7244cc7210e521d5a44ac10714ee0422449c09d1085224644e8842911727c44db4889947a0dc4537836a910b056c10b459f8e4e167a436ca3310da220e51d8a3300ae10c4199804f08c521de43b829a90ff23e456388fe90fb1a0451a4879807e06e2280c2ed0a0121de001829c90eb1dc43234873938626da438c05f145d21be446862690db017c244486b87121d2a42cc38910b1145e44e851690cb23044f689b690c315040de485d856a0a5a42dc31100d6041a33dcd6b1476362c6c685a11aae182a0fac67b03ea28da28dc5cd0a3521661608411060d21460dc80af0375213651785c31582171a3f4c88d0c491f9e15d830e8eff28c4303897d0c1d122e518860712e2183a031ca43090e122a030c06300c228ea358c30515420c32318c8a50c3518a634583950c511306153829c871b28f4260863085b70e346268a33146230e43d882db18aa31a22dec5bd0efd15de2de85768d131f9c35843cb8fd21f9c1e545658b7a159224ec7e7093915f61c6868886071e4c2be42cf871a1e4c16783031aed0ed63c983b488730e34167843919a90f063c983c08d371e4c34d4355871a0d52425c38d05b50b46167838d05a10b661c682d886b70e343c982cf06b5196e167838d0f26196a2bcc38d059e15e21e8c38d059e0f421d9c2cf071a1e4c1d98d9c8a3b0b3c1c6851c89770e3416784ba90930b3c1c68439199d0ec61c682cf07610d261c682cf06910e661c682cf07310ade1c682cf056d0ee61c682cf077232a2347c00b0d1d1b1e2de86c6895f16f425745678b7a159a2bdc5bd0af51ade3f486b68d6b1fa435a43cd8fce0f321e7c7e71bd60f3a420c7e91c2d20e63f48e18906f06e402381be906b062c0c78296905b168c6438c909057259c4b68a4e90531b94370829c904f28d433988258da60b5a324c29d0e6e1da448c45259462192456385249047072454681d0904336041a28d82903f255431947c5910e1f1201dc34100760c3240ecbdb0baa2f6240dc8c10e6e23f240cca390322205e13d825a902728c427888118e32183a402c2cf071a31341d84803910e189a3fec33d067e29323fdc89d10f513be28484ef05b91fe633c8681146e07d413d825c8fe328ec2da8d8e8fdf16d46c547e388ba19bc24187e28fbf192c568859e8cf719ec51a468d92de258a005c38d0d1a1fbc62587eb0fbe002a3f7c35500151fae3d88c368fd338444698e12871b2ff42a08bfe859f1fa416784ff07191fa6518838d00860b3a3f3cdef071637b23f1cea305c11f7e16d82d88ab7156c29d4237818a061401841e183c208dc42547dd8322064c4ad471783aa1c5a26cca39018a13623edc9ef119a26da3ecc23703c22112071c2990996185c217405b81c6036c1b4403180b600c23ebc8c7136d00c6018861e8b7f04942df47d58b8a04cc2df475f85c615341b744f98b9e13e43af87c9957616523e3c5d10ba6293a3e2c54d09c9130655e84c08ca31f1455d86508a3f28bc14e850d0a3d155651785cd0aaa1712328ca350da219423e2ca350da218142a846538ee6247a12bca390e3e1c6412b8179146117ee51a87190bf605920c1c5f90306194a1c5c38b112a28f23e0c0350c3d1e3e2b086cc8ecf28e413d878e82a7210c3b3884d02a60a723dfc5611085123e62f81eb18c10b9662683c88597107c24782b2856f0b2c15b82e48f7b022437c479f84ca1e7c51a47bb9b161ee66af8d748f6f317c3328c608f6738fc49d8e408f63317c0ee8c608f071e0c51d47af9462180433286108f57388c71947a9991232420f8c64d02e6167a0f7c1ef03e20a5a05fc099017d1e9e426815310851e9665986e119691e8e134826314991b5636786d48f4302743cc4749946e1b443a4479f8c0e28c23cec265146209ac2a78a348f37066c2a847998f3228ba0f4c1e908891e6614081068dab1b5452747979b8a375a3cac8370c591e4e68d82c31a391e4651c82810f1f064412942c9859218ba3b3ca3b0ece213411b862a8f1b) (q (ReplayFast.packedGroup 6 0x2e7c28e44bb973e28b425d4849973e28b442443b1973e28b41d84349973e0d2215bcb9f056d132651684c8877328b45cf83b88d1f28b4347400b945a002c6418c9a88bb292c22e44839496120a545ca491b412a265168c80950b28b463f4a839492368a540c4cb0c2e244a53fca3b115229f628784be94f727dc45f8a778ee6247232cca430cb22a44239477b8da21dea53aca3f110e189a539c035005929c604c810894df0e2c18347fb827e04ea0abc15702750ece44387fa86b728b45248b9f06b6197452883b28fc7292c25787e294d732fc644857294d325c431d895a90f3109c4b8887914612996034836e94c722943124a61945a2e7c28e84c90fd60ec252fc5730b0316041ae49a19486270c4d04a5d860e296e54f830494b325c44b04a578e4e2956339873e94a710841824a519ad619b46b64a4b9d1627e47464a499b2e28fc4068d988b4732b42d14a478b2e2adc2cd479b835a1e6a36bc6d7045e28da522c17f1465290609f86fa945b31d40fa8c76905b28dc64f8cab105928ae2e1858305b928365218a0d08e127fe7198dd313fd28a601e8341116d009e16086ed004e0c1a513c8af1c6d289608d81170e6d288e021830692030e244804a21924a23fa50fc5a50605010e27f80431461287651c827d130e17ba50dc88d0c492866160830e90ff249443f4a17996608ac65a41bd84fa061c13280c5096e097a0a1c6f9028606f250ac27b1471211e4238aeb1089284e14c89070c8d276e5cf8a2f178a20741a44399973e0e62341cc93194e276a0fac1f50d0628e2508c94d1af1283e24383a100c62a4432c4a0d955211da505c67d0cfe0a621ccc399056e20745e34a098e221312427c561109d281e38f86eb097117ce32085f2940b246456e891a806f00dc025830a940736042988d8294030d7465e8cd2898336042608d8293ff127471145c186520c7c18541838b82060a03ac36900ea0dc21aec9cd06b90c0e4e68302873727341cd4699939a1a62180c9cd06010d6e4e6835a8cb7273432d43b3939a0eca4fec389147906fe4c88962815702ac05381be93eb38bc1e18e370d8a16f426e8e4693d728e413d825293cb0fc419547bd86e20db415d87bc890b120424289be856712141594819947212dc40c488b9012222a3c3c21104160bf2351cd5f1af6072c34e8da30d4636d43538dc5130a375c35d899f0f0e16f20e5cd7b0395278e517805f0f31278652188090bf9277e38587029197232c4cb47a99982168c2d987a8905320a451a48199472206453c876693bb317c3358c608f4b1e9451a47f39b021fcc6c149db997e321c2b9496b828225ac30849d992262bbc48a48538d160c1a1efc3df1479152e002829c815b28dc13e821b015a085a22dc45b10c90f7e2a583de871b28f4429838c895328bc51b809904fa12a44ebc079043511be51d83d308dd274e51c8193094d273e04c8980867328ec19c8a6b06691a16342868705311f6e33c87da87d710dc1f58960884f109c4b88a30939b338438f8cde85b30b646268c54886f10dc4c88a3a939328d44e185f891eb23d457788f6938f15843ea49c594621c2424549c1831200c2341c683146926fe0ed81d7149915162a2853a936b210c57388449367258c567895893631614376813a91ab30e42908a3118d231ac3d88c4b07910b4e51f82d311a926be4fa80088f1b1e3451c418383060a72407c80f0855149651884f70a4926b6171859a9137010c16e45c9945e15842e484df08fe226c42645c9945e1c942e885c893570bec17e438d8eaa0e32292c1350a49138607884e09317390c2b348f9947e2024450861a89c30a14270483980a2144225cca39097229ec12d478992e21e2234bc9cb0c891a4e34b8693196632d46558c9f152a3272417c82f1066186a23ac6ed090e11d20b1c59502c6164a3c9cbc5173e0ada0a3c147026e171a35bc47f149e272c47c46b59316290a273c4e70c651a2634486b6879f0f3c35b43b5879e1ad21aec35d07690d561aa8c6c85b30b6463746b790721ada1e1c8391c510f061e08793078635a24a8c3c11ac925361e08d62879b379c1e64437886e28ca38fc71f146924d649a8a3e91071a0c31d87090e29122644184888ecb1d944a840bf804602fa482c0f712991dfe20b877e9007241451f46318c6228fa38bc717146100c606180308f3f200c51f426b84ca09ac3cf860e8ca3194451a42578e16095a211c4110842108c518863b12b51cf6208873c8d930bcc36440e381f6038a4d4c80b0eb513063f685310fe6130246ec8dd1471208e4118a3285970e1c165408b85c6022a290c57d0a41269e13f87270851269651f888709c504365178099021903be33b80ee8fbf1f7c51b45f593da17d2087ca2f021e29ec084493f945e0a0449f49a389ee1cda4d0c6810be1267e6f283cc933b063c30fc05d0c3d266e27e84ff060d266651884f10915265e2ff85f2932724943b58916929b03c43fb87711299262e23986210dd9247e07182988ddb0e9c1d482968dcf1b9c37683a7052d240e51a891f0bf103be2a3890281c703d4077867501c50f5651f888707a9261e06580cd052d261634486b493070e0c5264381870216c451e406180c228ca4c0ca2f021a29ac251497f917e26441d248419ba612764208de3093925f662f84d318c125de62f81ed18c1) (ReplayFast.packedGroup 6 0x2b1424844d597b613545ec4a77930a2c924c5c56f162d1d463a88874878b27b453b43af875e0f1208bc98b022d17ae4c385ea9623261c5884555945e22842aa4b57921a2b6a5aac26502f22c425a9c2b707912d466c78a88969f36f43334b4d813618821c6c9d50719205e51c8179102d2d2e15b8b1b178d277e33989de8fe72bdc54587f30c1622ec50f4a839ba638dc24e83c293ff27dc3b989d8936327fc72148d1996632d429686dd07f11f5e4f887d68f7b261c4d28a2e8ecb28f41c487bc8027005c00989b085d303c407b82e88bef234433e85f68d3303c407b876487831a641e0430186020f0234dc6990d351176180869a876f11741db43af88ba0eba352ca830d492cc65418db695132a0c6da435586aa2a2216cc2d915110e6e66c839a950b31ac5424a1d943a1e3222dc80908b52c865988a42842b085451d4afd95fa28e223ac47514851c560fa871496332bf451c4abb95fa28e20dec1f30379283e5078a4290e3227451d8395114221c419944e181d6138205fc021017d07fe0fa81fe84e31c7c1384a73963228e2282c3a90a09030e4628aba805b030c01649a5934a28fa503c1f5140d286e50d8a3e829315040a4435180c20d420c2c18514e5045608a81d900a601da181cb21060518be0ae8914824f1bb4598405580aa049c188459f946e15842cf4613924e184c50242c7858e18ba5a4c3e706212d1e38f82650c652d1659d829a9687185c54b4b4182f605dc14b484990920c0a59fc90505bd2cf6389870708fd2b3e4c28dd7159d2cee51785d514e12ce66648ada966f19cc3814b35997a160258bcb170d0510e66de8dc086bb10e41ae4b339142138a598c48707b61962597c737123919d651b86170cea195239cc6ed08e50e5e1cb8738965b22743c14b2b94761dcc53f4555945e15844fb85550b8a1f5439b8a05123a18543b5851a965304bc14c4b27947e227430d4ab1996632d42968ab0964b267c560ce2f1c3a137456047858d761e12591c6ed0cb11326264856e9643321c4244a99910e2a6258fc77b0ca90fae21383eb117d2c764f3882a9637269451f42db85b62a1246ac8d515092a2e6c68a8a96331c9c57e4b17961a32f258aca33189a1ec41ad4b1397b6049c5ec4a73819a29ca588c28104bd29060bb8a4095872f640948ac28a8b151414c4b0f84121d2414e4a1d947207cc50e815b0ed12c362d98c9e8b4b25bc252c8bf12c10f962d2830287c738fc72084a507ca0f8c2b64b0b9472237421480c90b091da606580cd130e04fc4d842158ed2085448e4b0982ba246a456c03d14a508ae6598cb5045622b2583c9250ed22472282c1770a091d0e3a18536960b0a1c0834649806a0c2a08bc11f022e046c3244ac7996632d445d822f045616a2362ce370d8a13745634b03996632d4117822b07a509b60eb826c96030f0c71b435380c20d4a2d2c5650b492aee33a8aba95df355c51d8d6d0b6a2ada516cd811b061fcc516492d8a1a21323e3c92d0f8d060e0c181398272164a3c9c793073213645d8467b987228c45198c4d0f622bba336ca8b0cda19ea351cd7515ed09064a686a2842b090410a4aff99ae0e6a57ec6730e1618f2027c04f121d2bee6348a8486270c4c1834af192ba2bc44ac4af986761f9a57bcd8b15152bd601f88b886270c4c182431d863a1cda574ccbd15d12bbe1e484c88ab719dc2ad4ae99aea334c1ae8d5e95cb185449386050c471b443114ae38992324a2edc8df12b9139647888ef09c915962648572890715942ed848295c335846ba4adf9b162a2c6d847ef8fde2a2a56ec737123129ae6498a6a959b22bc73c8acc94d732744868ca714d52b6e669835c95b313246498ca695a32ec45178bc5103a15e2567c99f0d7622bc566ce37158f391c2bd87e2958704ac526468d917e1a323ddc7bb1515299e1878a67061912ee25d830295831aec45787858f0a16f255fce3f12523902136c26d03752af615789be9577185c4cb46c980b2030c36445f78bee184c2f9450583ee2902147c28f0a0900b6019802c95732adc333465d8e1228d232dc65b0b6a197255bc60b0cb92ad633a86770531225644a8a2e95670c0c2d286d799661b5c65a40d581aa0c1a1b0c361147d2ac636e8a4e955f279c5274aad947218ec3194aa784fe2372552c8bf07492a8e303890286c31fd4443862686af0d5c1b08658954307d40f9863293172b2c4c541398272165a3ddcd6d1476355c2da87ba953b16142384a21910e164a456c6d705351fbe6b68a3b1ac235d43f74009915a00221d9c7f50765262e08b811b0969147e2aa851e87c3391c719898b0fc50f7e3aa8a20871b0e341ef4215842a0f8254cc8a110f512d639b891d096a1da430a829c952f27dc1954a9591c62472548c61509692a36152829c94df291c53785969503143c42642759472098413a825a9497196c32e49e993d2293a524ca8105310f8651d83e1157218aa3e2c7510f8928b63f6829c93eb28fc3fa889d0c3926d63b989b4806f2f644b48037053526d6454856113ee26d2337c66f090526963fa88a113491a8e5248a4b0d45273652589f4900b28b45cf88048b7b292c2de465d94921972167ca2d173e27341674439973e28b421c46a594921a92250ca4909410b465cf82d08cb72e7c516865a8af32e7c516857887a32e7c51683d08a3b)))) (q (q (ReplayFast.packedGroup 6 0x22aa5a7c49d169e37525d1c27f05020e725cec1dd000d2e3651886350c1d074e143805f03a52c16021859a951f0bcc3804a238c6618f4519827f00be0bf4166817f146127ee161830682db05b439b44ff85da288a1aac35518be0b644258c39186e2a3c6304499946e27ec24c4045946213fc022434f80860d3a05bc0bb016d2a665c68a328c3f2c1451a435d87620d721dcc7f515310ec61d883b88023004430f4b6b87622f2a3ebc8090fad2cce5ce8a3295db2f2451748c3977e28ca3a7c8c30e9d2b5e4c88bb495072ccc51f476182ea1d820aacad71465003e007815489d713ac51749df96d628e2146c2ed0519195e20b8a828c131c9c4ef4013801e004a24bca43092e11c22f8ca430c122bb42f8439d873a28e2041c34d0105124651b84910cad254e13f8ba28f970e543e5481592a628e2174c81505d11e063c08dcc84eb28e40f982748beb17d45214bfb803e006c0f14021804a00840f1470784fe1c9c10b45d18ba21c1a3a2c427176515a63ac874487e30fc42b44bf9882201225fac3cd1ba637542d88dab0ccd2dbe5fa8a3c8bf328d45058bcf0bf11efe4fb87be96530a9c1964b1d8faa0a72442ca3704f6221223dca390c6a2dba1f0c8bf14c61dcc4c887571102259458e891c872f38741f0435188f60e5c1a84ab382de2ca23c0cdcf07021e023f7c3810d4e261435d8dd7133e22bc71b8e47095e0ebc33785671c8638cc711849d1ba637046d88ab30fdd20ee41d883d0b8d0f8671183e097ef28bc28d829d0aae171a184c04306110f8671784dd07c12fd615a836897e7015c2074bf194660a042ba4bef94621c642454bed83ae079c1734beb85361be40f582e6965728ec4c88b2a97d3105c45b4b8d899a073c02b8b8c855b264445f89b2816f0ae405b82ac95a72334283439d898a2b4c1ce4bb3976625725f3cb7b02032a1c0e440ff8b3e03fc0808be582ba0bf25f1c971007e28c25f0c075009e0dc2206c49508192b1651c8585130e1e42041c08701052656393899515892f7e30389c311f928662088a1897bb28dc36a86730e752f5e51f880b164d2f566e386af130a1aec36382e10cde15ec5e9ce471c6e22bc4cf8bd188723762283c99113650cde51d83950a0e29b419b4bcf8a46270c32c4867872a202430d41a38c7628c20cdc1a303360b9a42fc85f10ce293a456c34111591d3e3a7887489f3223427c4bcd8d162234187433994760ce419d859c97970ee456d48939126128a439c68110e52f261438112885722842154bc1978228d258bc073162d270617b89c0978705645c54bbf83aa2efa5e0ca3f096e28e43408224977f05640e74bbd80fa0a6a112c9c310c902fe05f8225045a2932432c80910c92eee51c87050e4218f25dcca370e4e1f7a5dbca3302fa10c45ce479b82ca1e6c14e4b83946610c402f8b82976b28ec21b82fb065e2a7c1984bb395e6256a5d7c1791465135e51c826509ad2eb614b843d0c3f20d430f48a3947a228c1b54b17947a01f44518b1696f315f45198c4d18aa2de25d5cc91105a32b43d447e9947e1fa2087cba9021e01ec038836a975301a4037836a954728d438c8aa28b2f15344438596974f28ec44e8773097d2c5e03e807306d529661668a5887730e642be8c5515f6324c1dc8b17146909b61368a308fc715ec3f14ba589fa25ec32f453b8cfe14ea586c97112b52c161e88b0c9093327c424448f945e026c58241e398be3184519848f03c52e8e04e85b7020d2e8652188090a552e7e1428964973b076402b84cc89a7134c308440582ba10125cdc7af081d1f2e3ba87cb065d2dee13f8b7a95af056456b4b9994ea1fd451f4b378e4e2cda5cbc8a1040921fe3aa887e970b25c445f8b84972b12843534b93947e1fd417c4b918eea245a5c7c395058908163ea8204971b056414d4b8b82fa1be40e949c193820a5a3b0c1ad09221d825c4c85b09112e1e3db89dd05392e1630189270a6d2e0e14385e28ea3230c3a8496b82ba28122e1c81305310c764b588fc829b170c0a6831c97031c4438141e383c60a6a1f4c28707d123de4b888c711ed2dfe0ef8a4c959f357c0e58d7b15121a746e286a50d5e2b3a0aac13d02aa004a111c2230ff92df645082c48bdb19cc39385ec96db06545b64b7b82ba0bf25bcc2e516ef1fac57d4ad783c6208a325c64b0caa2b5c51b440d892610325bac603124e23ea2b6c56d12d52dce277829896e31574421431d9242248c18e43658eea1dcc19a435986ca0d642394b6f8e12282c3194b499922242456d428d882e0a32172c52105ca2a12275c72709d5273e51781c71691044e5178113139d036606780d906610ce606780d906712db60c682969317321c648898b14692dae3858632959732f41cd4a83884e22fc4b14a73856e29cc5e349199b822a0a1a9c91d15962462147c28f06a52da645f811696cf0b7c578473b8e7628da531ca63147d2d966c786a496c7287c2d98a348b4316846ab4b6183aa070257acaf51461176e2ed895896bf28fc3fa8a74921b28e40fe80cb0bdd192617786488d47324448643b7947635b42da86a285c30edc1704b5d8e161c0a219c06108652d562c28b5496b707d4340847095872b0c5ed4b0d8b022c341ae4b599ba60f325aac0c516a91c1e383859693cf279c34b4b2592a235e2041c1f901052b1645389ae8923) (q (ReplayFast.packedGroup 6 0xb8c1b48449042e086c0558bbc817b28fc20088d30e5a109c4b18437017a0474128824d047e24c41d1895b145e28cc3208643130e241c0488b2705ea0bf2398cbe5132d1cb651f8401017a234c08e8e1d04a2093411f8239126215f41658a6905b2355c46a800b192e1a4c1d18a2f130e089433d8c930b461a6c20088d314d2023441b82cb038228c451981d50f0202441518d571bbe393c73c8e2f09ba108c4ac89630c8625b44b382d3120e36ac30d872d13ee24bc16f8771152a21d2396cc9f0d0636f41cd894d159e23442c08c870ae51c5e5df8a42884710dc4d543a38afa0b64005840111a629a446a8c970d260b2c6ab8ddf1c9e2c6c45088f91b5619ec30d86251cf2324c40588071102168c16f869b0c122d74295895b193e1c8c395839b105625342968c870ae616046af81cb1af62a2434e84a107c20c663f983b71b61047608e83a314860e9c55483a9130e28fc51788a10632234c21143198e2e0c644af88390c491c5e08e83a314860e9c1d48a3f130e28bc58d88a10fd2009c1c5862480cf1abc4c28bd50f0a36c445783b7133e357c6eb8581142e2ff2013ca3d05822aa401380670be301441b445e190be373a1d1c11d11a60e8c0338051019628fc5178809114226942718a3d0a2221f42f8452b946a1a0c3048c9e8747047451f880911f228bc06686ed0a561bd408e88d3019a0e8c2ed88670895176e4c889588897032c126823f09b610dc17d82fd0122261c18c80bb065d0f5e31d8b80863302f401582968277285c2d488ba823b04ec08e8a3c827728fc44387f50c4d047618c8a2f146a28fc06582cb023a09441268247047e04ec1238251064a0f5a09dca3b05da2a7c21e844b1486121c239880d1296189c1ca868b0896290c24b89f9146604ec31d8a3108421fec09f8a41146e1c5c49782de82770b045d98427060a010c09d813f17dd04ee5d984270276176c46f8c1908bf05745c88ad688970a8c43388cd1466017c22f843715ae0bf43ba815d02b628dc4f789170bc2190c22589c30fb517865d988e688bf1a0415189b312b228c432187310896270c4db43d7947e290c2438473113a252a18cc8f9048e094451f83191142252a18cca3f148611cc2438a3d11420b1218bc97b0c0e2042165ca3f111a21bc5758624823b0d8451e811d090e290c51a8681174228fa08ec11d148628fc5d08681146904761288247023a28ec09e832508e504f66108a3e823b28fc08e87e915d621ba08ec251048e307c11c825106c228f416585e1145e28fc066824d048e08fc34583d7023a17845178a3f047e091c126825106c20334065868b07ae223c4408a3d146a1a045ae8745027a23343408a3d058228fc03a880d1296117c44f89ed136e26ec18b87211466293c246898912b10c5e51b8099183904f61e98769052e0f6c3968319062e071a08ec49708e60f6c4a58a35072a28bc08e88bf13f228bc519848d00be2ecc4ac8427086e2dec3e580811832245a08ecb5d0ce628dc09e8493092a1d141e987fd0132047449f8a32983f28fc60f86269843203459341e583ca293260fc80d101211ca60ec21b00e601f41b34769801e28ca3a2c2c1061e28643a247179192057460c8c1c87af0d8451e82c10bc228bc51f80cd049a091c11c86430c7628cc5188a3514ce108438b83d300ea0d2c1ed8769148204fc0ae8a3707ae24bc4fb892909960b7c60ec771122d17861b08a3d04a2091c2f08a43090e28fc239880d1142186a2f8c523090e17c260dc389007e1bda246c4110862102a057ca3d091a0df41b340a7815e029c536459d861e0e2c2ce4a6f960a29ba06ac38901a9167618580430b3a16525f9ca3303b22fca398ca410e6126a62a189a886bb2014643857307320b944c58a350b020d7436b88bb000a078a0abc615040904f609e81569833121c160892907ad305e519828d0c7628c260acc4d14662ec440e8a609827227425f417182e2304a387c9f913da1c3c521473383221ccc51c48b9882e0bb451444d1947218ec268403985361be401c88b8982705cc2a84c11858222b2607c26904bd1fb657b87ed1b052ee66438a35194e15bc64f8a7394e619ea553c6d7154d0c3615d830c85e738dc1cb418983120bcc3e049a193f227b450648c1948623044d04aa78b6622ec51b8003142e0a6a436c8bf1255188e5dc8aa70fbd180630086228f2721b451d4479948627e44fb847903e628da019c2d906aa212c2be8c4b0f2630da008c0c900660042536ca33039e29b40e84c0d8c762eca605c99115ae0e4c51d442b8ac227dc2154c09980e0a145d94c07919e258a602c9071085197651c81f50cba18ca546ca2f0ac2228439385c4942b1edc54681e293d718ec16689eb14650976166863b1466285412e4c0383e61a8e51a8c870d452efe4638bbe980328c40bc8af497ff26445834bfd865a000c3c04bd39462181c4b88ad5050a0c725e5c1fb0ff527c64fc89f1092d2f26483874e94bf28dc64e85b314bd2efe4e185f0812b021404a8620904f28d42a488268b57105c01f85aa871f291421b8b32857f0afc1c7836695ab181c4b8823494ef008441047f39c3a371c3578bd114ed16f66d88dc70d5e261435d8bd30b7901ae03582188bfb26444ac4309897e1f8416e8343061117d64f685f515aa17f23f6caf70fe61fb46c04bb582ba) (ReplayFast.packedGroup 6 0x363c3528437049a08fc51b80ab11862fcc3c08e4f0d02377c05d811d04a239e470e88871b562a2435489851582267c6eb8dbd1b8902ee3128aeb0c4d02d605580190ce628dc3408e79148619f437586f50de2234c08e8e1d049a08fc1d683ab1c5e261c28a87bd09ba28fc6ef8a2f178a2ec46d58931103a22842be875d05b22de40058c970d2620b405a8d570d3628cc6268c150f6214ac1cd894d0c4a186c4838a2b00c2143c28481250bba28ec6b68737176e16d445584631af21e04350815d03ba363c2508a051512250435489850d7602ec61c80a11abe0edc6d88dc71bae267c4578e37072e12746e98dbd1b8102ee303865e816b28fc4468624815700643408a430cfa1bac37a80ab075a0eac4c38a3f145e228404640ab9462234c534408d933224d2034c96f1765006651f8717011a00641ca88a1113a28bc06680cb0a26112a00cca3f023a1c5c0468019017a234c1268247047e08e41ea8a3d01562d740d8870b11a626a42e685d3001218242d383e1147602d407d89970bfe17dc0ae851b14da001405d8a330e2e257c03486f8817728c45e9897113a2272c26940b5926a0b742c18624815728bc06680cb0a26176c0498091130e0f6c05a80bb12b628bc51d8a3300be0f5438b842712e202ac51884db086e2b5c605840f0c4a0e4434581c48127108c578408d8c8628fc32089070c36190c51f8641120e0064469824d047e228444f8a2f012628fc3218641120e2c9c51d8a33114228bc02f839510de18ec5188019017a093411f82390bba2cec1e983370176261c04681c10df2033c533838b0c4d024e51b892f13ee0b7c31380010ee2223c4c384df012201b2037c8a1126901b6211891c8033047451f87171bbe24c42be82d90e1638745ed8019145e2f1c06280cd01962ec42cb82250a2636ac7178e791c9e2de426e8c9700da327c41680930fd2355c06986410c86029403740d38e1628fc00c8a2f018a165c6d589310afa0b640058bc717b62ec45bc8c970d2601b441680930fd2355c34d88d3023a1c5c06680cb0a26176c51d85b51ada1a842508c9f09ba393c1128e791c5e377c70e8a33189a2984341839b129a35e46c78a8917aa36c41db8d5f01a624c45ed80c517622de45198c4d14c21a0c3d880a1187225c460640d3946230dc5f784f706b902964838b268143321c30f4093947e24c42be82d900322f1c5ed8a2f018a2ec45bc8c9700da20b464f811d0e2e032c06684dd0a26393c1128e791c5e1c2c2cb8dab1bbe38741ca8aeb113a21bc6ab844b00df35b451d85b50afa0b640058b79192e1a4c34d86a1094218ec5188c390cf628cc62687b10d060e6c4a68d791b1e2a245ea8db1076e357c643861e80db28fc38b8019145e032c066851311a6093411f892f00ca01b41ca8aeb113a112c16f80010ee221d44c3809108460d4c471896280db28fc3858a330e2e006451780cb019a03142cb8a3d0a26234c128824d047e08e449a86250c8626644ad868b1102223c5ae8af10bb6109c4b382910e4210dc17d8a3b08960acc527840f07220e4c55e40658c82030a00cca3f114200640368608803328fc450811d11a600641eb860712e21c8c39583a50c4a2204447847f13120192036c64101bd019647e89cb149d01460ae824d047e00a44558b7b009f10dc6044019947e22844d48717049a08fc00c80cd0196040c289804f0122261c00080bb05be2b5c26d404f8a26234c211893701be256200cca3f1142006451f88a10fd2355c498857d05b22de464b882d193e19ec341839b129a28cc51887b11872002c349869b189a2c6c6d58a3d023a1c5c6ef88d304a20934123823f04720b0c05a82bb12be01b40ae80910a2a2b4400482251cf2013c2a085ff1592070449a86f90c4a2cac32186d71102223c2da8b5d0b021a7c3918d5f09420f8423f81cb076e2814028894111fd01465448db11c9e1fca027c009114217cc49a86250c8622044478b5d0e4611fc04986b6803300641c586248033257c51880bd147e22843f48a671aae24c42be82d916f2325c4168c9f0cf61a0c1cd894d00161a4c34d8a33163628f408e87170e1609441268247047e08e400c844900ca034c1b7804f0e1615041ee858d0c49013e0e081d5009e014403e821a80cb1c5c58d870b146622843f48a3114ce00646438bc50f6230e46268bdb1762187c0328b1b1b5622843f48d570e2e114c73c8a3114ce28cc6ef870b1c3a07640ea878100a20bd471783ed09ba393c6de8ace80cb07040468a3d0892148c5188a67146e28cc385854107ba05942a8875f01ba085c04e806500de02842e380a500c205442ee8148842f28dc46986db05ea086c21386e1045e08d443b40df8c8624d2049c989140901b64508a3300d21be453681cf03a228ec21b8061164e20ec25f40699636024c034806d08920872034c06f00d2269451e8ba915360db2049c217011f087c2248b168117085c10e806d0df1014658d88a10e1602742e3805100de2992028cb1b147a1c5c02783d30ebe28ec1ee8b270a1e17fc4834019946228dc1b4837100ea0b8c02880d301be037437c8a6f0382150404689c9011611dc049808f092a124c0a88019066a109420e8a4d044e0b5a19ac149014210ea17ac30f00920bd20e2ca3d038a0cd42428be0801327cc395898f00110bd6537875f01ba))) (q (q (ReplayFast.packedGroup 6 0x1a84250867b00cf35b43418573073625346bc8d8f151237140334217917e29a20f8c67d0bf5068e2fa8a42829328f45cc40ff884e105c4b0406d80da28f40d140d38e22085a036c8bf147e034c44e8d6d14760e5407f8a2f1bbe03145d88bc7126215f416c800b0292091c128801913e20cd408e806d193a00a470e824d047e0b2c6ab85b5070a117c0f84385923624740ae876b1066068c5198c4d16f215c46de8dcf1b56017c64b8a6111561a4c6558a6b1c9e1ea41cd869b129a1a846bc84a11b1e1a9c54489851b8a375c4cf8ac11cf2089451a4337927a2ed2069c0ff145e28fc19a824704a200644f88149049a08fc19b8385066e03fc5178335048e094400c89f1049a08fc1cb8a3f01fe28bc519823f049a0cdc21b87731476017c20787710eea1ca43908149048e094400c89f113c204744c48ad718160e44069894b14661ba42398a35104e148c242892f17a50e5e48b815d08450e16211815d122e1dc41208a3481a7202444580d308d626e44408a4e866f03fc5178149048e094400c89f1147e0cd4126823f123624740ae87730ee228cc51d805f176a0cdc37980b4866f090451a40ff866a091c128801913e208fc126814900da28fc45080ff123a1dc43938241146903fe2cf815d086e02f407f84ea866b052451f806d049a08fc19a8a35147e225c44f8b3d113a28ec51989210176223c3ab86d509be1c84003821709220cdc5184335866a28d21acc1370c550cde0ae81dd14d90cd6032893501e202ec44c824080db01b41238251003227c451f8809118e21cc51a42c7945e1c9c2b08b96842f18ec381420591421efa036c24704a2006410b849713e2093411f82050ed6249410988bf00d908161238251003227c40a48029145e1c9c2b08a3f11420814403824114690a9e3858826842f091c1288019092e084c4f881490052093411f88bf042e1afc30b86b9146628fc1638423054e03dc07888070ee22a94593891d142628c451d88e3051a258a163c617145e228416384eb040a08bc05e880b100e0b7c57842c7947622942b087731656301210bc24704a2006445f8a971476125c10989f1029200a4126823f03e227645028771042e28fc15386f30dd21acc519805f1156258447088e50aa1085e51787270ac21b3410b8a3e854f28d4120c92f05be2d7210bca8d114205a458e41f1886e0bf42118061145e13ac4508a3e833722fc4c941498ce628d2014c029146e00641288247034628f44f881f10de228dc0cd86150caa052410b41f1805228dc0f88673146907c60148a370ec227dc30a88bf03e2052448b42398c2a085e49388bf122d068e51f88870175066e08f81050ef628d20a4c83f107a186a06eca5b01b9035600c8251048e27e424b83d51479024e4058b70805300a400c8251048e249c45f877313220f1448e89f9092e0c8451e40498e4e1e3a014c2cb117e00a44f68a3f101221cc51a4029947616d46ab811d005222fc6268355001628cc7178e4f1ada1e943d982a700323874128824d048e08fc11c8a431cf2012401582eb147e377c49880bb16f229a41c58887192e28c461c867b147a36ac34987b11926125c2d18493092a1a6c6de86a10942024c51f80bb110e36ac6ef8e79117e228430d8a35190e262c405880707360b7c4a686091af2327c6c78573151216046af8216812728bc5e380c500be261c0498bb10df6056c159808114da10b4643898b03b22b0c30f839b0f020902024ca3b0b6a355c08e8029117e31341aa800b1ada1e94128819b009228bc5e282b716f2325c3498a351bbe2c6c51e8dab0292182464f882d0d361a8425081a30cf630544b88b75058603520d1ce791aae22fc295839b129a35e46c78a89042e357c2c08c870ae5052651f8a2f0c860522024c19b023a00a46b68a3b00320944123823f018a068c51a8dbd117e31341aa800b17620e645bc8c970d26377c519805f1cf216d46ab8e4f054e38741638a3f16360d5c1ac888707b217a457c804916890b1e6d58a69146219ec5148c930f02168c34d86a109421a9c4c28ac1133e375c6e28a891b1e35e44a6898b0735068e51f8a3d110e02ea0d0ca3f0175066e51d811d005222fc493801904a20934123823f084e066c213811d117e249c00c8251146a181447e8bcf12bd066e51780cd012628f429b86051469024e45f8a33084e290c4938a350c0a23f45e783db0df6056c53680930342068a014ca3b00320474128824d048e08fc19a82ed182e102c20c8417173228c40cd8a3d0e22180c51986110cca103c0e7805f0052056c45f8a2f11fa148c47c8a4307b611ca158c2b1058d0cd62188a3286332e0c4c3430d8e6e281217ac299179108d66e683771b9d08be030815d1155089e5f08a66842f393c2ed831883db10d41c241cb946225c42788b8c838b0b7c2ed41c197da26fc52681ed05cd054619d830c82932284320893481bb109c5f1830681a725b4389888f137a183200cc0191469033e52186911741006600c8a32817b018421b82fc816b256421b82fc815723fc56488fa803302d400c86f511a6256400c80b50dea234c055897112b502ae05587b1147e313461c884b18aa2bec00c8673193e24c433d8683016a31341aa800b1096315457d8c970d260064339882d0dea2ecc4b78d570d3626446b68a3b0b6a1a841cd894d1af2) (ReplayFast.packedGroup 6 0x28cc3fc8ba08bc3002c2f086928be730dc0bc8a328bc3321c64a402f805e0a6a2aec6d7097505de0bb815b03a10f461e8855c8bbf28fc44680ba8b5b025414d45a985f610dc51981c9150e108a2c1ca3304fe05745f3458187ce15aa0a9c35902a515ae188839511250a2e219840e83db0a2c1c981ec8abb2d8c424454f858224022a3ca2f00be123a29ec72117b914de4b48b130b5215c2198c4370661053e0a78736822728bc062827d02250106020803f0c1d0ede54e8a42847f19cc382823e86b30d6425f410b8f6228ca025c3b70cda2bda017c02f0096042a295caf715162944305452986e60a6a28fc2e30a8e27f45b7451988d604c42e3450d852e00d45d640cf912e033a26fc8bf0a79134e4fb884e89832484155443386f20dcc4df41cf9466074421981ce89230bb40c8848c88e7017c231446b8f921662234c0830a25117e4fc89ed092d116e5ed8bd912d2177c2604453823e20a2225ca3300be22aa212ca350e32153a1f0c46908a2228a0f7c1ef16990e96518897105cd0dbe1c58a628203040417e4333947e22843f4432f9ada28ec2da86a085e70f8450240d1886e264417d84cd065e28cc19980d10df10ace21b840e850738bc35d82f2843701d413384470435099e03e807306dd09165d58afe811b28cc0bc808c846f11dc5558440838b03c407581c4814f28c40538b60846702345194029805228c20b1c1630e6d080e3b88a1284032ca43c041ff8bc237320fcca3b024a304a0fbc773112106e613384ad084a0aca0afc69d0d3e29446bc403180622f1415b88d50cf60a0a018c031178e0adc46a867b050500c60fa803105b60a0c103867b07322ec40af8a3b037209141d241b985b60a0c33d8031146a081c385815f147628fc4ca88a507322ec43938a3103ea2bf44c882330cae00fc53181b9111e16342a085190c9d057e51f8a3505b60a0c33d8399176200c41038727146207d457e815f0e4e0004120415f84020bbc11b403188d628d416d844b0dae28dc51882db0cf6057c0fa81f3146a28cc1cc8bb108b628e4229803103fe000451f89df13520b7a0afca3f1476057c0308991174d057e51d81f5146228dc0f981f903ee28d4519845b19922b6c64382db1922080c225828702be07440ec813b0a1a117a235c2db0505117e21b8ba688b705fc4ef43c987320f221d2c3a50b22298a229c1f703f210f2225ca37193e07cc6438cc91691110e21b82fb081d081e51c8ccb18062b6a100c2db03ff161459c870d0d45058662a8afa82bf0bf46648adb0406071c17e820702be07fc0b08200840728dc64f820319662422141ca35190e262c56d8a5f03e6332213cc283049209e4527443b8e521b5221ac1f3102d10761ae8d5e87c32934494844287af26444b243c5922e2bcc48a43a594721c9c31e43a38a4e2b521cbc89d0eda210a0d6c605035a1b7c36c882b11f90e164468d56866b1d8c3a68a128633221c4fa42ff911e02ea165c43d11661c02126ccab1981091e51f80ba80a325bc028423f8e421c0a10bc513051907c64ee8a14837728c40ec803d0a510686063851507de053615a874a829327bc2b5413791a6057448b40ff82621cda06ec73706a5028e4b880a281ab053451740cf9102138a059c2ed15e102360ac81d514d901b649289270a3d019e51785570b8a05ac422405197c6109c06e4029807a07640dd4019947e014437a8019044a28d200cc23f048e0934128811d003200a40368a3302920b2c51f8931011a2c9c6b68a3b0b6a15f416c800b00a22de464b86931aae20b434d86a1193e18ec33d8683073625346bc8d8f0d4a305c7278ddf09ba38bc51b8e1d1cf2321c6de8067019e36aa028c2cb047e091c1268251023a0064014806d1466052451f8931011a2c9c51d85b51ada15f416c800b1aae377c26e8e2f193e28dc70e80511c9e2de464b882d0d261a6c35080b31cf236f406a88bf14d1035633d8683190e0e6c4a68d791b1e1a940338dab019f221c0d040b3847e091c1268251023a0064014806d146605241658931011a22fc4f68873146901461268251003208fc123811d005201b45198149059628fc498808d164e28ec176843108162e6451b805101d603dc06780ff019a017c5c18319038e118c1ed82b5059202cc45080d5012502ce0f8839510e2122419e82ff17c20264291810908b602cc09b41f1847e091c1268251023a0064014806d146605241658931011a186a07fc0f701d628bc2ae8a3514161dda028c23f048e0934128811d003200a40368a3302920b2c51f8931011a2c9c51d8a3700a203ec0788001126a0c642d64051823a28cc00c82cb04a208fc123824d005201b40a48931011a2c9c51d828d146a047451889710e2208fc123824d04a20064014806d146605241658931011a2c9c51d88bf146e23044cc860714160a6438182a3119601441ed85f9179e03fa09bc40d092d03564f680d481ff15245e9408d9aae28fc45f8e2f146e20244058807101a2bac3fa8e79092e11cc16f8dbd190e36ac4fc8523011a085c51d8bff13220cac4ac80ff174e057405d878300c207441c5813705fa17740ec829d07fa0d141528334811b28d438582df146202340f88bd2866b1f9c14d42178afa0b640058c950d260b7c6ef88bf09ba327c51b8e1d0b6a0a3472785db1ada085c46a882d0d36)) (q (ReplayFast.packedGroup 6 0x1c2c2058437117e1dcc1eb835902da219c51b88e515421ba423841e59b9a373c100837f06ee0792108ca3d0582121c3fd807504211f3651e82c10ff628645fc8075121d1e2e571878a8cc72b8c264463586f6078a2e1ca310c6a170a0ffc66303fd1e9e3d38b2e82db220444787210e521d5c3e6414f829e05b2099c13310091c3e3b989ff13b21c3c51b48678e16217c51b8bcf1542059422f8b2e90bf0a9c06e4131826a04c430c42f9947e1fd417c484f978e16ec5e24849807e2c1241fca310c0e10fa41ecab9079520ee4c88aa4851f0494147465d8c161972413cc870ef2209a3c7c6bb0f1d20de64f8ca7146e2b2c1cd813b1053321c2b248278e1a04ec50045bd9b5616f23e6c35300c210dc3e6898d16f627a448b4817932224da408c03f008628823d4c98514221aec5a887a8851f04c414748058262166a1a7c17f069d1fee51e82c1090e0dc21a7c17913bd0a3e147834e8ff323144cb47f782fa118a3f3c54305ad0da651e82c1090e0da2274c27f0146181c4b884370cbe13a42074799813a28bc4a9879915751f6e665801919911f265e382b7190e32446538a35145e0d7459a8b13158d10765e38d5716a2197422d841c823b047455640ad83e602b203bc07711591efe2908a1f1aae2adc53b835a8f7b2adc50b86d7140500be42d802e8f6716d45a847a99b8a1e3e45887e28f17329c386475f945e28dc04c875e8e830fd418340f781e203dc18382c30e8221d23c2ccc9146628c43d882db15c62ee438643e987d228da3b6c80d147d0dae1b8888906d60b8c1c5870b0b2501e64c88ba680d701e403547698c82256a3b1c3950c3501de345862680af076402b80768ec3006424d46039abe180a153c2a7146912361d0848c8ebf275c4c04751895a303a3a7c3c90aca287c6b58a3b156e116c1ad474d91521efa3a5ca1f02760c0a2bfcd610afd094e13f872704a51d1651d83248dd71bac51d461d8d161872398c98f135d065e0cb8a328e5b28b42da8a3a8e572d94395863083e307c42b2465d96a21974395ca511ae91c4e0088296857b0cec15e830a8ccb181c4e8897911e9180639b829d0cca1802325c64d16f6192a1ccc399150a31341e44101820228ca386cc87146a28042ff85b3193e1592108c4330df1082e105821103a111de29189c308ed05b64fc86e902da21120a7c14f0dd11bae44e81528dd327e448e46e1892612543fe46df9b8a1abc4c28bd11b822f544cf8e3f1c821b1449c849d17fa374a36eca3300be0a040e346db945e2f1440e851c8db32bec3f582b68d8b0f0c36246cd8aca1fac29046bf886e10c44b0444b94660a0422546a5947629f2351c2c311e91a7e51189570c791a762be882c8d230f242b241f7901607da347ca3f113a202c30d4683946a15344ea8aa2856f0adc5428c4d16a5042e1d88ae3021630da0dec68f037909162b9857d0d260934122467b8ae615f4349882d048919b6462873085a317cc168465d9b222a2232bcd91166118c66c886a48c3f363c598415f92a2057a305c9511af518164a6815e8c0725346bd439b997e0e6a2ffccbf15b50d561aa8c9680170d5400542d985b232522bec2d9192d15ce16c800a8adf20142b74521900a15ca1d8c80519250e661cc8520866b0e642be42b7856e1482120ca3f16f9072e19a829881d703ac0e540b98ce6090201cc179007102861d880a0816f02e405b41ef801a07ba053c0a714651236176848c857f0afc51e45fb8762187a0a4c5130291033e0678a3e88e711cc51942ff85fe28fa252c99109490c6618c8a3e872f201c1cb4435886a28e22fccc1314750ea61d48bca88f327b423c438783e61972008c2ef002108de11b8a4283730e1c0dc40939142024a2fac0bb147d17863fb8750801f062c0074453820a114a296c8a1120e21ea199c8070e9d0b9637c84cc836f0b6c6268355036e0b942f0867a860331341aa82db066633241808aff036e29cc17241bd8d2606f2122caff060106f61228300836f325c4164033836e1a6c0198c3910960b646438c9505b62eaa0dbc0331872212c16c800b0d26321c64a4033806631341aa40338066002c6438c950d26117434d8bab1996332451a85f5148631345bc863b056e2f145e38a3f049a178464f8cab198232cc65a852d02761b7457d8c55109630dc0de8a630c6206ac4c8888112b225743c581b70e56282c5ae45f58bea2f1c47c45f5856e2de22f9c2b70af9178615b8609178d0b9664b8c930b4506ae28784e0806700cc664845d0bc231341aa4033835600cc42582d9001628d46438c950d261a6c5d585f305c9093651b8c9d0b6609322f9c2db056e2f1c52b8a37193e32ac660813b15f6313462a413b8dae2fec4ee813a835700cc42582d91996178422e4033947606ac01982ed187225c4606403399961174019800b0d26321c64a403385b200cc2be8a43056e23e45e345e180161a4c6438c948667002c64b8692835706ac2be82d90016321c64a86930d362de45d541499486234c0a441ab8bea17840d58c4d06a906ae15b8bc7187218ec51d85f3001628d46438609192a28dc64f869319561a6c6608b03186e0adc5e28a3704fa2f1c01f8c391466017c5a58333147a22dc0d583eb081d178601985e08bef228449a45e19996178422e45f5946a290c51f85f3056e2f140628c3704ca) (ReplayFast.packedGroup 6 0x1e045d88dd7133e0f3c362849d1ba637046d887bb0f0a028412884ad09662f6c5ec881d006e1f04517828f07b604a4095836b06f2251a1dfc8bf02da29a21d1c9ad0a210e6e35387a880ff01fc51f41ff993e329c414839a833b07fc196407f80fe06740978641120e2c9a0cec16d00fe2644578411d93861f5a03fcd6d147616d4626800b109e17cc62a86d906aa1a4c6ab807f02da24bc048811d049a1a6c3508c9d069e1ec42d98e4f00c222fc1128a691cf230e45a98ae3194e2b2c5088b65074624bc03289f7117e1ca4030819d025e0b7c3b8820311e223b44b184370b060f120cec70b15e22ecc4c4896d11e623bc2a8819d0be90e8e1d186f305be33244828b571b561eec3d98db11bbe1fca1d1c9f7117e1ca4390827f15e22ecc05a898912da05742fa8881087602f2173c9f708fe1dc448e8261878a05742d4419f872a24d20cec8810da9047639487210d721acc35e80bd917e17d417f88810eae28141e28989105e1a5c52740918e1628c431d89990a4e29a203fc16d017a01fc04888d3038a205c4838b2681ff0b042438074812309fc07f8a3700c20d3c2ee80bd00fe234c626800b109e17cc62a86d906aa1a4c6ab869d0d3605b4727870b147635b42da86a11c5e13741128e79023a30e45a9819d0eda0d341a582f91b561284048827f00c20b0421085050dda10f42a787010c920e2c45983d315060e5459d828f0b29024670e80910de633243c28aff0f762c943d9826081230d3c46989df0032143404880b4833b05b4727806104fe03fc51b8a3b1c5e13741128e790e1602f403f88d3069e04744278c4d0be6315436c8c3916a6067437987850f7635b400583550d26355c34e869b0b6a1a846648aff164a357c395861f025e19044838dbd1b8a1abc0cf8e1d04c3377c17c85bc833f018413f8a37017a03fc1a782251cf217740b68e4f1b7a0b0417c80771b561e046d88dd71b82374c1e683cf139a377c24e419d993e03fc3d8884f189a17cc62a86d900c21c2c13f8a37017a01fc469834f1476047461c8b5315c6329c1128e7909ba35b400583550d26355c34e869b0b6a1a842ee816d1c9e321c2b2839b14220b9c07f89df146e1c2c550834f04fe006412f8261017a06e4030807f11a6047411285dd0582121c21082f9077e283436584950926251c1c183f90ff5047631d8aad12e22a8400c86bf04be069c20740ff817a01fc469816d146229a205eca3d05f101fe0b6807f117e071440b8907164d01fe626800b109e17cc62a86d906aa1a4c6ab869d0d3628dc0b68e4f04fe1c2c0308a3b1ada16d435080ff069a0d2c6ef819d01fe0d2c1a68a3b146e01fc2828297087a1c041c585f480ff28dc0b6827f0e1628c431d811d155a2a842458835117e010c0518bad017a01fc37d419d9c3a0e8c1a78e2f117e13741128e79033a2ab40518019017a056c286419d98720be45a98dab094206743798cc90f0a2bfc59287b3033d06761a7870b13be2a8400c84e70a1a1bec03f819d03a10e8e0b6827f0e1628c431d8aad1542122c00c883500862eb437d807f117e02f4051419f8f7616f207fcd6d189a002c42785f318aa1b641aa86931aae1a7434d8a3b0b6a1a8464f8a3702da393c13f870b179e0fec0cf87b1069e08cc26e82251cf2321c6488ca7074622fc030863b12e2181c27488fd02ca03fa1d1cc3916a615941cd8a1105cf38bc70e8a3b0b6a36f46ef82f91b5612845a88dc50b7a1abc3dd8985166a2b043d2899f17fa375a0cfcbcf0e1628c431d89710c0e14944cc82e708e20f7421281650a86067c1d1829c88e3089432c43fb946e121c11286588567069c15943f980ea14a2043ca3d0712021c1b443d7964a1eca1a1cdcd06fe373a193ca0102761c32169cc9f104e28da155cd5f0cb905b613f806102da101c1fd8409096e12ac2588b7b081e071c51f89df025e18ec32089551292253c169890714620bfc51e8b270c36075c0ee81db147621c43fe8343067a0f4c157848106fa0aac249822d05e50aae51b872107f22484155429396f6244a0b6c73302da28fa0cdc99f1b6222bc6e08841050505b60b68a3b091a3874030843116f60bb42da8d6d173236ac6ab8dbd189a213c2f98c550db20d5413f8ddf0336234c1d583ad1c5e13741128e79064e04bc379863b0c82253c4838cc9060228c461c82ff140a033c30d86a10f622d4c4928921124e248c1ca85b9052612845718571149e1224517885b0b461c8445a8aff193e2ec450880a10af22d446e287ee864f066c1d683ab07da234c13f806102da28ec21881c716f60bb42318b99147a1c2c4ef88cb00320f5c286832703fa097c2fa81a50716140404a8085145e18843938097146d0f5e5188525091626644b880430f5e22dc5d683d305420a941dbc1cb0539066e030816d147610c45bd82ed173228f413f870b051a102c60b8a310a4a122c4cc89df1196181c0218019133a066c3938935072a2e220cdca370bc62a8445f83db08be2f3c0cd879b0e7905b64bf8a31082e227413f806117ae2c9c312880707160b7c4ef8019031205b4469840107ee0eac5bd840f038e16143368a970656097c49a89f9034a143c25485d682db01844bf8a3117ae2c9c40382df13be00640c48325113a189420b8b99147a04f4146816d07fa0bc45bd83b7117e27920b6c89d027a))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc12f8a3f04760bb4385873f0c76181c4b881a70cfe204c2e1860f126a200c0218395114221c41c58151005d0216518828d0312069428983db17d20f4c04280970c4101fe51f80eb01ae01fa075ca430d022e8206bc991025502de57181fe80ff00dc51f806101a604cc01b823b05ae28ec2da8d6d1aae018451e8dab01d605a473c80b71c3a01fc0b480b7117e137470e8a3b01d639e46d58a3d006e28fc11d82d71b7a16d46b68e4f1bbe355c7178a69189a30e416d800b109615f434980d7114224d4078812f0a1202e41ce8959036e327c0bc84370d362fcc3508201158e128435389850d761f8c7238e37115e267c6eb8dc516a228445658ca7190e3242099ca370ce627dc58c80b914aa1d2400c8803119e1dc44038a3105fe186c4408205058e0e5444f82810f321cec36782e681a728fc44387f50c4d01fe3d88dbd147e393c6ef867f0a8624bc405875b16ba034c37e8bc700fe30e416d85f3189a15f434e857316a61a4c34d8ae30d4207fc2508a110d4e2d444c28dc50265035e45f8a3f006e08ec626800b14d230e442582db0afa1a4c2fa888105fe13743d8870b05ae36f47278ddf1c5e01845178bc716a62b8c2d1869b0d42128406b812f02fe0b7c03f8935033e1a9c44f8985026637145a88a1115fe07fc66487db05ce1d844f186cf0bce2e7410540d78f6236f47278ddf16ba0e744ac867302f2023421b81ff0aea1e041cd40b7947a00dc11d82d71476018428280b70e160d341a583db087a2d0414f87010f820e2c00c8803052102de51e82c1090e10842828a3b147e00dc385806101ae0a8433f8543101610f431e80d30dfa26a43bb8c1b00320234147809d0f8214342c9836b02221bb437f838b00f602da06bc8bf147a0b042438a3b01d600dc51f823b0e1601842fa838b182201d43fd81af033604bc0bf82df120e177410183d3053623c406b8c070ec60cc20cdca3d073a066c4ac41af917e28fc03081af051604bc0bf82df072a22842ee8203145e0a6c47880d715ae301a16bca3f04f60a1c1ce8a2f025e17da148ca0b0c79066e0bc81b9096610dc0cd428b80c224d409781ae847719f43208b5c835f121c32c839d1542136c0bc81b9011a283421b829b092a0a2a0b4ca310c762ecc4b840eb947e1a0411240378bbe00dc0d78320806f0b5c0d78dbd047600dc37886811cf2290c33986ef0cfa213c13f870b00c228fc6ef889d0bea252c30d838b120e0a7c092877f01d605a41788407132210041fe85830e1d05a651b817d0bba1ec42f98c4d18aa1b64148816881d700dc385867d147e06bc44e861b120e201c518860701d508460be87731b9e0804196883103b2249c41184130c5d066e108840e82d3387426e8d6b0be6332433d869d15fe355c3028dab094231344bf8783187214bc5a987810d4e26143c28d5f0cba35d46e281691bae066a16bc23b035e1f443e980370dde19f43858061147e17d430d838b120e142c51e82f9086209fc4cc87f70b061be415288bf06190a261448aae852328f424387cc835f2e6451d85b51aae00dc3788cc9109e17cc6268c550db219cc34e8aff1ada28446d58b510cf618145b28dbd1b8a1abc51e84dd04fe018411d8a370862178c17686811cf2290c64f86ef0cfa377c2fa838b035e05f420b87f7176e08cc57c87810df208ac6eb899f079e0b5c70e88af050612746e98dc11b621eec5008ca7190e32420d7c70b146214944cc8607154a24d41d282910b7206ba17cc2ed15f20544021877e85af28f454783db01fd09466538326847708ec01b86ef13222bc2045ca37052e2d040ad808b03a108ee45f823b147600dc2ef85b51ada1bc4664884f0be6313462a86d90ce61a7457f8d57142228fc2fa88871b562d4451e867b065e2d941c58ddf1c5e393c3408e79146e1bbc13f806112b210dc0808159161a137461c8b530f0a1eec6d88dc717a22f54357899f1c3a0f3c3628c11093a1e046e98dbd1b8108ee01b86ef176628c44b841af835e0d420b9c563053905b657b8656806f177c01b40bd911a14b2048ca43090e2c8a026c0190c6500de01b8ba1147d00de51f816d006e24bc048834f04fe018445f85f505fe220402680b502ba28fc2fa888105fe27dc394872115e2262436a80bc809b22fc3938a2f0e521c8413f82e705bd01160268044806f00dc0b68991025505a664f8d570fda321c2b2413382fe137403f8e2f0f1d04ae51f8b2717ae201c5b3407f8bba22fc6e68dcf07022ff43c0837b0df2249c1c7896b03a100de51d85b51ada3134005884f0be6315436c83550d26355c34e869b0d420efc51887b118722d4c57181ff14222d94030827f146e38bc26e80371c3a01fc0b68e4f1b7a28fc6ef82f9044a0d3c6d58e790bba2d4436f8dc51b621abc3dd89850f0a1aec379823b0fc6391c71b88af133e375c3c08b3307d600a201bc06104fe28dc51d807f077e28c428288bf02da393c3858a3f1bbe0be4112834f147a39e42ee82c1090e00dc54f82ef087a17d41ed80870716144407f8c1114a60b8c14d884905ae04cc00281b10b4e05a41a8829d0e6e0a440b98a04806f28ec2da8d6d1aae213c2f98c4d18aa1b6434e8a310f6230e45a98ae303fe28446d58b5100160d54349869b0d422d946de8dc50d5e28f424382c104fe28dc03085dd1c5e14142108a291836) (q (ReplayFast.packedGroup 6 0x2e2099c70b145e035451f812b148601040be802f041628bc45086330cfa091c49a858f05b9049606f8a36817328fc517812b1486107406a88a1082e00fc0be82ed0862090438a8a3d07120a840a88be9067a252c17884cd00c202e413686e10ffa120422040d5947e22843208643120e186a05cca3f083a28bc00488a105da22fc3848b990c7625c405c8aad147a1c8c33e886b048e2a9449a82c3131213bc0ca4041883a0bb42188a3f14621c243038b99147a0e2406a805f026604944fb89710c760104308815110b20844152825f050e05241f981550a0105263648b99147a04ac521814903190846518870912e2181c31d8141117e27dc339805f08622ab414083371736264c14e41258d9228c45cc8a3d0712181c38482ed0256290c51b814912e218ec020861102a22164092818d917e04ac5218a310e12181c4b8863b0c220a1c02f8b99147a10c45c181c7099a0f6c0f58bcf05360a94108412585da28f41c48151146e020c143805f0d9210c45c181c7099a0f6c14b81eb056a0492099ca310e1206440998673155904ce06a841d14622e6451e8a3f0256290c16683890c0e1c241768a3701062db415a897100821d02092ca37147a0e2414d83870132086a06aca3f145e228406a802f09d5035651b818d147e28bc450841d14622e6451e83890c0e1c24176812b148622fc4b8863b0916002402086110282216406a84b707e6131455684ff0e4619f4161824712ca24d413781250329035620e8a31173228f417686070e1225c431d804110b228bc0048a3f0256290c441848b117e22841c48431005e092c13d801902661d444ce826301aa0bb41d683ed07b613fc45b82c30dc211dc49540d5892e102c370840d0d620aa4161866501a9092e51f812b148600bc1768a31173228f40a8870912e2181c31d81410c2228bc00488bf114210c405c8aad04fe1c8c33e867f048e259449a826f129603c40ca82c3060e1ac41f6833d179e2d6c5e9840d054a079c54c4195945e181c33286b70156092c1498736831b28fc51788a1083a28c45cc8a3d07121c2409582cd032217b4319861b0cfa241c2048b99146e065451e8a43031a0f6c1668607005e283c16e897108060fd45e786a309fd107651f8a3b005e01e2209c7b70f7d101e22f80928527155c2e3414b829618620e8c9f70ce61c2c4ef8afd047624bc40f894f05be10c402f87710525014e02981d087f714f451b423b947600bc03c40df947e228439386090476037a0a1ca3108420af40a143f9989a2c541818cb3196a009455b86e50e5907b624a81ec87df146c537430d879a1f220c4c0590311094631c88d68287050c14d41f183e2287a0bac43102fa05d40ad81d2829b020c1c483ef029a0a5a0b7c33518aa0c3428e816f04a10f7e4ea83df0e6e1d0a1f5c7550a690fa622d830287bb0f34563422384460f4a17cc7b713ba0be21e6cbdb0bca2f621dfc67d0c82277a1cdcd6b14762c941a8438b966610dc4ac40d581560354391847e86db0f4c02b829a809735846ba804a86d71684525435d86ba0282012ccb508a632ca011c0250046280a08fc11b023e1cb200ec01b003a280a1aec9dd06b90d465a885a105550cc652186810e2d0c762198764861b2ddc1cc42f98a96078a178ca3d137e121437c808906fa0db20bdc5530a7e14ea016c17b00590b963e18af085af26244b384c0858f2cb451d42178d92085a150c03f07120b0460d8a9f14a50a460be840107ee16ac172428f899e1fea145c16f194d0a0e4c88a7a84bf28dc33985590da6192a109c49308f907de4fb855f03ed083610682130201001e38287210d9e001a108ca310c7625c43038ad50639082e13d8265003207cc12f420589921c320ffc6dd0b5906be2958db0833f01840ae8822805f177c017419b82ba04020cbc1dd099905d604189c0826707cc0994173993e1e2a0b8c773132224740ba832a82df0ec43f58ae282d32f1415b8a2f103a276c0b2c5f30d3a02dc3d88a31186e0ec441b40d38a0a123c14b40958ef605ca03fc17102ca0a72017c02f147e290c3408ba0805f034c51f807f005e28dc04a889d02d204bc4a789ff02de24d20b4c02f146e19cc01b8b5c82931b2423440eb82ca03aa099c27b0032097a017ca3f005e04cc405880705bd04ce593809482571a04112402f805e00dc1ce40d782ba0fa205cc63b073900be00c81f304f601fc25b8191012a28fc6de8dab147a377c6ab803700c208ec09e8325164e2f5c5078e79100e241c41d84dd1c3a0b7c05c850f0a1628c461c82db036e327c626802f04222f1c3d886e30bba0d540058d6b16a62ec46438693016e159434d860514221f24250841d1abe1a9c6e28d75130a375c4cf88af050612746e98dc11b622bdc2958a0308b6157204ac037012a035c55d8a3681d71cdc39e40d7812a01fc51d82ed147610c451f80370e16018411d8abb0c7a0e7416b81f50cfe04bc0cb8955129e0b7c17e89350ee205741ca88a11226122451789f900d629c204ac07f147612dc00c82ed147a00dc030823b012a00dc03f8a3b00c200ba04aca370ce629545ae8a31025e253c60b818907560eb40a483db0b0a22fc0c88a3f126a15541ca8281012a1e4a042cbc3053500be00c84b703e6064413d825f05da10c423181c70bc60214218827b0322071c2318019096e) (ReplayFast.packedGroup 6 0x1c7c6438c9116ae057c25081bf1bbe35b408a80a9117e28c44b8860706360afa054c7bb1b6238bc137409f800e28bc26c8a3112e228e40c98bb2811322fc0038a2f09b228dc5188971147e28e414080c5147626442528a590c7e10a438f8a3b132228c407188bf12e2181c4fb80790ee6227448381310f4d021e0038a2f147203140728a1b072a126a002c007145e13640448a31147e00145698a39018a0a042148a3b00be20240434089800e28bc26c8a31000a28e4466819312e2256a043c0e501be186a041c37306f22932002c005000e28e4168800d145e28f416984d9146203141408429094e12cc04183db02b6108c4d988be810728bc51e8083001a017c1608389090e0a0406287fb08ea016c073831109460e4410787a3085a0bf2002c007147228bc14080c505a610a4134827705a238bc006805f147a0e242438a3f09b228dc4fb8087101a0d2c1a68ddf0b0a0a446de88dd0966036c0448dab000e332c5e38c37056e17cc2be8a39190e2eac57f81bd19222d5c0af84a11ada2c943d9820b145e017c51b89f7018a0a040028269147a28c404f800714721c7c517805f05020afa04fc7bb1b623704108899f079e393c26e88bf0d7626cc0ff843705c2103c0e8857b1c8e2c0442081e50f02106c07081e8810f28f41608389090e28bc06287fb010e03fc23a805b01ce0c4425183930152027a044ca3d05820e2404442bf946225d45d9863f146e27dc071860706661a3417a8ab5086e108c2af840f02ba00b458f40db945e1dcc28b856b01b60afc1f340a9893202a424f42d3800e28bc26c8a31147225c40c98bb285a328fc51d889d05a2203430d42d1800e28bc26c8a3114720a04062829305a228ec4c8819309bd0b46076842884831eec1204005945e00143b58580859b1dcc3a642c58fd60582154c1d105c109066d8826e83cb07940018240852b07441d7426f841637044c2821104dd0a4e51e838906d10a46007871281b30adc3f580d884df1aec4cf8acc84db21a417c42638ace074212fc1ff133e0ebc3f881d0842b388c10a424b9ad628ec35085a10c0909066e68dcf0f020dfc1bb8b7e847719c4722421b87861b0210bc8af0d8108564578e388423371c6ec420b9b8a1aaa101c5730d25002e005869283ff39e436341ef9cf212ba0e8ce790cdd073646482e6836f032c0ff408b811628ca075c0eb146906764a38a32832f2edc1c541958cfa19b20c6c8d315b90606101829882ff1a7c51c4031899a00c201cc039146105de0bb8a3281ff03fc51e411d8cf204720bac2d3146902b60568a36829b282451c4149819607ba099c3bf1471049607b856e802306041d4400d801a004208ac3d7073503de1cc83b081e70be45b540ef86b2085414e40df872a0c4206cc2d115f502fe05f8a3c819f22fc4b3898912c5030625086a8817f0bc4242831c81730cb4330819c80f301e451d40af84fe09ec1ce40078bbe001a044c3d30ffa02240574041920e1df414c4031839a103c0ae827f0fbd00b651884fb08a9001e0038a37147e00c43208643017200b40208a3f114224d2020ca2f050e017c59f867f062a027444a8395058900b60188643147e190401688a1126900b602080310c7628c40bf80b9000e28dc5178287046628f41988083005a017c51f86410c8622fc1c4803f120e186c2fa8395112a027404c858d07a614ec08a82df0536000415d829700a2056c2d48962817300c43218a3f0c82241c5938a3a806331340038a37147e01041988e4f1aae00cc6ef8af11c5e137409588bf1766264473c8b0d084e2f8c51d8d6d146230e416d81b70b6a1ec43508031008222fc5868a3115e226445d98437000e28dc198828705f616a40ad8159147600b41438be3147e17d43458051017228f41628b8f1142225406c80be806328bc5e288a116a6252c16285f5016e28f46d5868b14220a842508b5100a238745ea82bb1b621eec0b980310f0a1f6c132817904f6082c04687510966300401c82f1011204b407940bf813202fa05cc08310b9001e05c8673147e0104060817f0c82190c48388bf01de28f41c4823b125e037c06782df126a28bc17f85f504060e5444f80f700be161c161828100320144173879912c60a5400383fb086e065a07bc8bf147e277c4978b1912760b7c13f87290bea0bfc44082e6818302e433980410e1600bc5ae834f047e2d1c3948a3f125e0bfc2fa858f1102163416e852712b6259c43c882b0daa15044e586ac817f0f9c1b640b9808228c445f8a6880831c2c51f812b1486107402080bf146e019433980b9117e04940998a3f0c86241c4a78a3713ee017c3648417007e05f41768431071221ac07b82b505be03042af863d0c36192c3e58538826703bc51e4125947e04ac521841d008202fc51b86730172017c20b817d05da10c459b804d024a1b240be82ed10d60ad406081d0824b28f41908339171e2e8c4e740ef81de2cfa060c4b716a902fe20e80b9147e04ac5218041018212c425580bf147a2e6205fc28700be1b2401f82ed08620e24435815117d2053415a833f067a056c0ba8b8b137e02241be80be8183010405c8a3f0256290c20e8217010628f41dc8a3f017204ac5218041083a085c0418a3d0fea0304146854715da017c1488628817328bc0928a3f0256290c0208133096212ac55584b70e16))) (q (q (ReplayFast.packedGroup 6 0x23e440588070f1230e416d80a7189a2d4c2be8ae30b462bfc019842710f201440148af50a820aec15a80bf05360cf41ba812d116e1d941cf858d0b22148c22383231206022a019cdab0066181425085b51bbe393c5d98963037e0e3c6b6878114221a9c5a889850f2e267c10b81ff05c207442bd8e471c5e289a01cca3f000a22843f4400d81d6019c51e80a9000e28e40068039096e0a340ab80c70a2500e60038a39000a02a451e8a3f00ce13640bc8265146e031407a803f010e027c2598389037222fc45085f50c36202c3c480e7084e21e4028885115ea150415d80bf00720dd43b2858d0b22148c48140e7800e332c03387b109b22f142f98005189a058451f8a37018a03ac45f88a10c36202c3c48c3916a62b8c5ab8e4f1bbe36ac122857d049a2bfc6ab86050942047426e8e1d1b7a06fc71780e6813f28dc2b088a1000e237413f85c50b0e091a043cdab000e332c03384d9178a17cc3d88c4d02c209142be824d15fe355c30284a1147228f451f80eb146e047470e8dbd1526081c0ab82ab010e082c04f8ddf130903d651f800511421fa2076ce470acd03ae0338005015228f451f82a111421fa2073cd5705560902033c0071472019c0f98819146222fc00280e701ea03ec3c440e7947228fc0f988191142039c078893481cf22fc51f88a10f12202c30d4067800e28e451f8005146228dc0628067096e22fc4978788818b201c2154067800a02a40038a39147a28fc45080ed146228dc07380c7018a00344fb8561117e25c408e808701d6019c0038a390fb9019e46e862304fe185408980671016201c5cf40eb890e1ce2043c9710c0e22fc00280a9000e28e451e8a3f146e038c12380e7018e00344fb856103ea07ec1218585034210f400082b5010e0a145b9878912ca1afc0a585130816263c4c487250592211c124827911fa03ac38d847e81db28c40028007147228fc45f8971028a25c430388bf000e28e4054800d146e038c4fb80050ac228f451f81f503f607f42c282d5087a0f6c00082b5010e0a145b987890fba03b435f85130816052c16489a7108e1c7c26780eb0a4622220a2c1450fb9068651e8a3701c627dc2b08a3f03ea07ec0fe858505aa0f6c00080ec833306440c98bb2813f001c51c8ddf01520a8426e8e1d0712099421a8a3713ee00142b081791b7a07d40fd823d05aa0684727809e82af22fc1c48007147202a40068265086a28dc002856102f2136451f88a10b12269c12a81f5056a01443ea814a80cf1f54488890b108e019c22680aa829728dc4fb856104122c3c39b876b01560884423409f814e38bc04f40e7800a28dc2b080071472031c53c80c5147e22843b6834b01ce20d413f8b0a81db28f415c843d01da021c142409381ca172a043c0870126147c22882c8828b25c451b80e30ac222840038a3904b2237412982810226202c4038907050a16fc13540ed85d628f415a8001071215843fd8293074e0b8c164808701da211a089ca370ac2228407340ed96e6133a073ca3713ee055c3ef40e58e4a1cbc52740e181060a6a056c5670159037e55f82011361027e35d8bfd013d02b60f78294815302a40028a3b115228fc3fa861a8153001451d88a9000e28e451e8389015228dc13d81f3103202b45188179007e06e426b88dd0966252c3478b2b13221e0c26589350d1a06fc15184270a2a300415a80bf068e0c12056c007147202a451b81f3103228ec0028b2b13221a3c26589b2815328ec51f800516561dcc4c882cd13ee07dc4038a48810f202c2ad403b87a61b840564005800a28fc3fa879e805b25544a78912800b00140038a39096e06440438a2f09b228c44b88607018a1e440fe828103320bdc22c8a37066e10c4214871f147a27dc01d8005000e28e425b8191010e28bc26c8a3112e203143c88281147e07d42148459146e27dc5188607145e0cdc38f80a90abe195406f802d08e5037e45f89f713261dea01dc6c907121c4c15a83db0a260ac401d82c9117e244c48b86dd1326253c2b640a986660a1405440db828a052a043c005145e021c51e40c3897e2acc4ec40a992f609ac06184f505e9021e51d8773000e28e40628281033212dc3c881fd147e064422c8a3703ee07d421484d9146226444b886c90b0a0f6c2898001010e247c0fc826a80b7391c72181ef00b502260e882e0810f28ec44e84b70c7e18dc4a78285120e18ac1ac855f03c2210c3bd83f10f39016e13182e0800b001c51784d9146228e414080c5147e001430380871386231c47b82c3023a28dc06d8429094e119c227805b15a628ec24d898110ca27b41ca809d0d0e203c3c44087800a22fc26e8007147202240f98a2f09b228c44b88e1d1c9e36ac51e8bc70be630dc15b857d050203146658dbd010e22fc517800709b228c44b88a390326256a043c2770852129c3a884b3190e377c0df8c4d175632440de8a3b1ada2d4c57f8113065e38bc25080a9000e28bc26c8a3112e222fc51c80c5037e28ec1408087085102a66ab83890b6a28445a8826f1b621eec0ba820512ee078c17c80830576152407680a906cd036e463800709b228c44b88a390fb902a62918aa2813f1e5c12f4089945e022402f8005117e13740038ccb178e17cc26c8c37056e15f41268aff048a28c44b88e1d147e393c6d58a39050203146de809f0852) (ReplayFast.packedGroup 6 0x38bc01582491476264403c8b2b099625644b18ab3140a239a124ca2f178e0c440b3899f0d120b440b58c87049100ae7178a3b058e264403c8e1d09ba22fc172812f120e184c41082a8804f121c013802b07b617c40934027804e1c0459040ef965628ec3b9889d13221a2c30e87590eda202c1ff89a102e203ba022c747061e011420f827304e10d9e4208aef04db37346e7838104da0c0a1b1c435036606d41834269911a13e42b442179c3a137410b8a2703fe0ae4129c1d105c1092664f8a37176209a2003ce1d09ba001a09dc253027609221adc77308be054e0b8815286a31a2c1234331993e2ec456f81671b82267c1e782d1034221045778dcd1b9e0e040638330858b05b410582a9130a36ac35d85b105890d1e51c818508420b0413e81b903e6243437382750bea10f424984950ffa2f3219fce2f1bbe36f416742f78afe0bda19cc293172a0aac6e68dcf070218d40b943318c6a0c0a191c99f1b820f3c42082d0835f15fc0d741d9993e28dc5d8802902e607640b743218a8e0e54271431d94660a040658987106a056c2118912863728e46ef80cb189a00a45198ccb106a28747178c87186e1aec3bc83c903fe0c9c1d787b903a22b7c48c82b8862f28f45c2838c862b28f45af431194762ec402583e915bd0c3630383a4809735ac0254305910e28fa167ca110f7205b410582cd130a36ac35d85b1059d0be64cf816b144e001e3d58e43000d0b3656f829502ce0b32173c7b90551001e361800705cd0aa60b68adf052a059c15442f785620d4414a89850d7607fc1d781d10572289c4cf816715be16840d742f19b562b7a12fc9d104bd02f64b780bc829b28e431d814c8517036414542e785460a84170408983de022216ace4305750a566de8294859b261435d82cc85a728fc30182ab02da36ac3dc888714c635b2079c33501b215f410180f70d362bfc3028b95052637346e78381055621a407942a9930a267c15441a1933e05ac16840bd83421da405e403d870208041e9803c85a32c0436181ff05c2074426e82b8858b1e5c0ff899f058a0b82154ca27042e07bc15c82a8859f1e5c166c1ff133e0ebc162ca270572074215fc5fb07a235841674029866a00a451940079c92001a15dce490acd07be72381ee8573391c00342b79c4a38ca158cd610c150a8e727848283ff393c0ff42a19c9e15da105cb6504150a56318820a85271284105429196ca1a9a13ccb650d5103de07b85a284ef2b8c2d1426f95ee36ca054c65b015101b60368a2e820f041c517405580aa28ba131c263147d049e0938a4282cb03640b24221844228d2024c9f7009104360868a38807300e451741498d9a28ca00ac0150291042e06c8c4d0a3a042c1378a3284970f04125426f89921fac092426b947e02ec03b426984a61d3c132c0250a6d098e483889d0c3509860e58299053a15641cb425f911e25b43064259947e1fd43cf40a5814a28fa05dca3f111a02ea12aca3d13aa1ffc3e2405380a628ca124cd6b049228ea129cd6b06061ef40544249882602a2121ca310e32090a122c3dd143d036606c8a32831303340c4422b960608ac56382bb0b9e1672121c63f1331090638c84fd111a078a11eca37193a16cc525423b8f422f72114c61513ee249c4c888bf0ca5088e51788a90b9a2a02110c549104908465198c4d0421076601087b70a6d000e51b80030ef628dc4fb8a3302f20a045f881d9086e29b40ae86550ab2236a109cbb1145e2f1440e8520826f31345198a2f103a04da108c7b10d21083e13083528413173c426410794660a1c3c38106840f2f1c64f8bb10792321c2b28a37061a17ea102c54d144103265e38a2f17f603220f0c0f7194d074e21681d2824304845174193832605e40f040498ce61b4430a804883fb28cc5d88335189a00a40758a2f103a2f140858ca7166a321c09b41c38442070c26340a78a92029a0fcc8cd02e107de24383630d6907c62408493046d07a6240821283cf28c414281e083cb0b7c30441e38a86164a0f0c3171461068e0ad84228343190c4ad416b8cd22d3a0b3c439042105864938a9082af28ec3b989d9096a1e9c30b8559120e21140fc816b02ce16620a5ca2f11421d720a2ca39130e1e32036c92112460394036412d8a3624cc096413797622f1407586cc825b1f1c28d41218b9e24b2029c1d900a5044e09b82fc80a328f462f8c6112ee01440f389830ff5015e51f88a10fd100f601e8056821b1c4431d881481f712dc1d0849081eb0b64101405581ea015414d40f5945e048408640eb97621b6a05fca3f0fea2c9a056ca3f0fea221c271401d908202fc71180ad1c66037c11d801d1079012e0258db081cf15c405440c996260f42063cb13079a080205fc4dd1c8d02a66b58a3b06d60d6a053c5cd148d027e51f8809164d00160028067147d022e55381f0807f37346e7838106f6218c0f1803e810f0b0c1608607138623da033ca43101223340d1405198be31844bb81e303ce020a01fcaa707c900e645089c680671cbc453873080530b141cc40079c9e15ea002c005134a001a006c2290445001e0028a3f1142001c3b6861a800f02a400380eb000a36f40338e1d001a00e451e8389007e355c51c827b09ae031c0648a3f04ca10d425684b303e6206445f84dd09b22f142f981790f62228466585f50c36)) (q (ReplayFast.packedGroup 6 0x7dc52d899a802728dc51c8a3f00ce07cc0418dbd005616d46658bb1066a28cc13d800f0bde30dc1cc869d15fe355c508867b0c0a2f1464f8a2f103a276c1458025064e1ee40b6820b1c5e13746268ddf163636ac081400f947228dc51f806703e628cc13d8315010603a406580ad019a049c0c5825b01221db4376815b00261414015805f0582009438c83c7010229b4058800f040a0d5c0218312801f36ac0078d6d113a170418f83290c3a011c022400f946e0c5451c8a3f00ce020c0568dbd005616d46658bb1066a28cc07480cb019a049c2828c3707321a7457f8d57193e321c3bc8025189a0f2419386030cf618143dc816d041605dc5d88a37147e019c0568a33062a020c51c80e9019603340938505186e0e6464f86ed190e1de40128ccb189a0f24193815b0056062c13d8a6d00be020400983c712e222fc26e83350cf6355c34e8aff0c0a150421181f308be02443b6800f002e377c6de82c10e3216d44508b1b150636ac345833905560c4c02180470c321e0433587970f4e267c3b983cf1ada0c6a0bbcbc709ba005c6ef8e2f15be040c0b380c7133e0f3c18d41038f722b7c0b38dc1133e0f3c35d81ff05c2074415c8b0102d621041368ab681d3332c5d88335145e20745e280d90cf6355c34e8aff0c0a0c5404180ad146e28fc0338b1b1b56377c6de8e2f004a00ac2da8a33193e03a41608435036a06cc064868b0be903a661b89db03c20ce419382ab117e355c5d88971189a06fc6b687b915be059c6e0899f079e0b441b381a0815b020c012802b0b6a28e451b8a3f00ce07cc6ab8a3304f6332c5d883351c3a13744b88c4d00521a7433d8aff0c0a03a44e985ef094a30dc6b683c91c5e05dc6ef80ad178e07640814177947228dc51f806703e600944b88a3301d238bc6658bb1189a355c4e984a51ada09ec2f78c370792020c01585b5015a28ba081cdbd059d02b658d8dab1bbe2ec419a8c4d005219ec34e8aff0c0a137470e8a11015a2d4408187b881d328e407480cb004a25c445f802b146e28cc13d81a3062a28cc51f80670056009404180e903a6332c5d88335189a00a434e8aff1aae25c445f81bf1ada284451c8ddf0196017c717867b0c0a137470e85b5146e09ec58d80ad1b561ee45a88103079230dc21a81a702ee261c21e82b506c60d420e9cbc719962ec419a8c4d00521a7457f8d5712e222fc0df8d6d1bbe38bc33d860509ba38742da81d3186e0f240ec8dbd059d068e21e89b30332068a0e9cccb17620cd462680290cf6355c34e8aff0c0a13742da8a37193e10d40da81b3190e22dc3bc8b0314020cfa081ce1d02e62fec0108781018203e66de89850f2e267c10b40e999962ec419a8025189a00a434e8aff1aae28cc51b8c9f145e20745e2816f0c0600ac0418e2f0cf618144b888bf09ba38742da81bf1ada1ee405640c994b60d8a056c16d1bbe2c6c07c4083805628fc0568a33146e017c0128083119a26cc21b8067147209ec4b882250486066434282fd0002056c0a2408184f6062c0ad8081002502b651788f8810702b418a8025010e00ac51c8a37147e019c0f98a3304f605e40dc8275086a06d40d985050106061448683db0dce10f4370830a815b009451f89ed119a019c51b8a39146625c41128bdf0d0e1e2460480010ee22c3448589d3063a23e45174025805628e451b8a3f00ce07cc519827b062a28c40bc81b904ea17bc0128505015a28dc51f8067146228cc0128505062a28e40bc802b010606141ed8346815b02b40c2890d024d02b651b84871462141421082c1145e2c6c01383830d162a0c3b68a0d0cb2124c24a86e1137e293421684450775020e51788f8804b332c5d8833518720e6433d8d570d3a2bfc3028a3314621ec401585b51c3a13740418d6d019238bc0128ddf189a081c6de82ce804b28e418a8a33147e019c0158a31146e020c0648e2f19962ec419a8c3907321a7457f8d571ada284426e8e1d0cf6181464f8c870ef205e413a81b90b6a22840e981ed1bbe02b40818dab0f722d44500802501d203044c28217133e36f43cb41d3947e2284519802b1462020c0648e2f19962ec419a8c3907321a7457f8d571ada284426e8e1d0cf618143d885b513b605cc3dc810382da377c05680f99b560b32064cccb17620cd461c83990d3a2bfc6ab8d6d1422137470e867b0c0a321c5198a310f6200ac2da8a37147209ec64f8e2f11f228bc5e38ddf100236ac5a88c4d011a084410387b9052a2b7c4c2816705f22bbc1fc8265143d020e26e8e1d19962ec419a8c39073219ec6ab869d15fe181451b8a331462321c3d88c9f013e38bc0418bc70632377c6d58c4d0422081c17b83d101920912074c23506862ff44df8a4d02b2074a041ca31147e22740338a37147207cc519843504f617bc04f8315005602b46d58ddf103a38bc38f825f117e137470e8ccb17620cd461c83990cf6355c34e8aff0c0a327c643877902f209d40dc87b10c4a1d4c1b78881189a08442ff82f70606287c5e280f9160608c4558805f03da040c4f9819d17fe03a41cf8083154d00ae51d802b055909264698407099500ae51f8a3b00f2018444e8d6b1aae28dc51c8a3304f6327c6658bb1066a28c461c87b102f20e6434e867b15fe181450880bf0c362f5c6ef809f1b56201c62685dd079205cc3dc82ab052a) (ReplayFast.packedGroup 6 0x2bfc3028a39062a28fc033802b1c5e005c51980070002121c0078ddf095a12cc2da8a3703e6327c45f85071ada28440108025147e221c2fa40259b562d440068421077a30dc22083c91b7a124c105805102e61ee456f81671b82267c1e782d10342210455b8c87007d00365198a37147209ec51f806703e600ac00784b3095a001c009805f117e00340008025000e25c445f8a330056004c02f831500020b0451f8a39146e019c0f9827b02f2141404683d3007a0bac58689b3130e0acc12e403d94520a6c38c8a67057a1a2c02181a903c6013c2074025848600f41758b0d136618dc21b89070102186c21e8987004900f6121800712e21c6418a8001058228fc51988b7061e010c345848b03c618dc6048907086e21c430d4025872a22842a3400d946e0f4c00681590dc2077c53681c9086e2962010cccb17620cd462680290d3a2bfc6ab8007117e141c6b68a110cf618140158e2f002e377c2da8c9f07021b5c0108dab16a203046de8797133e0f3c16888411b822b7c3dc8a01190e1de2010ca370dae25a41c08ccb17620cd462680290d3a2bfc6ab8a110cf618140158e2f002e001c6ef85b51466327c58d8bc70a3a05bc6de87b9052205b43cb899f079e0b444208dc104de2adc50f8c870291003651b83d302b2003410e4017946600ac009805f000e28fc0008a39146e09ec466822512e21a1c6048789086e0664078877105d20bf44768404802738bc6ab802b0b6a28bc6658bb1066a2f1440e80d90d3a2bfc64f8013186e07840038a3713b60c9c1698b1b1b5622fc2838d6d0f7219ec3028603052a377c62684dd11f236f4081401394720c5451b8a3f145e28cc13d8001000e23e40158e2f02f2332c5d88335178a207406c867b1aae1a7457f8605163636ac1608ddf0b6a327c45f8971189a02340df816f1ada180c16987b915be0a540b3899f079e0b440098781108236f46e0401384d6065c403880b0509001e6658bb1066a30e41cc869d15fe355c5198a310f6231341e481730c0600ac51c8a37062a28fc0338001000e004c7178505030a0f6c33d86051bbe16d464f8dbd002e35b43dc816d041600846d587f514e900863dc8adf02ce37044cf83cf05a206844208ab7190e00fa00bc8bf146e07cc4c88773037e239c3748a0501ae11d2009ca39146628fc0158a371462001c47c8dbd19962ec419a8c3907321a7457f8d57013e35b450885b5100236ac5a88bc7101219ec30281790f62377c13d8c9f09ba31340468e2f0792186c0b987b915be0a540b3899f079e1aec6e0801313da23346e78bfd0f0220cc4938197071e2472009c84116020ae415082e10546390c15b83cb0cce2adc18183cd16262b1c50f8c870ac9001e51c8315146e28fc033800f145e28c4000802b163628cc0bc84ad096609ec45f80071ada264409e81bf06de239c0468c1101fe1fec502829b02ba10cc5364007862a28bc518802b11f238bc6ab8ccb17620cd461c83990d3a2bfc58d8dab14661ec44ed81730556180c33d86051bbe16d464f87b915be0a540b3899f079e0b440d08ab71b7a37044208c87007d000651c8a3f00ce003c6ef84ad096600ac2da8a371aae28cc64f831519962ec419a8e1d09ba22fc000800712e231340df80291ada1a7433d86a115fe284400b8e2f002636ac58d8b8513aa21fc5e3857102de1ee46de82c4802722fc4b881bf1ada355c6658bb1066a3134014869d15fe28442da8b510cf61a8426e8e1d05521ee40098c37079205cc5fd80210f0203044c28217133e36f43cb4017917e001c4b881bf1ada355c6658bb1066a3134014869d15fe284401585b50cf61a8400084dd1c3a377c51b8a33193e28bc5e2881d163605bc6d587b91c5e0aa2009c05f117e25c40df8d6d1aae332c5d88335189a00a434e8aff142216d433d86a11c3a28dc51c827b02f202346de820b130a085c4cf8797046a0d0c5fe8781033a0414091803c800f000445f8e1d1472377c0158a371aae28cc13d831519962ec419a8a3118721ec41cc869d0cf62bfc3028e2f000e35b459380bf189a02346d583c902e60aac6de8339130a085c4cf87971b9e2ff44188170800f28cc0158a311c5e332c5d8833518720e6433d8d570d3a2bfc30287b10002137470e8ddf0b6a28446de82c50f7205cc62683c8800322fc51c8a3f00ce003c0158a37146609ec18a89ed1012119c22782250d0e096430d8395114228bc02f800712e2021c3c489b317be066408780010ee210dc211890b0dba056c18e83d30a8e10f44384007947e202430d88a104b236ac04f8d6d005616d46ab8a33146230e43d88e2f000e313456f82070f71001e51f8ddf062a09646d5802b0b6a027c6b68d5719962ec419a8c3907321a7457f8a1116a2059c4cf88090c3622845178bc71b7a370470e867b0d42082c4c28c8709ba327c17c8a27156e001c42080c7069200fa007ca37147e019c519800f13a622fc00985fd1ad9004e5d88a37147228cc13d8a3f00ce07cc00785ef186e0e6464f83150106129c0c580ad031e049c1ed8013190e1de40158ddf0136332c19a869d15fe355c508867b0c0a2c8445f89d31b7a38bc16080250e3216d426e89710c0e097c52c848b061a0ef46268141131e010c1e480b9064e0a443dc816d0f2e267c1e786bb03fe0b840e882b9160221046e08adf1b56)))) (q (q (ReplayFast.packedGroup 6 0x8451f80670002277c0dc803d00a21c2c3818a33069e28dc143805f04be22fc00485b70e46091c4408757019e02d45788289149e057421b8031055e0f140ed81d70eea2b5c60584c2801b2f1c6de8a69019e17d405a8af11872221c0ad8437131e00341e48dab099a0e4c1c880b7172a26fc03e82af09aa0282028c001117e01445178b1b1b56377c01e85b5009e35b45d88c4d00520cd434e857d040628cc0758bc5103a05941e086a1000228fc45f80bd1aae284470e84dd02561ec45348c3901421ee471782a880a328c4534404f917e00040e28817014900f645f80011476071440b80a4807728dc537830f0baa04a401d4021947e28f444385f4801f28f40108ae7147a275445f80090a9a1c2c2f481390eb21744007851b0ba60f7c39b81ad13ce20aa010c8bf001228f42a6870b0bd204e43ac85d10a06174c1ef88551055005e64380f48023327c5188c390f620c0a007ca3d13aa0faa000c03d147228cc1408c4d147e000449789f7199622fc08e8011146230dc121871901c6003c48f825f120e355c3b885e110ea1a646d58017047215c47178ddf132228ec2da8bb1066a00a42be820308ba35b4350898f079225c445f84dd0502066430d84231142225c0ae8bc7122e008449188ed15fe25f470e8a1116d60b9a00bca3f000224bc0088a310486247c4b88c06802328fc000803d009e004445f8a3914660a044fb88070ee221d4476820e8023332c5d88335189a00a42be8c8717562bfc0de8a33147205e43d88a3f0002047401e8281125e16cc008843713220bec5f881c7147635b41978781002e30e41e4866314020202008ca3f00ce0c540278487058228cc51c8179037222fc01e8281000224bc4fb8073096601440c2896311ce246c12c815d0bea014c0088a6d0d160f6c0ea81d703b603fc070837081032c9471785b51b7a0a4403ecddf0bea02ec4438d571b561ee408a8adf0f2e0c8a039c315009e0b0451f8001117e00f451c8a330502019c49789f7121a01440c286ed00e610f41ed82970592083c473896280e7108409f801118322c22028c8bf13ee28ec44e87730506030c4738960809f387451f8001023a22fc26e8bb1066a3134014857d007a28e4519828113ee16cc6658c87175606f457f804f0b6a377c7178051100e0ccc3b885e110ea1a646ab8239041e36ac47186050ae2186c60388a10f9e2f1c508810b00e5014601e8a3f1c3a013c7178a391bbe28cc02f85b519962ec419a8c4d005215f46438bab15fe06f40bc87b10002047445f84dd050224bc4fb85b3002e30e41e486631402057c0288437132216a42078d6d02ba0774592899315ca15c46de82c515c21ee41e88d5700ae2f1a028cccb17620cd462680290afa321c5d58aff037a00042d98a330f6228fc497801718720f243318a0102be013c7178ddf0b6a047445f84dd0d1a355c3018051168635b43dc8dbd0589014666580010b66321c5d88c4d005228cc3d88a3f125e005c61c83c90cc6280419a857d17562bfc3468d570c0606f40af804f1c5e377c2da811d117e137412c829915e2258c0288dab05fe17d409789671ada0aa4440889d04520a0c5b4857f0ae2248c1e88bc700661584096809280e72ba4154405199962ec419a8c4d005215f46438bab15fe2c9451f804f1c5e377c2da8001023a13743468d570f720aa46d588870be9013e45f8a3f000228ec03c889d058e2d0c172812f120e186a022c6770fcd00f651f8001125e00f438c8a2f0ac227dc51c89710c0e28cc0628285123e137c12184e109e210dc5d780610cbe0774018403f91420d343b683db00ae0b2a01eca3f00020474518803f145e20745e28bb1066a03642be8c3901ee080c6658aff0782019c4978dbd007a16d45198c4d0f622dac0af80451ada377c02b8b1b1aae36ac15587b915be0a4c0b3899f079e38bc0d08aef190e0f42022ca2f0ac222844fb8773136a0dbc0908229027a0a3c423402b93ee28bc2b08773108e08a44508121132222fc595878304c2093c015403f947e000408e84dd1c3a28bc40e8bc517620cd406c857d187203dc1018ccb15fe0f04518892f1b7a28cc62687b116d6057c01e85b51bbe015c6ab8603007e35b43dc8e2f058900fe51780c5117e158445089f713221dcc2fe81210452298c17f888100da194c5598bf70fb21f8201eca2f018a22fc2b088a113ee28ec03c89910ee617f40df8ab30f06211c4b68653049e01b2015c61700da194a012c3a308d5008619a80d90afa09dc3f580f6802f22fc3c44013945e173c284884c801f090438c83330326181c0f38285174a16940ee8442801b0bec42d8547087a0342000c0bb0001001e4b788bf111a28ec16387ad0f6a1f940b180aa800328e45198a3f146e019c0f9802b001e000418a8487002600843b6834b08ae009409e8d6d1762313401480071aae332c0068421186e0f2400b81750f71005e6658bb1066a3134014869d15fe355c51f8067062a003c010813d1ada284401585b51472001c38c834b14660d3441a801300be28dc0f984610002121c3b68457004a00341e386fb087a0f6c46c80430842122c31b82591b562d446de867b0c0a30dc1e48339048638bc00b8ddf06622f1c4508934804b28dc13d80990432221403e8073130e25cc541875e8043332c5d88335189a00a433d8d570d3a) (q (ReplayFast.packedGroup 6 0x28d445f807900c20b1c519808304f600bc1958171000e177412d819f068a06945f4403f945e04c4104400f801e28d40338a3e801f020451a8a3d0a9a000425b8a330502003c51b89f7007e0c1419b89d50d0628c414688bf00de264c3858673030500fe51f8a3b076628f2007c081146600040c884b7146a28f42a6803f091a0c140438a3d060a00040c884b7091a0624146806f0a26006451f800f0fea0c82043ca310e3228fc3fa8139062d00fe51e8a3b147e227401f40838e3e1c2c21a4081945e2c6c51e407d97622f14109874a8047012c56f8023023e022a03bcd57027501b60c88b10808b28bc4528121117e011202ac8bf146a181c5518ad511fa152439a4045946a1c644c8811700aa1dec0224055945e2294090871904be01543b7835301ba01b4440875880e7181c38c8001147212dc4b88ad510da09a447e82c3124e0d8c28d868b08d61d644d1406f80020eb41d58a39096e062456240698a92193a024c4f7009101961d583ad0806051202dc65107e2058202ac1ab123d002e005805380520d52028c2150f56016a000c001146901361a9891702ba108a024c5cf0b3500fe44387f509c500f6331870c80771e5c0b385b105e1009613781671b822fd200bca3d0e020f6c006ca3d058201345334001800228fc45f800d002e27dc4978065004228cc0278a691462009432182df03021dc4476820e804b000451f8017146619cc45f892f00ca29a4518834f0042013c4fb800d0e161c0c5788bb3006e10dc17d88f311e223bc20785830302077416e84ed15ca264c04a4017800222fc00b8a3114d1005e0288bb1066a005c0008a3f02560094320863b0c8628cc6268c3905b600f43d883c90d3a16d405b8e2f0782377c05d80a51aae35b41978a11007619fc37a8a0b167e24d4664878504aa36ac45082ab0f722f1c14a8dbd066100ee51f8067146e003400080251466141401e805100be1904321890700de00fc243803b05de0bac21e87630bea0f6c41c80d28077000451f8a3700a200340128a33007a0a1c522823301761904321803f05820124033850500a6000451f812b001a28dc0128a33007a16d43d8863b05b62ec419a869d189a30e41e480b70176355c3218641014a35b4508801707820cbc0288287148a08cc2108907007e0b0403b87810e1601bc0248dab16a209e45e38ddf1c5e019c2a1853b013a00ec66487850f7236f4198405385be200c345870114ce0f6c026c0ff07a500ee02f8019037204441a8803a8093221c2fa403f920e28f412a854d110e27541ea87950a8900960068421117e000451f80690bb628ec012867d0cfe2ecc51988f1005e060444d85f5110e1a2c51e82c100a9009651f88bf0002176c51d80670e1628dc0348051001a277c0268703030a09f4012803f1466023402f8505069e00dc1ed805305d602cc2fa80d3086e221c1ca81950091014e51f88bf0002176c51d870b0e0600fc0288067146e277c0068a33069e061428283db00be09f4046848705820094026806900a62bc42fa84370d16089c207405594b61bda029c4210e161534443859710220f6415e8054807f0034000870b147e097c45f8a3d0a9a221c3fa859713aa0f54272862d0362227c2ec858a804b014451b8001147e277c13e870b0e0622fc2ed8a3b00ce2a84034800d114216ec2d78b1b1466023451e805f0a0a0d3c1608487007e065c012804900861fe40ca815d086e014c05180b30285014600088bf00e628fc51788a1000201443208643126901460008a3f145e28cc006803d163628f41608421117e02f4450802f00a219f449a835111362972028c001117e29a40284073946229a2029cba9162e087a028c001147e04ac51b8a2f146600f42da881d178a2ec462680eb02ca22fc05e8d570bb635b4508833501b21a7400b869b0c0a2c6c6d58b51015e1c2c319808d069e065c3c082791c5e377c3d88c3901421ee456f8167133e1a2416888411b7a3702024ca3d058224d41a8889b01fe0f4c529403d805e01e2006c0010e1628fc12f88bf146600f40068673125e019453480cf1462008402f85f51102012432182df00de24d41ca889f009e014451f8a33001a00043398021009e24bc03280490c8624d444f839505be1dc403788bf030217d4440803d00be29a4518834f13ee1c2c12f81cd041e24ec4718019180e10dc083405180a20064379823a80a32eec0e6404f84fe0a0457e4049947e003400085f5110200f4519802100be19cc45f8a6914620d3c06789f70e16097c5d18af1047e1c0c05a898f0eae293c21d815d139619144178916804324bc5178a8d0092079428d88070d31003600088bf001a28c4534400d946e28cc0288287007a013c6b68bb1189a00a419a869d0b6a15f41018e1d117e13740008a3f02561ec4717800d14d230e41e480b707821a846ef80bb0bea355c4438a111b562d4415487b90f0a1bd40468179032e1e0413c80f8801b28fc000800d0c82190c0378bb1189a00a419a869d14661ec431d8c39079202dc0278d6d0176355c5088ddf007a16d42be820307821a847178e1d09ba04ac6de82c5040e1ee2006c03d0b6a013c6b68bb1189a00a419a869d0afa080c51f800100d2355c34d86a1146e28cc0288287069e08cc45f8021032e1e0403389df03721c2c0268e2f0f62017c12f812b001a) (ReplayFast.packedGroup 6 0x137470e8ac7040203044c286bb0062332c095897f1ada1ee46de8adf007637044cf884101be289c3d582bb011100c66ab8ddf145e228471784dd06c236ac0008a1f035e059c4cf8a270062377c26e89ed03de0b840e880ed01be36f46e0402b808e22da00cca37146609ec012800107ee100c0f983ad0756001c176800f176e00644c385eb030a11cc28685df07b606940db833b17d100660038a3700022edc519827b011a1e0451a8bb1066a321c16c8c4d00522eac51f802508060fdc64f8e2f11a616d426e8e1d06c236ac07a8a2f178a04dc075881d114205941e08051147e28bc4508a35146e28cc041827b000e00045db802508060fdc1f681f3193e0eb446982ed1c3a003c2e784f9045607f402a8c390c0e25c403b84f70092171c27082e3013a00ac32f866b08c629b402e815d0a260f6c310801900e624d434a842e80ab377c51b8001176e28cc13d808d0f0231340758a2f103a28d45d88bc502ca0cd464382d900522eac07a83c109f2355c30283611b560aac06088a10f62327c71784dd097606bc0b383b50d76267c513805903de0b840e880ed1c861eac4208dbd1b81014656381fd02be377c05d8d57055603044c286bb00aa30e44b8807700a22f7c6de8797133e289c0f782e103a203b406f8dc115be06bc3dc8a1f1ada25fc6654055990e28bc40e8bb1178a313451987b10976377c4508e2f09ba0d846d580011aae06bc0b3899f144e00c46ef84dd13da07bc17081d101da037c6de8dc080a328944938bf6809b25c40078a350002181c51f802507da07cc1d683ab11a6001c05588fd058611dc406834d07b6138c28680350d160064064403180b207bc17081d101da037c3348aef02e20cac5ff822f17ed00ae31b8934804b001c0158a3f146a009449789f700020bb445f8a33032210c41468281081611cc518824308321c6430380e3123e241c04087710c8e0154474804c805728fc0128007145e28d44978001018a28cc1468a310486247a012c001000e0bb40078a35146e07cc22f802b14660644218828d04f6102c45f8a31082a106438c8607004a017c0f6847308961b740ae89930102021c152879307a60e441b2802d038207a41ca894a804b003c51a8001000e28cc1468a310c0e1c640c882ed0862102c20c8243146e07cc51f827b0056117c51788a100fa009408c82a50236152405385cd0eb2155c5fb8b050d16018411781510062071c2378beb0eea00b2012c02b1ada28cc5d88a350002001c1468c3702d228c451b8bc5145e207464f800f03e6117c1768a3f03222284626835d164a0cd464382d907322eac07a83c1065e16d41b08dab022a090c218840b0832181c03e80251142206c1128557101e1a12012cdbd041622fc71784dd1c3a1cdc39e80ab179e20340e18ddf150622ec5c38985111a12ec35d8d5715c206bc55b816b004a0142043c8db053a253c5cd4081946213dc22a407d94621c640a0863712690166404861a8057003c51b81f308be00040038a3f146a1dcc44e802b0e32181c519828d12e209ec4c888bf02e20cac5ff815d045e1f8406d844b17ed00ae000800714620a345194023946600041d683ab11a627dc562879100b207d411080dd0e6e10dc089401d800204ac2368790800f000400381911465001e51f8023146e28d400387190002038c00e8971147622743b9899106b201544bf88bf125e0a0c54b80dd146623a40ae8221050206040e781f504b6069c121401d947628d4037892f0055001e51f8a3b113a000451889910ee601f451984bf00c20a040118a37000e0ff4080815d13fd001e51d8773147e22740008a31030e264403e8a330c560d640118a37117e03741528281097e27fc0cf81d50a62217c0078a35000e13740008a3100fa28cc0c38e2f06c236ac51a8023146e16cc5d88335190e0b641268c9d18720e643bc8acb04222cd41cd80f5049628fc51d889d0ee626441ac8229065a030470e88bf10be332c50f804b02ce0ed435d80dd097e15644fb8b070ef615c408e87b1189a35ac503864d1bbe213c4cf80a91b7a055c5138669070a0072003c00704422fa40fa81a5097101f651a8023146e28fc4978a3b005601be38e825e804700040378401004501de5198061005e13340d384348047000403784030002021c03783ad075628ec011897f0289008e51d8991146628fc51a8a3b113a1dcc011802f097d008e70e8a3f00de00040438081186e28ec519827b146a024462687190ee628bc3a28ccb1bbe01e403083611b562ec419a8c8705b20e645d58aff178a207409289db064e0e6c7178d6b09ba0fdc003804505fa355c64f8dbd02ba1ee403e807700463704079818d02d6059c5fa89850232085410d832d0039024651d889d0ee60d62043c00100de10045188081800228ec0c3899103e628fc037889d0ee6003c51a8079058e0fdc03083590102001c51984cd04f600bc0ea825b05fa06940ae8be9031a0a942984081810628ca037ca3b1322021c4b8806f001e28d4303871903e6117c51f889d0ee622fc03c813102e22ffc14e85490e8a125c1ad814f101a0202045ca3b0ee617e4097881281032f3c299406f83e628fc040806e810f07cc51f8a3100de020651d889d000226443b984bf00c2003c22f88bf07fa28cc13d819b065501be0f98a3f0002061c007845f1476))) (q (q (ReplayFast.packedGroup 6 0x741618181053e0b7414b84ed012e1cdc0558941140a05740478706804f2f1c6ef85f5130a1a2c35d8af9053625a400881af02ce267c513800702d62bbc4c887730045008651b8c9d0b6627dc339802115b2013c239805f159615d46ef85df03aa077417e83c11aae1e04572815d0c0a14dc2cf8a97178e35b42bc8a11166a2d443dc80c115be26140b386bb133e289c00388411b7a3702012ca33000210c438589f7125e19cc40a82df02fe1dc40ae802c804722741848262803f13cc17a401d95420c1c1338075006a112414b80971289006600c8003146618ec057800102fa0a3446982ed082e00bc26881330cfe094417a8181058600744508934803b28bc23985f50352214a00cca370006043200aca310002181c31d870b146610c400c8003146628c431d80af000210c4303843f09a20534099867f006e094400a8a2f00be17d434584cb03020b0c518863b0e1600044e28971039613dc27f829d07ea2e6a00cca3714ae24bc086867301c628bc14081910e7e017c2398971006e09445cd8081117e0eda00ac9071142186a009c067147d001e70e84dd000d003e0f88a42800b001451940078f5607bc16a82528007000451a8003096e019c51f4003800628d40338a3e80070004001800701f628ca003ca3f0002000c1d08013001e121c23c801f147628fc44e800100060e8451989910ee60d640098a35125e003c2438479002a00640fa801d145e0a0445f80230e32000c0098a3b147e28cc0008a35125e0e844c88015001e121c23c801903f636f42d9889d0ee612fc0178ccb190e001c64e8bb1189a00a43bc8a0106c236ac61c8211143e012c6e0833505b2093457f839b02ce0074517818907b62f1c07a824b052607d471787b106b21c7c0dd83e30402377c5ac8841079e2c0435d81ef05c207440768e43056e0f2c45f8bff00b6039c33340238ee600041d08411146a083c0b88a2518321dec14e854100d1007e51a80011462181c38c8a3b113a1dcc4c88359125e005400c81f5003e250c04584ca803f1dcc1a9832b144a01fc475401d94761dcc53f80c51491006651d8001027a018a00aca3b0649004e5198003001e28dc00081f30322123451d809f027a018a003c00f000600040f983a1090e11e41b08a35030e28cc282848d14761dcc4c88a3f000e00042468a3b115210444c88773097e00bc3b386a5010614141608057049203bc0a98809004d001e5178189164220240fc86ea800728d40008a3f000e00941d583ad003224bc0098987000628c438c860714660644218828100be25c419b8473010227dc4698001132628d451887190486021c0718299054e1dc40114003802a000401283ab075a004c4c3800f000e28fc51a801913ee234c1768417030e0614289858507b628cc21882810f220cdc33985df1326000c2fa81b700371a2c57c4015800200941d583ad0026261c00c89f711a6001c51a81f304fa0cdc4c98a3303221e4412b82a7003628d451f802500020eac1d68013130e28cc00e81f300da001c02f8431032209f400780190bbe11cc5db820d034a005200dca310c0e25c423980810c01004e51f8a3500320004012800705da28bc450801314621c643038971007e28c438c88a1125e27dc469800107da090c0718299120e1dc432384d30d3208e4161846507dd004e1b08dab000e16d451a80190b662ec419a8c8705b228bc40e8bc501b22eac51f802511a6042c56588a1146600ac6658a010036327409b8a1f05622d4407a83c102be38bc26e8e1d023a004c6ef801f187201146b68ae1052a2b7c4c281670d76267c51381ef05c207440768e430f5605ac05d8aee803f28d408e8a330f620d846d585b317620cd464382d9145e20745e280d91756042c56588a10056332c5008c9d026e287c1588b5101ea0f040af8c4d125e38bc26e82bf052a2b7c0b383b50d76267c51381ef05c207440768e430f5605ac58a823d1aae35b43b989911686010411180dc802728bc019806f0ac2228449789f70002004c01c85cf028e09fc392884d0a3208bc09a88810eae0b5c36a89170cea12f200dca2f0036007a015c02f09d5007e51a8a31003228fc4978243018a247a00dca35147e00944698001003228cc13d8bb1066a321c16c8a2f103a2f1406c8bab01ea16cc0858acb078231340758007086206444508e2f05da137470e83611b56003c0dc8bb7011a1ec408e806f004200cc3c08ccb04ea10d401e8ddf02be006c517803300de158445089f70072173c0a386b90e4a1acc4268519026a22043ab82d7122e03944178696803702ec6ab82ab0182261435d801b07a230e403b81b30b922fa4370804c8037355c71784dd06c236ac0d78167133e289c0f782e103a203b406f8dbd1b8100560008a33086206444c381f305da26745d683db002a06dc11b835f02a1006651b81f3000200941d683ab000e0bb40078a3508060fb41fb8a3304f6006451886070036261c032847313d620fc5f783a5008607ac45b899d175a0cec1ed81b68037003c0008a37146609ec012840307ee0fb400382ed017600c400d801f068200ac54c403186c236ac00c8a31146e30dc5d88a2f103a313464f8bc506ba28cc51a8169147e001c01288d304f6181c4b88243114201f405d8d570556377c19a8c8705b200a45d580f50782057c09b8e2f0b6a) (ReplayFast.packedGroup 4 0x2be40eb81db0df20bf419e87fd0dc20574242822d06fa0bca003cdab176231340058013000212dc6648a330bbe355c22e88b91bbe04cc25884ab178200a402987b102fa105c38582ed098a20544ef80af006e20b433f823315fe1e0430285f50d162be414d8e2f12d2001c00985f511021a2c17f80370e162a842ef800102fa105c17688a10012257c3918935001a003c44d84e117d20c1c45f8757067a0b0c4df80ab10c2259c35b4007945e2f1c5c184730a3a005c0b98e1d09ba22fc15580c1130a1aec0038001082e09440d489fb0301001e00881af02ce267c513800702d62bbc3b989910045006600c87f514e900660008015146605f4009848d0256137470e828d11a638bc5d88c4d0052002c02987b1086216d46d5801918720f2413b80210002004c5198015051a234c176817d0862000c099801d0c86253c48380d5145e0a1c02f861b04660bf41ca88710f960f4c0ae8913013227e44fb810900d601ec03883e0803b000400a8bb7146605f405782330f022ec462680530f6200a400c8c39079209dc6d58013091a04ac26e8e1d051a0bb420b802f1c5e1c2c66489df026620541808aff0cfe05cc0af801f1aae0aac06080270266277c33f801f0e16131440a8013154200041d683ab11a6005420b82ed1142252c1a88af90536)) (q (ReplayFast.packedGroup 3 0xc00680010012177c45c80071466002c02f8431082e0a941768025146e17d4143801b010900265198a310c76001c0058ba300be00042188607054a0bb445f824317de25fc1d28043001206443c98195001d0026519863b000e002c5d1805f00120a940008133021a11ec4838a3710ea055416183d3117a200a007c395126900360038549147a215c44387f50a05002e08d80fd0232052c01b8a2f11422fda004c80b02f5001e0038a3d110e17d2003c0150026000400c84b7004a28dc5c98013146600042ef84b7026612c4255817d0862105c17680070c86253c4aa80d5120e17d4517861b0d160a1c239805f10e2) (ReplayFast.packedGroup 0 0x51a8005147e000c0008a33147200bc03c40018002000c51c4001947e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000800400000040002400000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000800400000040002400000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000800400000040002400000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 154, 157, 174, 202, 215, 229, 231, 235, 250] 0x40008a000800400000040002400000000000040044020000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
