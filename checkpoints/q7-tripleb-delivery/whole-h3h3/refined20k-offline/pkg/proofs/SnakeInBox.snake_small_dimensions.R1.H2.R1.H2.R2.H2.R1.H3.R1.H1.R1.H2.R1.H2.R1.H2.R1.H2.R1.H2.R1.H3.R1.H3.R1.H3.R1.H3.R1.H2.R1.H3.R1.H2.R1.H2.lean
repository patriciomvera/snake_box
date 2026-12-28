import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433847) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23bc678af)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1a233c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe5dc4250)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a472869)) (.fork (leaf 0x102a03) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12a824)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122894)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe35bf24e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c53867)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b826)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbf57723a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xce595242)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe6dc638a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12789e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xeddd4254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca31452865)) (.fork (leaf 0xf21d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6589b)) (.fork (leaf 0x1da1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b23542c855)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcd593242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe65c5388)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239464869)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f88e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114195) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f478881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219422825) (leaf 0xecdd2254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1298a2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d197) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xcf597242)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c728e3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238460881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x10815d) (leaf 0xdfdb836e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd2d9e33a)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeadce252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x73066)) (.fork (leaf 0x1ca29451825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121892)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe65c5250)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a472869)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f195) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba24c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f47c881)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e80c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10114b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee19c2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbfd782ee)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1622b45288d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xced96242)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe75c7250)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1131ed)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xcad8e240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbbd702de)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe6dc6250)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc578a7)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x115195) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10413f) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11318d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xed5d3254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c5b877)) (.fork (leaf 0x110197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c45682d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de33c5786f)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x122814)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239452865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe2dbe37a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023fc78881)) (.fork (leaf 0x1422744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeb5cf252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcbd9031e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce38c51863)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd41b882988a4b06cc4fd45219386260c49a89d88a3300244e489431346277228bca0712fe266427445158e0612b2289c7db157e1f7a274ca0712ea2b2c4b844bb917622f414944ad8fd61f9415744a58772135a251c3c90a06132a250c617117a17da24fc59f0b3627dc066849b81e603d414c448f899612161838305051d09ae4ff882f04d620ca240c30306020a3a230ce951d490d2e1a58cf288b70d2c6784459869633ba228c34b19d911361a58cea858b0b14605444b858a3022224c2c5180d111e1628c0488830b1460142d185a22ff221fc2d117f510e61688bf888670b445fb441385a22fd216ac2d517bd101616a8bdc87df0b545ed43eb85aa2f621f2c2d517ad0f3e0058bce878f0c245bc43b386122dda1d8c30916e90ebe1848b72875b06745ab42e385c62d1a1d5c2e316890b961728b3886370b9459b42d396520c6c1698b1a87530c6c58b439f93e21db21c7c9f10b410e364fa857a871727c42b1438993f2022c1d180e686b727ec33c8a930ced0d663b189130f2d027e04f828e869f03ac4fc434b99ce000467443178dd21bac37686ef055e1ff43ff8a1285db06bc4fd403f93f2039c01f80ec85c301ac03142df969e2d4403cc59d00f227fa16acbd3056a2f52168cbf117e6052e30e89fb02950b1e5f08a4917c50b165ff82b918010b0e2e889fc81bf2efc5de8b9114822e4a069cba701a62ea2005c00b17722e9c5d4819f00160b741848bb901be2da45bc8b8900160c240ce8bb901be2eec5cf8ba117222e4c5c28b7706962d9a0cfca3f16f9037e5d48ba716be28dc5b0400b869e037c1848b7b05ba2db41768b5d05c62d340cf82c5058e0b4416a82c300163a8c7508adc8017002c57542c385862be216ac2df16050b4616a8b10858f0b4459042c5858a2cc20cfc2e1167d037e18482dd033a0b8c1728b8d171e2df45bc8b6916d62d7c5b08b59168e2ce406f82d3058e2c6458d8b151612067c58340df96522c8c59280df062d0d3e18482dd033a2e8c5d28b9117260c745c48b7916d60d2e5ab8b4f14622d4218ecb93172228f45be431b86362c141588b0686370b1c58443178bd227e2184cb6f056e2dc216ec19d05da2d6a0cec309062e0b7416982c716562cb45928b1916362c54584819d160d0c5e1728b3a86130b8c5a442ed85da0b941708b3c85db0b8c5a542e59666000c59a42e396820acc5a142e1858a0b7459742c585a20b1458f42d185aa0b4458742d585be0b5458042df85be0b847508e9f15b50b860058ae885bf0b0c57b42dd858a0b4c58e42c585a20b1458642d185aa0b4457f42d585aa0b7474f8e9d15b10b760058ae685ab0b0c57a42d3858a0b1c58542c585a20b1457e42d185a20b4c74e8e9b15ad0b4e0058ae485a30b0c57942c7858a2bec16382d11d323a5c56942d180162b82163c2c315dd0b1616282c71d363a6456a42c780162b8a162caf1058727cc576400b93de2b7a004c009151a002a160c0091516002a15fc0091512002a15ec009150e002a15dc00914f6002a003c00914ca002a002c0051446001a15cc0051442001a15bc005143e001a001c005143a001a000c0011436000a15ac0011432000a159c001142e000a158c001142a000a157c9f513e2283a14cc9f313de2832149c9f113ea282a147c9ef13e62822146c00b13d60022145c00b13ce002213fc00b13ca002213ec00b13c6002213dc00b13c2002213cc00b13be002213bc9d7001509d64dd800a84e32554005426f915a002a136c791000d09ae3c7800684d31d3400142598e96000a118c749000508ae3a2800a844f1d0c00542238c66001a110c62f000d086e31580068427189400342038c46001a0ffc5c5000d07f62e1800683e3170400341e18b7e001a0efc5bd000d06e62dd80068363163c00141ad8b1a000a0d3c589000d06962c2800683431604003419f8a9e000a0cec54d0005062e003854500090626001853f0001061e001853d0001060e001853b000106060018539000105ee0018537000105e6298800882c714bc00441618a5a00220afc52b00110576293800882b7149400441598a2a00220abc4a3001105561d9800882a70ec40044151875e00220a7c3ad00110536163800482730b14002412985820012091c2bf0009047615e800482370aec00241198572001208bc2b70009045613f8000822709f4000411184f60002086c2790001041e13b8000820b09d4000410384e2002207ec26f00110396135800881c3058c00240dd82c2001206dc15f000903660ae80048183056c00240bf82b2001205dc157000902de0aa80048167054c00240a182a2001204fc11d0001027608d8000813704640004099822a000204bc0a10009025604f800481270274002409181360012047c0990009022604b800480cf025400240618126001202fc0910009016e047800480b3017c000405780b6001202ac0590009014e02b800480a30154002404f80a60012026c0510009012e027800480930134002403f8096001201cc049000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c5c4fe475792ee281a299c973140d13364b78a0681d303a44fc40e781ce27e2217c4cd140d0fbe0048532876310bc21a8a1085cb1bac2b1419f87de067c5e38bc9177e2ef406f83b1033e2f1c06f8bbd177e2f242f68ba9175a2e5c17282c316f90ec64fb80fb13f22e9c5d68b9705ca175c5be419f8eae0ec45d48ba7033e0ec45d387790eae1db41728b9916fe0ebc2fa82df07560c6c3a983a91626289c58a477987622e9c3ab89f717262e5c3b682e4833f2e445cb819f05c91db60548b7c8ed70b2c166828e8dab281c4d586ad0da91d964fc825d0082039a342cc410d0a310a2a7c3c3051d015e02b804b0a9d03b607689f88ea71d4c59343b187622ec2272c4e51cd11d762728e668eaf0ec45d942df85be2d4a2fac5f516c519c633889fa8eab082c525820e8e7b1d9c41b46f199221bc4649473b9b4e21546d447058f62158401a89f68d9f1a4c0ed82af000a0a62301cccd04c6332a2f3cc9f1922298c64945df9aae1fb46ac458d90ca284a2bbc9f7018a28ec06143cf855610821d9c149083d011e023857713f10eb62568705055d06de0db89fa863b051439889fa861321444278a1285bb155c3d5426393fa0b74131873b13f50b7639e89f885ab163450342d193f6186c31642c7826a18c2162c135049e063a0cec5ff0c06093c018818e81e3125c36740d39012201414940d193f20d3c51a80f081570dcc1b78a1080170b1c3aa82c505a20b8c5f782d507660eb4005819d05ba0c245e78bbd17a22df418e80d116fa2efc5de8b4f16a202ac2ef89f681a32d5c5b580d316fa2efc5de8b5f16c203442f389f881a72de45b38b7717162e7c0698bb4875b0eb45c283cf01be2e6a1d9c3cf01be0ecc5cf8bb700162f423aac17118310b1e6158c290eaa0b1c60d475585c62fac21f844b080b05c460b42e3880a1d541d88bb705c60ecc5d04755979a0ec45d88ba717522f2c5df8a4317790ec61718b9d17360c74172c2d317010b8e16983ad170d0b4e1d887550eae0b8c172875305a51d5e16f8b548eab17d45b247538ea627e4591857716491d4e591804716491d3e66c800719b51d3668980051a291d2e69087a71a451d263a489f91baa0e9c6e947499ba6229c6ea45839c7211e471d44e58b0639942728e628b07160c50347459d0a0b0474343c79d1a002474743b3875a2e2c1e385f505ba2da21d6c3b30e8a0b7c1d647458bea2d9a16fcb4f05be27dc03b8b5082e33034607817114091d0e68382ad1a091cce039806f13fe221c4fb4713876e14e2387c61b0e621b8a386c9fb09161c2c293813f037a06da385c9fb038200ec29242479922091c64945f596be02345b045f3977a2efc2fa85f3055d150630d87310a8d06ce503897512ee20742a041af93f606bc05981b28e130f0414283fe8e0f0a9416582808e0b1d843d947038dda1bac25647018dee1c142aa46fd905a27fa101c9fb0c5a080c33946f78e0e1c2c25646e79b4e36a42de886913fd1b660ed818c8dab281c4b68ac712e913462688a0682330d8408c83668d9f0aac20b463f8c7e27f2364c1e303ca0a3a363c16b025a06f40ca46c1845a04b4107457983ca018a023c579008e27ea35cc47707820fd2359c42908560a62351c3d707aa0a3a341c47308f6284233fc7fb10020aba33dc9ff0ece220c40389850cf320bc4ff466f89c20efc26b466d845e0a62335c0750189199670d89171c391926433886b055d18ce550887a8c630824516820c88f311e4502462f825e1542167c2cf08d518b633789fa8c5710ac09783f88c5328142368a6f08cd189e215812f07f5189615184290c471084527841a8b170bec2c5462191362284509461f85460e041b1457d8a0a15f22a2c81f0a8918763cf82928b07398c7328583131a27fa2f1c4890bc518463ae84f1065d182637e8a128bd3311c62e4233992208cc64945e385560b9a2f0c759106903be07789f88ba728141e4848908c9174641b89fe8b1f0ee42c74269940a0f242458464846308c413487aa8b8f185436d4569933a15a22e2c63b0b8717fc2fb446588ca28122e0ce4d057a393a2dfc3bf09a916f66d383771b5116ee12e80f08b6f03c44fc44cf85f6133a2d8c99d134e1552075c9f9146603aa046c08d0b6227e22d4cd7b1b21168612c82928b3f377c15d8de08b2739bc2c9459d8eee0aba2cbc5cf13f915d62ba8e788b2715d473b4335866a27fa2c8c9c913b9163e27084d48b1b135452f84ca8b171384267458989ce079c26845878d4217da2a6ca070a0615322b5c9b50ad50cd61998a670669161633f8683142510b670d842d1c39160e73184f31cc916063f08a930fbd15f60f384d68af71eac56087a88aeb39cc15f8e748ae31e7c40e87530ea115b625d896c8ad7186c36d4569934e284a2a0c6b30d620a4a10ec14b043a15022b2c79b0a91158e3728ab50db915663378aab0ce115563f387e91425154e3bd87d68aa30fe453383fa8a9b281c0f3854c8a9f052424581ba8a7724dc29d454d89c6134a2a5c41d14da107a2a4c813113a21ea2a3c6ad13561b6a2a2c81d0525150e3568a068a370afc28d45418d5a14c229fc4cf140d14f63cc87590f5514ee1db846a8a730fd41fe80d908520a6229bc9fb0292122c1764535891612343374531935a1b6a297c149082d14b64c5896e8a5727ec30b866e8a4f) (ReplayFast.packedGroup 6 0x153a335c9f7049e19aa46dc2a90501163e2c78a0691a304bc0ca45898b12281a467c1ef03da0a3a466c285050123260de81c10a4d0f461e983d1051d22fe0c68a53031d22d60de81c10531225e1cb889713fd22b654789f7006a223c44180c5115701d44ff48a9916e22e414946f38aaa1bcc25648a7916e1dec3ca48a59b6236cc2de8d9b1afe3622448c9ff110619e2440c9fd0c721c7438b48798bb627f2393c42709f61082290c88b05821c9c290487193ee033451780c690df142c0a38416904301c406444519bde372c22847fb9b5636ea3facd851b391fce6c28d968fe335746b947ef9a66351a3a5cd331a99180e301874a8fbf325c65547d9992e32c23eac44119011dbe6368c808e9f31b464342d985b231720b8c17118711d3660f8c388e8b05c46194743983e30ca226c44d0ff6361a226c4330fea35d2219c3ab0e9e357a1d5c3ab0e9a35221d5c743075610cc2268cfc8e871d0c69a43ab8e8a0eac3f98cc28e8b1b3c3f88cac8d9f17143f78c988b8b11043ef8c82888311043ec8c6e88830b643ea8c5e85b3104c2208c4880bb006c00e800313f2126c01e80ef05b20172209c171082630d2170c2b300261204170417187ca05c4610453b8a7628122e0c68b03a61b3a2c3c64111660ad430b86010b0d169e15a88b90d6a171210ec08d04c608722c1c8a90b4d159e4a885668aff25442bf452392a224ea288c9d510dd12764e9876e85ef127417b42978a220a5a133c52304cd0b4e169882086370b4c5d6831b0e8a2f121f2c2d307ca17045d744e58b0613923fec7fd09c920062c1880090c71ff440048619c3238a242fce171c51217670c8e2690b7385c71348599bea381a42bcdf51c09214e6e1845a90a336946db484f9b4636da426cda51b6921166d18db4908735ec6c9483d9aa635a241bcd551ad120d66aa8d6a9067112469f434b996e0d2a418ccb9069520be6478ca2905b32346514827991e3292412cc6518f1002e0058c549047002c6294821975a0f92169c82105a62e0a410cb7f17310f1e73e83c6889739ec1e3443f9cfa3a02202ce7b1d01067e0cf8c3c8753067c61d400b833e002c61f42e38752308a0cfc821080a112c21f819f05c62fb2410c3a9184d206e1d48c24878f39fc1e345759ce215d2272ce6109c9200672f84e48ebb39743ae47ff9cb61d722c1ce370b051ff671a85828ea738cc3a947499c621d4a2face2f0be9116e6e8845a88b3373c22c459f9b9a167c3a48dd88b3f167c6f247fb9ae21fd66ad874f9a8a1d363a18d308893340c22444479a02111a21cccff08711d2e67d84328e8711343a5874d19f21d0c684474d8e9a345a3a5c74b1a490d2e664834a87d7331c1f543af998a0eba301ccc1075511363f9844d0e9e32fc3018cce8e9f1d3c66e47f399521fc664a87ef98fe1f7e63587d998b61f5662284419862104e0b88c1c87cb2f0c18d41718e8a05c4220841317ca2f041f2417182e230423a2cbab0b832dfc5ca42df962a0b7a230cb1305bd0f1e23083c70e8a3a2a1e3c3c71d25118623085c10e8a3a222e0c3c71d21160e2e08e4b0b0639022e0c5c11ca91d4e3a98e490b0638fa3a9c5c11ca517d62fa8e470b0638f22fac5c11ca1116e22d87491bb9116e2cf8de888b311643a48dda88b3167c6f3445188a21d246eb44518b3e378a224c44908a21d0c68844518e9a347a224c74b1a59111e22384490e86343a224c74d1a39111e3a58d2a887310e422387431a19111e3a68d1a88731d2c6944433886610e43a18d0a88731d3468c44338e96349a1a5c34b0866180c66b44338e9e33921f5c45b07d6180c66a43eb8e9e338a1d7c459075e180c66943af8e9e33821d5c4510756180c66843ab8e9e337a1d4c3a90892067c5f48438875305c460a431b8636111c21983eb17cd0c6e0b88c1285bf0ebc2fa82df07560c6c1d487528abf157c3e7c03513ed1f36721848d1c891a9e45c86010d4e17da1d3c8a7074e27e2247ca070a02123a2bcc2b3010a15e208fc2b502e6050c08f458d9b4e36a4373858c8ea300043d1877d0ea1018e159806900c51f2e2ea89fc879f14041e7470780021c1a3e4c2b5077a049c08f47c78566029404280628c5f17544fe45bf940e13842df458b8b16281a2e1c2b50b851646215862e8ae300042b8400980121642132c26304c90d6600283588f8b281c4c388b712dd128615a84a08947128c50347c386ce29b41b4405f80be02541b247bb86d628d41b247a9953e21ea0b2c2b9085604fc0de812f02c91e5e0c88a45032503ae07580ee81470adc05146738ce627ea269c4d3140d132e2658a0689ab13545034747800e1d1a33ac67513f519de33b89fa865f0cbc4ff479580021d423c9c2bd12ad14a61608528819303244fb4791906a27fa3c7c83113fd146645085188503000414045b3811a27d42d9478d906627fa1dac2b5023d0cb619689fe86630cc44ff4333866627fa19bc33713fd0aee15d83b48c6b0ae431a478b8566018a061c0c313ed033606689f6818b03144fb40c7818e27da065c0cb13ed00b6158802c836b06d44fd42c9800a0b223c4c2b902c9129e15e84a68f0f000c02e446d88da2812233c467140911ae2358a0488d311a450245f7856a17da139c00704e511be2378a048f0b0b044ec478392ea281a3bcc00913b91db64b68a068e2f))) (q (q (ReplayFast.packedGroup 6 0x173c4fe426d8bb6151201fca8f007e046414c40a98152175c4fc41a78f66069c13682ae886b126c21a8a7e952326ac3b64a8f93f203cc04080ec951b310462181d303b60a62545c08b06c12a260c780bf03212a1e10380c104152a060a5861b083529fe07b80f9142129ee0a6829894f3024c04482048adb281c4d5856c872f0e5c3cd863294eb037c1f28a03174d29ae27189e6865b27fc535832c94df27fc03a8a2b09e229ae539832e94cf139c19749d5911e0e9c43d496f93f604fc0de81b4926f0ae4157493395421c5a44cc8a911d51d16144879d0f2915862e789fc88c3118449942d98ac230b44fb89d517261d144fd85e9143a0b623e6c46111321f346b38d791ac224da171c561185e27ec60d81c505c630dc625485388c225ba3fec4610ff9206e44c885288a31f3444c84508beb11842fa459f9132167a367c5611035180e4aa86028873255421c42df8ac20b7c3678cb0888f2554223483392aa20ca1d4c561075129962b082e282e30b7c2b08170833f15840cf444d85be25542b0844d1b2d0eae2b0895505be0eaa3eac56105be1f522e2c56105be1712219c2df0ac225542198d7294af0b7c2b0874494a70b7c2b086cf1955293e2b082df05b1104e2b082df08250f962b082df07c9037e2b082df01bd11062b082df0882321a412c00b1049218e230886289cb1184272480188c220023a9c4610ea51d26230874890b31f3442c48578f9a215a22cc89908b1116e44c8dc508b529363e68df094931f346f942898ed20a244ff4a4393ee03d401980cc9483051c1da4a3f85520d8251ec2990d660a1c1fb4a37831e013c0ca480f93fe0a4c40787590cf1032e0658a25019128ce3be89748f1b1e3c55b878c901f203440782929463122c0a282ec945b2814249817508c90e0e648824519250dee1bd8383142128ae4ff807509e20cb2513ca070d5a26b43b64a239356186c37145ed977e17b45de431b93fe36042de831a88d3119c5418468944301d403b8678943f27dc0638a2d0195277627889dc92db352c6978d3692af118470a89df10c220043a488238aea1ffc2c98a1e8dbb1b7455786da8f3b1e643ce829280171584411800b038a30b2005c3a900151f365028deb078a37b22b0cbe1026a2f8a230c7cd14090b7e16f89d513ee1584230495592aa25b44ff48999b92371c4ab889913ed287e74183c6943b1a1460d4a1b855628662448416942f00c423b8a158266063a2c7ca070a02163a492c927124a0aba507c393072a2842468c1bd11a1283644787a88df3270c37c82989417080c2564a0985460dc43dd4a03977e03ec5de4a0193ee10ac21486b3093600bc43849f58082228c4fc4973910625ca05cc0bd01720cba4f9c04313e300c401649ef8f621ecc2b0818f08f119c614282a705010e460a68391053115662ac89fa8427084c33849ed8d66152a4f5c417083e0a8c4f4c0dd053119f64fd867d0c1e0d6a4a8c4ad12a124de6bb8d8f1b3e24da3b1c4ad055e1d8c3d946138c261eca4f3c50309ad01f603e806493cb01ac3e349e388e228424f0c341067e188a499ce1510c224cc4efce230859277603a89a293b704fc215854a93b3324437d8c9286373624169cd9b1b59037e16980df0635275e01a855d01892756230803505bd274e69b8d4a8d2f310434b8c429393032402680c4938727fc03883750669071662081c5188527066d383871b5126fe14c88b5137b00cc48349bb883629ac20f49b99bfa383a4dbc06f0d650a464ff876913de0a424d8c08d0db506964fd82d10c3606924d2cc6918e119de4fd860f0dc6088433b49a38266081a4cfc0ef0232126a4cdc0f513f106e60dc86e49333324437f8c928c93369c3248da8837307840dc878c932307fc0f8878c931b04cc1fd49898ba207f433c497f8552105a4bbc60f05c925d63ac8794893312644fd49738ed2069a3eec07f01451f6e3ed8abd0fb925c6620868b188525be705842d10b6384c711893292db33d41448cf692bf0a1414749579b8e225c6e4495599ea1da467b4923884e248a2fcc5f90bed06960d28676926f214445288531b7e215c22c893692a702341b046ef8dd21bba4a8c2af075a1d84309ca910f61043e375861282132efc5de8109021e0a624a5c5f7052525261548622892b12541f746ef8dde284a4a1cd9f1b610196032878a927712242374775895a0abc3ba87e0926f216c6f989331c02384c711493390c61d242ba87ff080a164c2254923884a2842490c6ed055d247e6388c8492371eb455b87ae922f000414949158c1e1bac37149138ece069e3d581a70f65244650284770c51243e4ff8767132e19e2485c55d12621eaa484c9ff0b3223c2309c6130dc5158e20b8361029602342b1484b855a212c1b044f389c213ca483c191148e065a37cc9ff050e0dc419b46f3895a1be437949058c861904149490382da0a3a308c61113fd09a613489fa8c7b18f431d829292030ef41dd828e91f700c433548f9824a23d60a283b48b2b27fc2ca899711e123ce31d85c291e327fc3b3889091df0abc25687770fc123b645888b3052523ae3ad879491d31b9455486e091bb1d643a8450f916223720e5c5050a1e1db20e3c1c70396149a472c913122a0aba471c75b0ea1238625784f280f301e44fb48df89ce13ce27984cc91bb1d7c3a8454f8782) (ReplayFast.packedGroup 6 0x5a602081689527207454943c187820be4142870691eb0f3447a478d8f1a27fa58dc6a10bfa18ec2fb450f900a143a1c7c077071d0e7e144839e8e9b1b3c3a64821904227da58cc9a90ead2c5e4c58532962b26b42994b1387960f341474b118d4a13320a7c9cd029d2c3e2cd8767132e20e2586cdbf08b12c2e30a869d161511f623e842507f92c2e30085f696131a0433a42c38d3e266a054c0a9058627da583c76712152bce4fc80ed145203ba2eecaf3148a1772582c81b10ad177625f8af3024a12a457e89fd0b9e17744fb806f019a00c42424169814e05a44f84b038826293c2f481c518592c0602d8061041529366d6859f949a36f42cf435786ae365257fc091012e082a57ec0890126082a538c6ab0d520a4a3eec021003e006433687dc81ff008400f8bbf177a042407f89f70bda27e20bcc9930f09058e0bc816301d91fee6ab8a711ab111463fd845086a30d446ca4afb93f20e8c02280ee95f327f431c87310e2d2bde6ff895695e712a425f8af5011e081c1278af295eb18c4579c9f70b9e27f23d0c80b05f627fa30ec7a10c39134e503842f14ee134a578c9d113f92a664fe8a990e2d2bbe3708aa70dbd032e06589f695db081c047820c8723369c1c88da895d731f43788c85193529b6245841d14da040a574c4f100ea084253ac9f7172629d204ac0950f852b9e01981c103312a6e54d887a8fbb126c3ee466d845a19b2572c4e709ad046e20b811b083d2056408881505252b8e4fe85d905252b8627882870e250ec607b80f90762126a4f1c47513c5179e65085e718fa321256fc2a505f2233256ec3cb11b52b6e4ec8999055d07664fb8285155621c20eac1d503b228423c5c0870f152aae05280a7051d29a65248e0092d70aac3dd48ab8e4224b43c24855910622ac56b45e180ea19ea25ec48b082d040e245841e800f178426184bd0956147c28e89fd14d204ac4b2896912ba001c08145e193fa173c4fb44358bb61764149431d93fe0a1c204410382da0ed40a584770bba17542ed85d913f222a431383fb07ea290418e86b3084a10d42f086dd006628dc04681930206012449183a101dd001e4b5896912ba001c4fe84ab097a130c260885511ea2aac4fd485590aa2b2c56cc07500ee224251dc0e7147603a247ac17311e92b5e447888306652b562ed89fc955727f44e88a9e94d3001c15a89fd095612d4260826d0baa176c2ec89f9052621543bf499b935a25e2434c2ad0f751dfe3d187950ef61dfc3dd48558bb60ad42ec82930b9e27dc144875908111da61b38a6906c91786565807500ee27fc3b48890881327fc19b8a2f06610cfe143829882a7022c1b34079807a03aa03bc07700f1053e352898b12f103f635689ab12f1013e00183810531001e02789ff100e0ad44fe85db0bb20a4c00384bb11b9026e01e80ee800f001c4fe804f13a2147428f84ab097a12d426184c108ee27f42ed82b50bb20a4c2e789f713fe201c07e88a90ebe261442a814f13fa1a943af88070132026c09d831d028a27ec4408869029a0a641278a36829f224403b8aca81fb27f42ea89f90b9e27dc2ee80fd00ee053c352833f0132026c09d831d028a0fec4fd814d02b21acc2128881093628dc065824d02a50cfe093816d076903f64fe85db056a176414985d50b9e27dc2ee89ff100e04ac1fd83f502b21acc212876901fa10ac04d84171122262c318833f0bc103f60ac89fd0bb60ad42ec82930b9e0ed4520814b063a1024356846b0f4e000c4fb89ff100e22444c5895d12b618c407e879490ab27fc3af880710aa105a434c42110ab0ab43b9c7a30f29054e0a98a10829f27e44fb801702560fec1fa8207029a0564359842b084a092c24d8a11029e054c50f8039052203bc1a780eb052a099c13283450baf051420b433f90aa0df41a2833f1422039401f40fd8db61b8c04681df0df608f41578a110ee6053c1b04007809e147428f84ab097a130c22f844f13fa176c15a85d9052627fc403879f11061d64319847f1142226c07e838506fa21a450880070bae22643db8aab0f65175e09585d681fb03f44cd45e193fe220c2f04ad3811a022c2a04aab925a24a4509499b8256175e1da840307f509ce046854081fb27fc3af89850ba1013e4fe89d10a3a147c25584bd0986175c23b899b08be27f42ed82b50bb20a4c2e789f704da1e7c5698ad701322aac56c804f0bba173c07e8ad513aa2722027c2090d4a09344fe8771146e2aa4440804f04e52b66055847e95af04941da427384c609ca3c0c7810f292b563b885d50bba03f40728aa900720d3a569c9fb09152ade4c38978933711dc2eb89fd13a2147428f84ab097a130c55b846313352a4e45b8ac0836b27ec0da8a29036d266e569899b0b9e27f24cdc99b15762b544fb803313fa1a945494ad5876a049a4cdc99b076a2aaa569cacb13ee173c4fe4acd8bba1dc40654acb824a2b1e1278206958704ac1fa4ac18f3e23aa55fc63f08d52af61788a10957707540ec80aa956f05b4235425584aa081a559c08d01dd2abe4478883065d2ab62ed85d90c392a7e54f89fc9557149c09d4aa98b9e17743b880cc954b09741764aa38baa27e22ebc0750bae27da4cdc1210a4d1dc62e785d5133627da2b8c7710ae12a7e39888808e471c743918190952727f404c8145063a064c44089fa8baf)) (q (ReplayFast.packedGroup 6 0xe046d44b2b83d22f6a3cac5e9143a2c0a027cda71b52270402786488ebf1d7c3be87948d271a2c34982ae824b04945954bdd99222eac6494bdb824a0ed24c8c2b7055d08860998b2c84270884109426b84d626441574a61805e29825eccda706fa36a25ebc8490ad52e962de8d7e972b121438347ff8ffe164a5bec77b0b012cb627a898507e923fe5d28b9490a723fc224885296072e945be8b0295ef23fc57b446191fe11824abc8ff12ad1f3659688ff0f990b665be8ba505b1253e47f88528fe32cb43f842df96fa2e9416f4843965a210a2d4cb2d0b5105c65be8170889b2cb45be8ba5129e11323eacb7d174a1f522e2cb7d174a171252bcb7d14ad294e5be8ba514a5293e5be8ba5149d037e5be80de8bd32e942f44441974a2df42204825974a2092005cba50016319463d457591fe15d22c9c8ff0b252f565968d7697a72e946314bd1974a31825e7cb2d1af12f3627a84e30999092612481bf03292f2e44a890e8e0304cc27183fe8a2b1c0428a855494c300dc016442f940e1354530842e9793049c1da44338266138c1fa43ab974a2cb45be83ab0fe21fec219482391fe20044114bc7846631f2492c43b056e24925e2ca0705aa07a42424569993a31a43b74227844e15a25e1c03905cd2cde2858b3697832e945be8a57038a17a25ddc23d14211f663ec83ae9773228c5a24bb7940e261c5884b2f8a662b3c5974bb585520d925d9c14d01c20a625d8c0a108452ebe06e80d9032d04ee3b38b7e824304ec09083b4962f281c4038b16975b04cc21e47fb8ff6350a47fce6b0a1a39b247bcc8b0bcd073647f88f709d1071e0e381cd01552eae122824105312e9662b8c590d5f1abc4fe478f8f1e20ba525c3fd14960fe25d1ce0f16ef36b45bb4ba18b8206325cfca691c251e963d187a505252e7650385050b15240e0b7890297371f7c3014b998fe6114251cc36914720daa5cbc52705f60ce25cacb7d151a03fc581420d89c6083253ac3bf09c62632209cb7d13f22ea45018412823f04ac08f43e596fa0f9453a4b7d81522df25a3cc73190a2d1a5c7c68d1a9d263623b898c971b04cc59445898a0a0bec273853f150a16225c5c3bf105d1e3e35789fc8bdb27fc37e8ac50f1d0f961f280df0bda2ea25bfc9ff110617422ebc3d10556175a49bc08116fd219e1c08867126d2e26019804903192e1e01a87b0970b0a641438538951727dc07a8b62867f142c54542c9867e149c164829897070dd404087c285931acc1644b81875e326c6574b7f870e1f0a5bdc2f9051d2de617d8b7296ef167c6fe49ef93de0d82539c59116e527be53983628f9f1ec44f787ce8eaf1d5c3b64b7593ee287c066888f14412dce2938a0906ce020414c4a7d824e0fd219bc32f01220cda0a3c1470f910ebe4a783ae8c07253c30143eb929e0faa418c94f10610d2e4a7834a8757253c1d54433929e10ca1f9c4f102660fcc53e83f496e30aac2c04b6f93fe262c33c475795621d5a49bc93705312db614e82808fc30d9c1b283a7055a1f825b5c0b3014206525b4c2ab079e02ec20b452989ba14a25b3c3b516cb121429f4b6393ee00cc4384b618c2a1a9a17fc2ff101627fa5afca05079211aa4cdc81313352d7650283b716b711dc2354b598292108a5abc6190296185425e89fa80cf0dac03383608a5b281c403852c96ab281c4e688130ed9018e0f58307010e018a5a9c13108560fea5a8c73b1b29269664f85e70de226925a7c9f9008a03425a6c9c10c92000c3594b4b895a0eb42ad891a887b13c4103443b887610f414c43c5878a2812584c9fb0ade2c225a4c73114e20a4c30a86e48d33310434c8c42968f08cc64d4b4591061e6c3194b438d3627f45508a9e8ba7281449d8a550ba52d0635a8434967f1c6c3928a128d0315bc3408672967b00141574a199432122459dc0bb08411f7606c83fc8c6f01bc3ee45ff82f6060c31b85ff0c2a17c259cc9cd01f92cde0a484bc966b094438b472f8e321cbc38b4b338c3217da598c4970a5d2cbe5038a630ed9253e65e82511975067e4a7819f14b630da0cfc19f189d296e6208c43185e296c6164b2d9ade35b417f880b13fd17c6454894a8bdf17bc2f882ae9657078c1e68a40965301d4127820714bb29741024b27806a093c0cb48ad8f5e22b43d94b259106223c56b8123065d14be281852e92770f2449d49f382de27ca591caab05c12c860e181bf14212c7e57e8aff1602028a58ecc1b0e9a312c62681c5185a1d0a490c75901a61e52087c9ab0d3e043c49086e2961f36b46d7873b1b2a1fca56fc075040d298e17f880713fd21664038858839b07240e68526949332441208c9292ab13bc2944859930a215a417ca0709c6134a413c82f104e32446498c8914c631f242bca07099a2ad43ab481b9036216222dc45b10b110e622d8856875f0ebc21c43a98752313a4a7c19f18a121665248858889329247014447888e25542248d408d23111c69e468d888e34ea22ccdc108b116362de89ff0c921a44346858c8933253c24c4899830e2262519c76b051e153c56f414f900e053a518c895161d24ce49989fc93e7029c4f948f98f3228ca453c1731461212e286884a84d318e431f82688c231d6430848199032229a471c16711f1237640288dc919b22c447143bb87760aa446643b38a060eca170c00d05c1) (ReplayFast.packedGroup 6 0x93c3b38ad9148627f42ec85db183629946168c371752037c3a18b6714060b642b4850113f6177c72c8ca70322186c46688ed120a29c41498477105e17dc5e2816f033906466ca819117c20ae45a68c6698ff00c42bb485382da2f6a0c8cc1b14ca30b461b80df0e862d9c63e819f18ee32244d2800b104e0fac223883d180a0644348885298f7173c4fe4c7991da2b041494c6f930a2caa636c9fd0b9e27da635c4790f6504960b6812498cf11dc3804c6589ce0bec2be41538a0a054a269c4f5130a134a631c90518c60a4a251c1ed0945318e2b9873105a1263e4fc80a5131d112e2fd85f6861b0c3418c8366880b10142254aeb980227f2247c501178a123a48ac24d10e11a263728a9712291a1e5758c0489bb1a1c3448a12864f13741934c6181be1d0a62fcd4f18bb35945e848539a9e3594421884510a5082e27380750415136e26d8a7e90a7352c5e88c311b3e214a0eac38706fa0752626cdff1c1e38943a484e5087e0f1c2c985f51c3e10b2623c0631729100e2c384029803176421a890516c12cae4578b38932722745a2498f810e03ba37bca21040d14d65e98c0088af31a4638874f188d05865028457089e10cc0b0432793ee0c9c19584d914fe032a201c50f08690586502848b13fa173c2ea89f90bb227ec22b844f08be05844fb8063049e00043808a1708061bda0b0c905140a113c4fe8767168a122c4fd873108ae0584380440193e2011c29a419193ee280c60d8b93160631a45328c3707ca1d0c5b38c730e9e311c6028d2f1a6d058650289fd0b9e27dc22e85d513f2018c054848b0a3a115c246844f08be058420084031656264c4fb824f13f600c44f881911512011c1d8867316ea1a54347898e93270a3c2428280931f263c4c98620986736846d84bff81162bca0ebcc4103ae310a54ac74b0bbe30c2301cc690b8a2e6c5e386028f23220c5bf8a950f212eee6488c93048e2eea5e7cc3318812e8e5d18e1e964704cc2718aed18751a4e6208693188521862248e13085a388c4308bfe8c0f181c31a45d78026003c2eb49218026005459148318f3e062449045ff83121ac42ff44479062111a1a5c34b088d20ce41888328aeb0d2c419443f8aea10fa202c5750809210e5e7884297a72f3c6c74bd1979e36321d4c3a917a5067e0cf8bd287d732d41f54b67989a2f423f0cb67140d1da63b487e097d717544fe44cf899e281a3afc8b10ebd2cbe5978a068b131624503493b9276281242cc859140d2b362e78acd13ed2b86010801d15c11d160c381890e8922660c0889891c30f14470472984a21ca25dfc5c913f9166e2cd89fe80c702940314b43968627f2453c8a713f523ce35488b30c3223ca1ddc2f907752e965d2831a9767025c5d94b47968e15a25dec03301ea070401d87868887110c222849a8def2cac14745ad93f229fc37b8a108ad71aac2d687310ad501e64fc80f500f1294e03487c68bdf2efc5de85ef02110a6e14d8280936b01b42bc460394a6180a039c07301451b764da87310db926be4d78bea875f04d410342df85be0eba4d1c4e31345316e2f4874e8e7f37f44ab45af936a16bc39f86dd8c361b72169c2d308b13166545852687c700dc14c43db87b60f8c512c195144a064a171c2e317a12c7658e8bd097ab358c5ea4c5789362bca62ac7311531314e3788c9a98a327ec61781c50755313e2008c3498330e8c60c4a4787fa291c1fb487d90fa226c43d41d583aa0a62625c071053130ae3b087e50f612fd661589f88fbf1f7c3014bf180d61e2a2f7c0050bdd28ee51d89f897232fc44fc4a3b8116097451d41bf837e2fd247fc4491c250e36023838c8fbf30543ef45f39722306c2f985e9000a23fa614cc1b13f630bc0e28c289893352c6184c478ad208cc64d4c459b4e36a461fc37d070a2842606cd430bbe3032429cdb11b122c346cd845b149a214a61eccb307d510ee70d843b1c39219e1c3886698770ee43598700841b04cc1064a3f8a020a3c2428a3e9873312c5e845f3972227dc60d85e9160625c42f94c19860e306261ac081070e0d8a267c4e7099d30ce2e08c42986335845ea4c2b84ba0e221aec9f909f20d7453f8af2948b326c5224c298e8617a2613c1e903d60a3a612c061012e1da2611c3a70c65308644187a8983f00d43d54c1d9b4e36a45f0838506fa075260cc08706c129166a58caf075e34da104c209148a082a60bc5e918e530562f4876e8ebb369c6d489c110cd164e3ae859290d734e46a5486790d6219a609cd6117aa3622608cbdd000a2b6a607cc4118862a3415b8692981b352c3e6456998e615a2605c3af18e632bc2b4cc7d15d632142b44c099b362932603c98512f1301665783ae980717a46398c8494f70dac0338a7a9803367c42888a5160a2c3442d8a691c26388c5ffc74910452ff6045876497f713e40ac836a97f327ec398867c936f287c4fb8033136e032a5fbc30515b91a0634089fa974b362c6cd8b0f174a36b25fac24d03212fce0408af28def096c1a745158dee14525cacb95051d2fc60458a3a9587138c56141b98dda06e25f7c7ef0fe12fb651d89f89623281c4c58b1097d71ce43bc4be99afe2e625f3c12b07692f963588be38c2a17da37ec7670df92f2e1868327085d1e5661689fb14ae1e523a9c7531045166e2cd8bca97c3270414c8bdf9b4e)))) (q (q (ReplayFast.packedGroup 6 0x2fd6098863101c20fea07ec0fd0baa173c4fb89f9100e124c031876b056a10d447c85d6925705cc0f4814517cd175e28085d681fb03f444188070512124c5a2879b08de1f04635453b822e047417340fd8d5a201c4e68bf504c61c5c128871d0e4a1c6c4c980fc835327e4031828f000e03cc0408afa81fb173c4fb84c3095612d426085d513f2018c0d480070ed603f20d4cc2500de03cc0408aff014503f62ea89f907462fd41318883096a0114144849301fa0f3c5b480f1055604a414c81a90f360b9c179853b0f6503f62ec85db100e273425d80fd12fa220c4038289168a1e6c28c85550c4224ac3d94bf58b9e27dc2ec85db01521754403899317e930ee1168c3a97eb130c25584b50982147428f89f9008a124c5fa83a3169e2fb407a808d18ce1ab440384bb1356053c47c84350c322ccc36f82c712d6048c5d54c67879e2da41d845f98c1a17e203ccaab00f1318e4fc83a31721317e2498a2d08ca31360b9828e987704c431848f9917623e25dfc53315a2133254eca9d0e2d2cf664d83ea84031bec59e8baa83f308040fc853e8c57037c1f28ba9177e2e4a305c68d18bd17ee6a7862a8be3182c2fd85f08c5736543154c0d95da0a625e2c72d0dc51f366cd8d390f990886502822109152d1e50389cd162d12362468a04950727dc5c98412942b006c00c801d137d27666b28842939f35fc3f949b3940e0ee4280853e8f6b180c3ea87b490a700640388b968f6b1bc45cd47418ece10ca315cd2f0bbe34dc6b28843181917363b387aa8ae71d9c3da4499877e2442200cd430bbe2fba110c22113fa18ac3a08401140a27ec35489b30d5e202c39884991506117442b80d3056215cc56e862d0296214c14780630b9a27da4d9c64301a51006315874113f627f43988221100a202448280a910ae2814578880b08be117454c887915ba27dc0698063056a1854200828e90b326641c18bce90af17544fc47798e62094455087168e831d04110862b1016140416a8a8314091d0640382208c5708844038a068bcf227c4d987410ef108862f38a050322281c4fe89cd0d5a26b45138533078a088423b8a048bcf27f42f385cf13ed179e502862b089e0644503885913fa395c6ca8c1b14ca30b461b8c7d033e002c4e788571c16173c5c985d513f22ea42098a0305b22d9c6398b4718ee322c2f383eb104e111c2448d43085a36e46fc8e2d0bbe20f46538c050d22353c6b288430a6a30c46a58d2f1a6d253e1278a1490b328140c889fd0c56281c4e78859117222dc21a4857940e1ab44d586d50a660f14110462b8c5627f23e6cd4b182518ae5028191140e1ab42448a831cae27343158a07139a216445c88b7086918ae23b822110ae14cc56884770c5610b46fc85cf1b722d1445189f917521f341f98d7e8f9b27dc50185df172638b46a18d95185a34bc60d8a65186e0f943a18b6718fa067c63b8c89134a002c4138a4f168e0fac223883d0b52382c3468d4f1aca1f345e88d4b1b3e34dc4278b05129e29a45868db113822f7c0278a8d13b21f543ec4b4d88ee04cc27883fe96472f8460e8a9780660632518cadb00062f724dec60f0c6910fe4e287210e2d0f1e21f83c692970204077489989762ce2344c5cf13f906460c883bf08ee10ca0c9c12f07f203740c9459b8d5e1a942654529804e00a4075414783da051a269c7310d361a2221dcbe1183a26f219cc6f10fb1069e4c481a70ba1084e10986e283ab0e040ea4191940a064424543279b5a1162186c6911a9d06460b08a05110631b40c889fd0672134c281848708fe2a0c5a283a7114627e4045843b05f60c344f7815305520c841bb84d703da2aac193825708f614a221dca05032231b40b0888309a6243c2cd8a8308fe121c4cb833900ee10ea41cc485147e1f1e0f787c68fe30944521443b93fa2d1445189f901160e9c3b3824f03ce0494031843b147e04b411680a7006208442268b7489a72814541819118da1d9c0b0824f03ce0ce42698ad90d8210ee0f384d318ca04ec4fe81250a062d141d388a313f2022c031861f147e126c0b780a701de009c21d4339932627f2193c9970ece20e45188077064e032c19c837314fd1bae12b85288d13183c37586888fb71a8c5ca477598c627ea2b4c4ad0eea15bc3ed44df920a252a26dc905052604d42fb444d89be136a21dc47708cd067654b86e4832305845028c6d091227f42ef8d431506093c63e8c1b14ca30b461b89fb0ece067c0058db9168a264c1d388a31b2a27e45d480630a02280c06f874316ce31dc4138c89134a31ec5c982d90ad20fac223883d1c5a064403a84e705f616f45048b8305aa135c6978a8d139a31bc0f4868d0faa21e47058ca71a9e02a42ec88a9180a35945218d37108610ec5ee8d4b108a2e6c61887ef17a61fc46cf8ba51b6211642cf845b0892216c7098c4d08a211346348c0100021dfc147831918fd0646502816118da27f45a28c7b13262a0c0c88767132e2b643c888a313f214041d389fb0f3627f412780a914860674600889908ee0ab461a8c3a833b093c280882f178a05bc50b4191940a12246a1816118da27f45a288a313f231ec6bf8e2d13260e9c6dc8a83049e1d9c05481910a022a0c127898509a62f140b78a1683232b6409d8a43032211dc0ce84c9126e30ea0cec24f1645064645189f90152) (q (ReplayFast.packedGroup 6 0x2a1428f851d098612ac0008883100e2d042ea89f90f76048c2e789f70bb210d405485db0512093c57f879b168a308c4508361011a022c5ab823f0f36093c4418807117a15044d5897913f61b7c4c088d1041a1bfc3798612847f0ebc4fc89f7129217ac45a8bfb027e0a6424d803300761e1c0ab823e875f27ec39886db12ca256c26f8ad9075d325663789fc991b04d435c46178c2e137a0f1c24f0cda078c0968630977312ac4978985100e27f4441876718de173c5dc879b13ee27e461180a9049e2b645218be7098212d45428bf70552117420b8421017629ea497c1330d7105e649781789697328c50347f7900e3254503470795e2273421746d58f362d2a18bc6d50fee0c5a048c3d50e0d016e048805b06cd1a7634e8be299171b3c4fd8c2f186e3232638cc7119162692656c01f003202042938366811f025c047833085f30be415487ba81470dd404080f30145234623b8133116a05ac51245f188ee2342275c17b0be10fb627583ec995704d412880350ca2063a629cbf3020127ae4f581b4966f29ec311444187ca1b3c61b8c3918e6110462982de87970aa41e58b36867f0aa419f4c55920a3152411c749104517ee50389cd100e133225ec3cd097917166a186910bf50ce62e2833897e727e40798bf2995301a45634ca580820a3a650c2871169311e4fc8ba91406295a5e3c3b70d66263258ac54f16291bd637a86f296b728141db848b08d9100669784009047200441187ff13a21012404c7a1100e140426a459593fe20242ca4ac38efa23aa2f5c3c90979039e04685eb01cd2a4650386ad152102fe05080bf0369285e356876c9233281c4d48b54910b298c1b8840890c3149c20447f9849e285a080c9f90d66248c01d825b02020d3a3ecc87b0f471e8c21a4603972627dc4fc8ba91406180a22bce0b10c105e6442817885bf0f943678c3718721d0c2f4845718d2171416f8bc70fb11d7e28082ab18321daa36ac6ef0ff20c5a179c9310b9903f61db82f30baa27e42e789f70bb617641668b5b01fa1d7c403891909761b5462382b5086a1d643a8491985e61d7c4038b07074e17544fc80450b9e27dc2ed85d911060b343d38b5b01fa124c3568ca50556325c3938ac30b9e27dc2ea89f90152263c043877101e603dc07c80e70d66098448c4ac38ed60ad421a87590f82184a3afc2f30baa27e42e789f70bb60b2c16687a701fa281c6138ca1195220bc6238453056a2b0c3af843499530bcc07e82cd0baa27e42e789f7140e329624985d7188d328e281853e9943034c15a8c4699371acc1508420993304c421583f685e70bcc1db4c97940e261464b42f389260bca563c133158d2eee5dd82e90479325e45484cc992b202c4038c66991f1d6430947dd8fba0fd248cc9e31495111609883f507ee11144f1479392321e4a637c80313252cce25d8b3298bf04c4120820497d722f42fb402d814e00b25f3c80718dd2e562d48844957b05ac45a81ba848f27cc147423d9922324c1238bdd047a0bbc55e455f8e4a157a5adc9cd140e0efc4e68a0713a203f441781eb16ca07a45168b94960f1e9c441863284ab094412a4895912a2c1a5a7c2ad08410f7630c8b1a81fb0a2407e8a0707ba1e9c40388830c661f04309452d940e1a944e6852c963f281c352898b177d078e3368b1f0531047e0f1811e962b0a3c364811e8abb22542ae857a87bb2fac1ee49b184c626c21eec49313f20e8c022828905560f72449ca070d5a2c523f0c1490205157e449855e84ab297412a478582d62d722afc9c513021e1229dc0d9040914de1318b3488ab04fc24d4297864a055414b829087db08a410243dd9106323a1aec25d0a6d0bce0b58b5a85bb11e423740fd8b9e02a42ea89f913ee018c27183bf01fa0a241ae87a7020e2d943b58c4d105e0ad45f3812b1106114c09b861305e604a41fd87c112620b7431942f39106184c4fc804509362bec5a7808103360a6417980330f0d0d7607e85d513f227dc62f851d0a3e124c02283a30a76018c27183bf0512220c647810506ba124c14489f9008a0e8c4418c8f020a27dc613817513e10d7662683ed059e0f74238835d0a7e0cec1a98afb01ea325453f43ed89260efc2ea89f900c60a2402283a301fa317c4418c8f020a3134271846b09260a244fc80450746323c28e851f0a760efc22a847908e20fb43d5835d0abe14fc0168353090a1f8457d813709353256114851a989b05d46264c8f85ce1e6c3f6861298bf018c1d183bf008a220c144849308de317c23c810518f103765a180bb01ba06d2121c263126508fe4fb89f90b5a29fc0aa8a1e8453090c11f8298827b04f411448e383d2238a646c1c518712da62808b6898c727e4022825d18c5321e3968716857703e415d4c839c5a1d22640c13f020531ee479829298f30b9c3cd87ed0f650e6e03780cc852f0e6414b839a98db176c2ec8c78963f01bc58f4c6b89fe2842562c50114350b76562880901a6187416e4c6783ce141429f4b6583d207ac3b5463f83ce138c08f81a98a0a2d9207ec3bf18ce273440385d501fa18ec31f8289092602a421a8c6b0f4e220c43d8c6d059a00040d44c6d88da11e43e087b298d717544fc8493008a03f431f863b015217642328abf08f210d40008289110618743d5855f005a06a2633c5cf13ed3096441861d1845) (ReplayFast.packedGroup 6 0xa3c4418007184632b202dc0d70ac227dc4fe80bf098212ac25a8a8515e21e6c15e85d513f203544ff898b1106264c5a28c230bb602a42ec82e512060b0c0188a6100b61d642e8893705ae22a447584770f6e11ac309816080b727f44ff85d90152264c2b089f70baa27e4352890518020b5c079805b151e14dc06642c393fa0b0c14782b508690b964fc806313ed0b0e4fe879b13fe176405485db1326308c2ea89f90982130c0c48759101e174403b89370f16056206ac9fd057a17544fc856113ee02fc26084ab096a130c28e851f150a0b0c0c48187066e06040c381890f3617544fc89f702de029c4f88a6106b2264c3ac8c25195a0b5c45488eb0efe0b94191831901aa032a1acc16f0baa27e44fb840906e60dbc17a847308fe11aa19bc20905020bdc1478409000e309465642c38f3627f415e85d513f2035c2b089f70d4a02fc26084ab096a130c1408903058610244418993086a308c05482b50c820d9c147803113e21de406a88708413130425589fd18de22741cb832f066e082217bc4c305020dd40ac42f593ee029c0188a1114fe2452172c2ad0ef627ba16bc4770a710b0e05f84c30ac227dc140890313fa147428f8af106ea0dcc0038aab051e00c453085270bb208fe4fb89fd0d4a241411f42bd81ae15844fb89fd0d4a02fc26084ab0986147428f8af1100e207440f89ff08121f2c482837506e627e400382811556240c147803114c2149c11fc73111021c5c1288871151211cc53f41b9829602ec4a48a4681af02fc26084b513fa2a144fd816b047e201c4c585cf13ee035c44185db015217542ec89f902d21e6c4c98c2317e622640038137051e122c04381b515e6046422a40d7815208fc40389fd1316035c59c88bd117610d206bc23f100e27f406b83a71689035e06b8af1047e201c4fe85d513f2117422985cf13ee262c4fd816b017e130425584b5150a2fcc00381b90bb60b0c2ec88a902aa14e20dcc9fb13fa04dc0da813f044a05564fb80330ee2287a09bc1bd03820d8445a40d782aa2bc411f880713fa1e9c2ea89f908ba173c4fb89fb02d602fc26084b509860a0409b888f063202a44ea854917e60d9c003828f004a009c06b81bd03822dca06bc52501ae093c438413793fa08fc40385cf13ee17544fc89fb098212ac25a8137037a07045cb8071116a264c504413793f211744fb89fb02d612ac0da81b9000e04dc42941b9898627dc4fc8281017e2aac14780250cd50556578823f100e27f43d385d510fa11742e789f7131627ec0b580bf098212ac25a851d150a223c05489d50a922fcc2ed85d9000e05540de81c1116a22641b0415593f62fcc4fc81b506ee27e40da814b0f4e201c44786331142262c4fd86a5000600743b880330e1600ec3c380eb15e6098c16b81550372023437282e5073219fc1d6839d05ee0bd415e835908f90dde09f8225836a052c4fd8299023202340438225051e009c29282630a8e0d861518b3686b324b43774281810e248211fc59715e22a1425a84ab098227ec11f828108ba114c4ff816b13fa02fc261851d0a3e27dc20488c906ea001c1b0896906b201d4197436193f605ac3d3840913fe0dbc1b98375119217544fc8aab00ea0cbc3c5839713aa0a3c4fa85ad004a27e44fd896f08fa126c14c898716562bcc3c3834502ae188a1acc9f713fe27f4517835913ee27f455581b50f16052c14782b1004a151458d879686b317544fc428193fe0a042e789fc850327dc1b88408847f08fc2cb89f6847f27fc4fd89fd017e130425584c308120dd4003823f0baa27e211fcaab02d22fc4147420980d60566003828e817f2ee45fb80bf15e22a1428f851d096a12ac260823f04122ee44ff811108a611742318281082e108405d8527157627f4352800106b227f40ac852706de071c2e785d513ee27e4019803b07621e1c0ab8a11037e096c5a1870c86b327ec2b0873113ee00cc391810e850310241be89f6821f1c5c2ec8904817f2a1428f851d096a12ac260823f04122ee44fe86a513fe0a04088845308ba118c05f89fd0c3617642ed84bb17f502fe4fd810f074e228c44e806706c20dac4fc808d01160dc40e381b51356052c36d82630e160a6405f86b9130e21dc595410f93fe00042e789f70812314c4b489fb038e0ddc1b889f70d4a02a42ea843513f206d40a58b1b144a04d405085f70a4e316424d8715000600cc385803b049a09743c380ab021e1fb40ab877706b20ff2629c5cf13ee27fc1cb8075065d0a0654284c117720a041544bfb8d4a00044a48c8d09bd2ee611f89ff0509252635282931152180426f473588f211aa1d7c7350a3108264fe823f13fe082403a85cf13ed0df644685650b961eec4fc4209847e27fc26084ab096a130c4fe8af106fa27fc082828304122fec4fc8949177227f400c83ae97732ee414c437d86fa0cc25fdc5d513f92ee604b87bb15ae15925a0c9f7049e00cc2bb494993fa007c1d7c5cf015227dc1278a8714860a621bec0a90b9e17544fb89f9049e2a1c62c423f89822ee40828c95096a27f4542851f0a3a00044418807168217544fc87bb05120c7c11f879106fa2dbc4c585cf13ee176421a80a90bb61e6c6118361011a022c1d789fb17f625246294bfb917a2ce21d7c9fd0c821cc45a486bb126508fe5dc84c1020a325425a89fd15e2))) (q (q (ReplayFast.packedGroup 6 0x2144582885b10c60f1c3ff87491c46384c5348b0d0b7a36c219bc4f509ce1e0a194c47908cd0c8e2e489fc85ef30e43428b1c85cb19144fe42d79676105a161c75b0f010af6503869f135613a2158c63b17d50a5e49e8792852b326c14c429185562862140c9fd0d4a220208cc11907c6043a133c441180909961d3889d06cd091e14c86b31901089644e8552837336bc2cf41698d4a2ada09ec22d027903960178aa8817f272429340bd868a2bca02dc285017a00a2016c80713fe0a1c442402993f22aac147804101a1001e25584c313fa016c099800713fe02e42e789f6800f016c25584c313fa06e402d816914ea2a1423b8433025202fc25584c3000e173c4fe400793ee2fd4037829900d2240c05f89fd0032001c112805b150a05a423b8433065229d40948133017e12ac26189fd0a3e00b440389fd0f4e00a401382910b9e1754441829513ee308c3b88af504ce093c573834f0a520394132402d848e00bc0998477049e0664024802c848f173c4fb4225851e01a42e789f683732b1c2e789f6805b00b43e589f8832727ec14c88b5016e06d20b4c79b00b612ac26189fd0b9e27dc0c9805b15e227f40b485cf13ee093c26084ab096a130c03a8a87015217544fc8a430372016c4fe85cf13ee01d412780a90baa27e426184ab150e31620dccad718462dcc03a8ad70ac9064e33d8077158d05a640389ff00b612ac26181690b9e27f20b4c9f7017204ca09bc9fb02d6122c504870b048502e61278ade80b711dc0c9805b098212d44fe85cf0baa27dc4fc80b913f605ac245813701ea03cc1218123037104de26189fd0baa27e405c89fb0b9e27dc05480bf098212ac09b806517e60e9c0b483a7100e2d120b4c9ff06ea01c4199839704da0ad41478031049e21c209bc9fd0b9e17544fc89f7017e001c1238007032627f42ea89f9017227ec245816b0b9e27dc2ec80a90bb6016c05f84c1096a1474542803102d201044b7813713fa173c4fb80a90062093c438413793fe262c40389ff11061e9c4fd8289113222446118077026e032c1128787003a0a5a123c063051d090e4fd88b5053204fc0da40b993fa173c4fb80a90172223c12189ff056202fc26189fd0b9e27dc2ea89f90326090c4ff82811206130425a8a09017221d402d82890d4a12ac28e851f150a2bc407b849b048e02ac39881d11102289409742b180ea032a121c883017327f42ea89f90bb202a40c9805b051202fc26084c30172201c4c5824316de174403b878b056202fc05489fd0baa27e405c880700b60a241218b6f00ee262c2e885cf13ee17642ed84ab096a147428f8a8500620af41c282c30c4e100c45482d714fe11fc218841f0842052c156877312910b5e09189f7019a032c1268c3f08fe07442188297094d0b0e1c3812313ee00c424d81610532032c01b82970f0d0af64fe85cf13ee00c40c984c1015217544fc80b9100e016c144824316de12ac25a8a850f76045c123824f093d0ac614782b5000e1e946118936848f27f42ea89f90bb2176c31388a90efe3002121c80713fa17544fc85cf13ee176405485db0326016c14486a5017e130425a84c3150a2bc41408a0906520c9418f80cb01e6126c0038591051e22a401887310efe03144828b34817327f42ea89f90b9e27dc2ec8193017e130426189ff050202e405f84c313fa173c4fb85d513f2064c4ff82811206130425a8a0901521a9457880310e622204127823e817302e414782f7056a1f0c13687a5184508fe4fb8a89093621c2104c4bb052615143a841b9822e1eea0c9c05b102627f457885db0baa27e42e780a9132627fc0dc8565111e27dc127819283ab01c406541b98bb2204c35289ad01ad064e4fb84ab150a11dc14386270936208424d80bf000e0a645558b6282c30e140ea41598ed6091a0abc16b0be1019603d806482ab11dc53e40d7930e22a44bc40b98102021c0ac405b93fa02fc26084ab096a147428f8a8515e2035c2b0805b0f4e114c22e80b913fe201c4c5887d0baa220c4c98b45184622840aa85d90152176c4ff89f91316201c3d389f70d4a009c219813b080622a44bc81570bb2176c45489ff0ece220c4c58807011a022c3988c0112ee20c40d382ad125224b4377856282af0d9c077810f10960e1453f8831086206e42a5415585ca0b0a087c99f13f103564fc80f3129502e602d846308ba114c3d380d70ac227dc4fe80bf098212ac25a851d0a3e2a1457880d50562009401480270172016c0138029004a118c06b856113ee27f435284c10956147428f8af1100e207440f888508121f2c482837313f208fc62c849b04a2090c06840b98baa27e405c88831326308c08781550eb223e42ec88a911d61dfc15683230632105c2108acd01762e5a0aaca4714e611f421382f507260552087c9f913fa264c65685d90ac227dc08780f505ae100c4a4814b14122dcc20f843702c102e62b089f7081227f42ea89f905621a941b8837306de0bd40b0818702ae02e424d81d1033204ba0abc0d104c622040ab81870326074445488eb144a0ab406c8bb082af149c55d878702ae291c45488cd169e23aa06ac4c10956035440384090f960bdc4fc416193f215844fb89fd021e126c2ec823e821f15844fe86a510e203441288263021d035626084ab096a130c4fe85d5041227e417b82810812) (ReplayFast.packedGroup 6 0x1540754b4b93f62c840b581b48f431e84511ca63140d167650384e30772079c5a541df928e150451189ab0c3606940ef86770b3a24325adc4e7169f134400383c909ad1fbe6188bd50ff61fba34cc5f10d323042153c2a716612d3650384e3136523be2568513128e15bc4774b3b940a05ac4374b3784f62f142aa4b3582d6008c00f801b0916090a1ebc3d717b52cce2e789fc965f093c3604b2b8a9e2442568c14b0c362b161e48ac48a5b281c2968ad1168d0af627a84e1057a2c7625d8a06954f2c4c50d46818d022a9c5844b199b4e21946d4474585f61d121bdc477159107760ee837a95eb138c3c04a3993fe28e40c8425f84be0fba576c5450ad929fe07a80cf8066033a51cc2890cf10bfe17f880714fe28e20bfc17f03752b964fd8c2d0d0a2a72542cc711879205e401881713fe139c268c4d1150a14fa56fc03109012b3623f848714212b261df874095130e9c4518bec8f2b17dc09a85510d651dbe3ca876e94ff0dc44ff48e394fe27ba41bca7b084120d61d389d51536032a3a1c3d311c517ce41a88370ff6353a2f4c50116f10b6616c89f90baa27f216cc2d915922ea406f8b1d1512306c0e285e90d122a0a16ccac91752037c58e8a89185227f46168c1b0e8617cc50185cf05b12b262ea89fc850727fc1418ab0853b0a745b681230f752b0e1f287428de72d942e9460985120fd213dc7e90fce09ec30486f2956f126c1d882a30c452a964fd814915492ac6011801d10c227fa1b5c11702460daa54ecc3718712a5e0698b4493bb045c4ee4a8983ce329c605494593fe02ac20446a7856a1a9c2fb828f026a251253fc50d14c612dc5974a6b8042008c00e84e111d529864fc83b115e5178603b85e094b3123424589fb0c7219ca2e5cba90b962e4a36bc64516b9076e23b81db152d042e0558527049a042c5b146758ce61b5c33a45d7892e175a529cc89193d1a566a185df1891163e50382fb0b1d1a3e6208c430d1e1a54509492794c60bec59746978d321a5a3a2c50115c9030606080db0329183610c820a85370a0c14d444b8c1a112a1a7ce59069d19fe45d877d0e89115e72b8926886f12ec33f4431961a167c22d845687630ec4218843714fd294604585d513f1293e4ff84e10df12906375847b14090aee20483a107260aec199811d18950d764fd817500820d72517c5d513f9129e1ca84a6870f0dc41c38526945b16444ba802103a9289e0958017184e138c5764a17970e1ecc23c88be93eb12241e483ce86db0bec293836c894b140425249f38dc6077c36d49f1828a152a2abc55705e527b650388af176d1c8e39189f8932313d427884e313fe201c27446978d2e26445464443888629fa4f4c2a313bb0dc41b249af88f21234236436186c2281a4d4c30b03a9267e28082fb1411264e3828a88901b281c4068c9686c322a44c3836092ef12b42c049758b220cba449c4f509c2224a4b4c3b70916276c4fc8625048e126c4aac03b01a1252e23b8b5a80af070401d80f50066015c3c344838906124450840bf817e0cca4a4c28f0a9e2f22097c1bd025e06624a2c2850d7124fe5038807192d24f644185cc92730ab45b84935876e27b2497ca0709c20ee45a5479d8f3a25d247cc6af11f119fe4d4867f15621db2495c5db13f9249e6c4834e9243167c48ac5bd1b5923e6263876c81071abc352883080e7020c03948eb87720cba233ca9b10f602a444781d4865f0a6435984668163052c0a486da815b02b4058832e91cf08842364885940a0b34516486f940a122c1e4846c8e830a243a041bb84ba01140dd485388ee16420eac9f70936075414c48518baa27f2425c545140d20c612789dc904313e463547cf825e06f451247c7855621ba3e1c48914091816302892711cd19be003866e87530ea4620819f14ca306c52c8c42871711e449c433993ee00d41c54119823227e216fc33905bd185e0bd86168c7f18fc50347798ef227f23d2c6130f9d1e5e0f38a6a8883293c220479382f62cca133ca4f04cd1bd662a89fc835306a4503448f891e281a35ac81314c6201c65689fe84f709ec37a42b18d6a0ac21aec35d13f51e464588ac2858722c4161478589161e123c5c5cf13f91e066338a068eef17244fe477387a624aa375c3950dd5128e2518a06887f10fc4fe4753928a26ba09dc13b13fd1cbe1e981ed14810d86503878315921332181c30306c101960528064814701c4051419d833a1b8a048c3050121039e13180e68abf24d42af411f8786047a100c6ff04011c8e54e89fc8e1b203447c41e583ca294a372c2cd13e51a7e0c0883085ef0bdc645467f9632281a2f8c01d00322a3208ac023003e2a32088c111022a105a2b1cbfd13f1154e5ff89f88a8f094438f89c88a730974551446f8f2227fa1f1c3fb07c6065204fc72f13f900ae08a802b013d1196502846514aa11ba184c93f061114de50b8a0689d32efc50344b589e20a1449744ab9c3e395c3a9441d8842294420e44a788f6255223ec6831642129a233c287148d109e09984f114ba2eb220fc3b705321acc1438b4c87fb1a944c3878287c728dc4f4439d876e248c2a843998512184a1c3cbab025a08121c2c28507ed0df650389cd1026224c5678a2686ef22a45034367930a17ea1b0c06b0f8d03a64fc83a301d10d664e889fc85430a84598434f9b42)) (q (ReplayFast.packedGroup 6 0xf1447c42f7801e289a168c78514090b1e65383e50d9e067c4fc8ba9058e280c17b831d06961a6c61e837505a22c0c54f8c1a85871e7c40882c285a330bc4fd89f91752280c5e042bd994e30bc1d48c7d057a18ac1a58c8b05a10e1e4138386871b30f41a54387950a0d2a168c2d118790e1606f86ce86eb31dc63988f686e331f43788a5286d71a6c0c1863b0bfa1e4a18ec00b18ee209a168cc7719122692163c9f91752280c0b842bd98fa002c41688270de231a463a41cf983a073c0e88c4485771cc42e342b1959a152a125c3d111b5088e0a287c8843714044b4420193ee225c06441df93f6251c58441b1874e2bca0b4c12907f5053e03a84e703d22b2a09ec015001a309c65440cf8172093c09682990936033a02ac0550baa27e202ac05514090476093816714fa3284512411981c218c2073c21b13fd016e3e7849a80ab01542e789f680ab053c4ff86ad135602a44e685d50bb2176c25d84e700ea04f408c84350c3205a4054814f13fe046421a8619027a018c27385d90bb612ec2ea89cd05f61ab44d58055023a0f7447983bf0c7a0ac40ef821b026a27fc031805517e60ad403a84e705f6001c3ca829908ea11c407382c7040a12e4128824b0e2e098c2a080ab128a016c199411d8152053c4ff80070baa018c09e805517e6046421a82b500ea139c2e789cd05f61ab44d5824f02d6290454583af036227fc1278a8b0f3601d403184e705f6008c141837115622c94094828f057604740188549019a0dac07b84f909fe2084241847c836305ac127879b0c3222d414c82b9025a06c44988b6283632c9c0d884ad13e61cc459a416993f62b4c3988947120a137c16881a5026a011c077877102d21c5c1288255040a0804387421b86e20c720efc5d501521dc401d8af313620342073c24101c21b8c36f8385194a039a02ac2fb0ac601520d0c2410dc5046609e814f015217642ed84bb0baa001c4ff879f103a000403a84e7139a0bec2be87510cfe18445588409155e0efc1c9839506e60dd42a48119077e018c0038c4d03be135c0f4821b04b609840d0421b8052150407b8445093504664fd8ad30a02135c6138c990231068624189e308d904f60a789ff00ea17642ed84bb139a0bec3cd813d103a1d444ea8610827b088c0548007029e27fc3cd8a3500c6139c2ea89cd05f610d415a81a10a0a31940f3825d07aa04f40148771093621844ee807509ce15242e78897164a2b7c33541a1829e27fc11189ab0d5a27342ec85db0976139c03a83a707461e6c21a8619057a0ad403181a10e2a17dc10d8b1b0c021a9c0ba83ae843727fc35686190bee04d4127826300ea018c27382fb040e12e415a8a35139a27fc10d8375068604da10dc79b13fe21542048549050a0d941478c4d082a104417641a1829e0e8c05489ff0b9e175411189ab0d5a27342ec85db0976139c03a83a70f3610d430c82bd05f61b6c4f986e304361b1438188991336144c43a85b30b6a16e424e857f071a062c0d087b103622ae41cf421b93fe1e6c51a807509ce273417d821b02ee093c545838710aa1524245850113d2090c5d580a2843727fc3cd807509ce0bec2fb8717026a086c12884ad040a09041f7825118b10fbe42a840905120d021d7c4b50ff20a3a176c04105d90d063098a16857b1cc448284df0e2e04d412886cb04aa081438789f30df623ba111c14f13fe0e8c3cd83a70bb2176c25d82fb0d5a26ac4fd87310c36088c28281e716b5088e4fd89470e1e27cc4778677044624143be890c82d327ec2ed85d9029e27fc4d58169057a0efc30d84bb0d5a1dc407984770682207433f8712868310d44828794852f096c13089e283bf0d0427f834915e603dc24d89e30fb906c63d787ad05122aba0a7c14f000e1ab44d588830362157c0ef8063077e0a5c40385d517ce17642ed8899097613d44be870d075e1e6c21a863d0c320ac42fc8b37026a184c1448b2d07ee11e423a84710daa27cc131873113f6124407b80f9088620841f74491856a00a45fb43ef89220e941f7454189220fba14bc7a7077e220c0d8855f029e1ab44d5854102f6060c47988bd0c320ac431d85f9026a138c4038899075e2d144be8b370c260a2459683f708f21b5448d89f30c961cb414b86208a831c3421a41df8b9e27da0d8c70d0362060c21a41b18362053c38686ad1356173c2ed880711320ebc3cd843513ee26044be8619026611dc564824f166e285a0d8c14f135627ec2a081b10d5a27ec30d873113e61c344a38b39120a19dc45e81a503be0abc472891d14e90f8e5bc83e2961f1fd45874b3993f6251c3ba414f829e22ec45e8434829f201c0a784f51671053e1df80a9000e079c28284d7060a0c1c2ea85cf13ee2db44fd861b0e6226ac0a785db0bb21ab44a3870d168a10d448284df074e14ac1638047042a2e425b6cb6d16292526481894882d317642ed84bb139a161c136816896f304a41fa4b7193f20a6424d803701d52db62b183a716892c7e00389d1163d1bf64cb86fc96c711e4363486193fe0bec4304ae995421c5a48ac4790f651e463368ae88b8b36044ff87f5122914d62ef8d431a5e1a346a78d65108636542e28d371a9630c429a89d113f915a63cd85688b9317244fe422f838a27ea039c22f06ea01ca2bec79b103a1e4202ac0070d46139c2be404b8096) (ReplayFast.packedGroup 6 0x1bc441685750bbe20f42d48c5d1b3e213c6dc8b0d08b636246cd816b0f0a147428f8df914d238b46fc8e5908c237f42cf8dad049e10ea375c4e3178d0de650385d513f20e8c3b48a050dca147428f8501091605ac23b80a917e612fc4b5837916ba2894093875e897f12fc111848488f7281450385d50ed227e40b587850152173c280824f0ff21a4462c82f88887271c221432388f61baa05ac32305c502b64ff82fb13f205ac23b878509c2039c02d8029050a218450a81c10e2602d405647df98fa1f7a452c7b5009a31f23b4c5cf13ed1cfe3e086128dcf167c716873e8713365445283891b3d171e6ca884f108a367c2de8d7f08390e262e383890bed13763738b1909b90f4e2aa876882430f4c09048ef8bb62a5a458cb45074e2a240208a3e88c3255c578846089bb13742c64165940e14040ee85df1a5e1bc46a18e591b2a2e0469b8d4b186236244528d9b086236b44e0824f169a26fc0fa8164846f350c18688b0846b24044bf403f93f209744fb871301160a6401f88ef014608d411b88f5874a283a477c9f713f21c4c0ea43bd877a27c21e7c3b9079d17be64283e50bde305a472c4e316a5236e38c8c86815f324c37d8c90815b0cb405680af120d23660b58a04916714cc1db850d023522c62ef8c5c87fb281c4d583fc915734bc69b489988021fca445c9ff1b0216f45cc44439116110a421cc1707ca295c60d8a9f185d01f603e88b48bdf04542f7482987462a8a172c79b05ca20a445c843490531a6c4c389cd1335208628689f29033352c3f8481798b608ca1dac7ef1b1105fe61b86ca8287050c0bf83b4901b1a94503480b838a305a3f8cc310bed1f766978b8e8bf30c342fc441d9a6e10723e7cc1718b510762da841c8c13182430945f59556034226aca070a020f2426a43fd940e22bc1fe45938b2638b42fa4799940e0ff4299881f115116260f385888b6f27e403f80f30b6d045e28083d1084103ae08b812306d1014e447887a809b2bd450340498f320b9201cc0a9007201240cb818d14aa2812024c04900a603aa01cc039009a03aa3e4c28f12061fe239bc47714091c36359870c86470c8c39b8b931102306c13f47c7900e25e22fcc96d0bf11a163428c170d0a329c5a187b2846708cc5c047b398d21b6a2e2c5c50b3d1ec63d0892e89fb22741cb44f789fa13dc508479d874e2d123cbc9f701e60e6a3cac73b1b2a366a139c0eb04e603ba26fc5d513f9004e03a8a66801f2814009800f02da137a3c9c9f9014e2dc23c2c4770f9d1736245893483bb0ee431240cd93ee033410080350b99075e6208c4303ae0774546477d86e231a4638457f9a6e15fa3bac24f026611dc3b8c16b15cd19be0c1817b11da129a1b4c36314ee0da22c5c2fb077e19bc2c543df8e2e2a643f84103828a23d41ef81028eaf18e45fc474b9a721d2a3a8c05513f9129624284a4886711dc21944cb9016201c26545c5961e17123a7c1450a770bf45bd40e181c214ea3a6c48b16b10b963ad881882ef05dc17289fa8e6b11dc51b45fd93b20e242f945bb84fe2b9460d454f985a17f220ecc5d0bf20e263fd8d4a843f35fc4148d80810b27e40428045093602942dd40798a9e0552025c9f900860e2201ec9fd05560edc20e821f0d6612243e3873513f20e8c01e804b13f20b2c2e7807913ed012e17380a900951b6623b86d880a301445e147358baa27f210fc21f0baa27f210fc3b70a1627e41d18a1b13fa087c2e780a9151e27da38aca0703ce1042389c9f901ea2552386c3b7149509fe13f8c3916ce296c56146fd8d362a7a36fcb9b151a305236dcc5b17021504367c2330ced1b2e0e28c388d8b071460a441d8912107214ec29d05310dfe39a8c7886f322d41bc837f16411aae4fd81c703691a9e28082ab18311a3617d868c8d230bec2808c2716b5133e5038501099d1a3628181e716b51a064fe88b1116610d212fc3a504bd17b6503877303ff12145a641f183e207fc2f64525874e22742f444158ece220c3d941b7836e27ea176c2ed038e06de0db8525027e00ec29342ed93f60be43dd828f082a0bb22b4c89d0ad119de63e8c148cd71cc436d464b8baa27f2315c48b157914fe02a89fc86930cf41a4853e8c33321459e46178d4a001c4e883608c23235c46c857a8c03201c50384e30fed037e06f8c3916ce296c63045fd870a30dc5b38ae518363182117c3e5182e306c342822e870f20941c3438d89f213fc41383710719042e08589f682e30e140b845f99ace2f422fbcd6717a517ce6b388428b8f35945e945b98d2217ca2dac6911aa116ce34685f28aff1a346a843eb993a0faa2a0cc9d18090ea61d48c748a270ea463b400b8752002a0cfc19f18e913fe0cf8c7689f3067c00544eb96061d3a1f2cb0318e509fe1f2874c84f30f9436740df81be1d32125c27f04f20a342aa879b0c25005600a824a886f10dc50344df9656281226bc817140d134635586a90ee911060c4879c85bf110416f44a78312185a24ec6b109d5126623b8a0489231bf44ff447d8d0227ea17fc81305fd0f5e0b683d68897126450244458b9e27f21b3c367140d0ff61fe8a068887265445544119716281a1fbc1871019094e12984a687df0ee43cb422382ce088a1eec757140d07be503850503de0c1c268439f966a27ea1bac4d1140d0d2e459844a863b))))) (q (q (q (ReplayFast.packedGroup 6 0xaf46538ba9070a30bc61b86cb09fe0dc461e8d2f0b6616a44228e570ed207e46cf8db108620c6c34a8d370d0e173c05640f193f201141d1848b076e276c312849b078208c44fc848b076e276c312849b05560e8c02280f10842263c0a283e10ed611aa0aecdb9036e27fc2de8d951b02274404386fd057a329c5d48385185e30dc36584ff06e230f469785b30b5221145028071000e395c3b48df9085a2c140f78e0b10b638b44118e231c2629a45868db11b3e107434381f903ee0f044fc83a3076e122c312842915c2141c1de815d08a611c455581c683ef021c37e80710d4a1da405489f907462ea41c28c2f186e1b2c5f981f68463263c62641f99a5e350c2ef860a83ef27e45018ba9151a210c2cb8b9283df274404380710d4a2b54502800706d615142ec856c838f122c1db89db17e627e415580450e4e178c2d682ef05d20a620dbca05036e05ac4a541b7940a27440db80710d4a001c40387c5162222e421a41b78c96281403881b71c1607142168df913a2021c37e82bd01fa350c2ef883d185e001c72b86a50ed2329c4fc8ba914060e1461b86cb09fe0dc461e85cf1726210c3438db91c5a14d2043c087140a05ac4a541a38f6e2a4a074c299054620da043c62f1c5a021c4ff85bd1b2a329c0e28c1b1752037c4e8807103de305c3438a6509fe0dc461e8d2f1b0210746cf8db1071a16cc69b85b50bfa171c3b489f9140628140038e57038e05ac3788c7d0f0a11dc6dc843106361a5454a80450b2e2e6c5c987d5185e1dd4099841f144a020407981a301d1021e65381c518362ea406f89d100e21a940f78c170d0e29941c684ff06e230f469785b3140a001c0e38769162e201c28683b71b7238b444189f91cae2744705816b085a11dc31282d100b61e9c61180a90bb2176c5f98af3127e22d40438df9144a14d409382cb02b107264e8800707f9071e502816b129617540e389ff0b7a36546c08ca70de231f460d8a6509f220b469785751752037c27f8371187a16cc2d48845140a01c400389d107fa37e472b81c503de305c3438d37083a367c6d884390392071c4ff8a0500e2001c4e883fd0d4a27e423b876902d61e141db82ab074626443ba898d170a149c203808106c5072634a831b08b229a46dc86e6838f01c4502816b129606de4038b1e815b2e4c623880a80e317540388a05015a281c1e4854c815b27e40388a05140e2bc405686fd06ba0f2431f4071940e06dc5028307060a3134038894a836f01c45028a070792140416a410191061b52038cd95140e01c417d8d7f194e28140568a2f17520e1457886fd185e30dc36584ff06e230f415e876913fe03f42e78b93188e202c34385b90b5208dc6cf884f1a860c343d08db90a3a147c1e4850109163964697879b110634dc0548c230d2a0e246c48b0d1b36116c0808dad0b3e21bc6fc847b1c5a10c2080cbf313f2369c5ec8bdf06760cf40808af308aa108a038c0ad145e1da403881b7038e1da40568a0715e2281403881b713fe1bf451789f90a3e138428e83c90a02122c3b981f903920eec17c828508c6114c355840d07fd07263b48a05140e02b451789f9155623cc57886fd036e27fc280858b09c2267c498851d0a3e0f24245806303f207d40fd81f70d22313405182ed04b6111421a80e51402233414c8875046204fc3c481c913ae1aac28d8a0e838f2814503850113fe162c4fc899f07921da40fa80a30eea091a0dbc931140a281c51789f90a3a147c1e48501091611443b389db156e15743cd8b4d03f607dc05480cc80e3281c57880ad0dfa0af46538a05145e2ea41c28c2f186e1b2c27f8371187a34bc2d9876913f2280c34d8db90a3e1c7472c8d951bf201c46fc8a0715e202b437e82bd194e28145178ba9070a30bc61b86cb09fe0dc461e8d2f0b661da46dc8e591b2a03f46a185df171e173c4ec8b93188e202c3438d370b8e1a545828389161a21bc2cf84e3036e281c280858b09c227e40fa80a30fe506de6bf8d891b3636b44e087f280e327fc6c085bd0b52211458281b71a86177c0388b8f18ba367c6d88b0d10de167c18d86951a6e1a1c42185cf172506de28e851f0792140424586a712d60f041b9836f038e31340db81b504c60a5c0a289330ebe2afa437ca691bfa38b44ab47f38eea2f1a34bc63d15d112fe5c98c4688f7143c47984348733311c362407193fe0bec27080e70be204540388395149d01c63cd89ff05f631042f881150d2e2a340e388610fca01c456b839888c334dc34a445191e6143c21a440393a221ba0f7c5cf150502b60568a0502d6252a0b2c7ed0fd62ef449240ad82ca281c502816b0ed2051c0568165140a05ac50381470ed20f242ea89f904ba022c1bc804c815b27fc27081ef0baa27e412e80ac86f30c1c3d088b082cb2814503876902d605943fc84be82cb34bc6538769140a281c23d89ff06f217544fc8a0318362ea406f85cf17260f943438d371a86299427f8371187a2e3c34a83891b2a35fc27c8c7d0de220b42ba85df107a16a462e8d9f109e36e4586845b190a2bc41e4816b038a39642308e2d02ca100c61788a508022e943f9859f08922bdc22889c117be2342230cd2f194e1da45028a0708f60de42ea89f91406306c5d480df0b9e2e4c1f286871a6e350c53284ff06e230f45c78695071236546bf84f918fa) (q (ReplayFast.packedGroup 6 0x3cc068826301521c5c2ec863b0c7a187412c8459074e227c4398af30c26023423040d193f201144538aab01a1046e0fa80290d4a26b45028455000e2d544e683f70a421c7408d816b1409046e08d82630e2e176431d863d0c3a09640d7889f10e6184c18b88490dc106be4e689f90bb2098c38b863b0c3a02a440989ff11260edc02981af01ea2bec1af821d143506be2498456823700a40fa8a0500fe27fc1db83f708862d0c4e68813112627e402288a71556046c0d74461862e1b8222cc0531385115e4ed86f8835f011424981af065e27fa22ac2a1140910de2ec843180aa10da1fbc02903ea204c4e68ad507ee01542ec843687ef07d401485cf13f2227440980a913fe0e5c1fb8019003e00840ea43f7940a0fdc2458149126a14e4054811a86ab27e41ab835106aa18944ed8c5687ef07d44e6802907ee1a944d68b5513fe01fc5d4838513f2280c2e78b9301c613fc1b885df1a8636046fc8ca716860a2c56a8c3d185e20f462385a9045e1a1c11b8e2d0bb212ec705842d1b7234bc69b869508ad0fde4ff82fb03ea2734014856500aa204c4ff8893113a02a41cb89c3086221520fac5d503e90ebe1d789df0e920b941fb83c684bb27e412e81ed119e2aac02085b688a70e1427f88f70d36210a228c1c5153907d650389ff05f607d2224c2e5078d07d64fc89ff140e138422489b303ea028a224ca0500fe281c1df89ff09c2214c3ba88ea88870b2c338444188ee100c2334431877227e42808347069a0d0c3118af301ea1aca071c1c501c50f5e42f83d686270c4c1878a7c87ff0c6c20243f789ca0f961d9842c87c337f41d743db9a86177c41e43d7867a388c202874906350f2e224885c877b112470a43b394d221721d7ca691c290e266d08db286f3367c427436b9b3e36ca005c00b10590d8e27c882686c3002c413435d904a209a19ece5710c50c8e72b88008637395c3ff42ed9cb2218a174ce5910010b9672c87fe85b7273450340bf817e27fa163c76b14090a9e34d88da854305ac4a540b5816a27f214bc4771409004e00989fe802b0c1400a428b858e27f2125c28b0495097e40984d684b7061c22042318306129a0c4c189093907de28e832283df1d5c4fd41c98b12281a0e3cae913f906f6284825e837711a450241b78dfa27f20c0c14309d505c60f483d682cb06041fb414384fe0f9208dc9f901ea00ec06840e382e230e206ec5a9109902b6697846080af05ac12e8056810b1cb434b407f940a02b4014807f0b0e0b0c21a407f8baa0374071808501c627e412e80dd008a046c0a4848b0052281c3528987102622cc315807f07462fb2042c48b029205ac4fc81bb037a097402286e507922cc415082a70c560214467807f02b22fb40a182db16bd046e0b589d11295038e05687310d3600a42218aa10bb2038c32f86610c82198c482819d0c3a179c18b889d0ef61f8a071c69b154202b4014837d01ba1cc438b80290e621a6c35f8ad10339037624580ad00522274637879b13fe17540548aa10bb617644fc80e3079203740a48503076614bc12e830302360ab42c087ed02ca2ef40db879b005222741e4848b0a5e0ab42c081490a06046c4fc825d076605ac22186690cb2253428a8607095a0adc31582990082036439783cb051d06de3eb8047036d037601480ad0bb21e6c06e869b0e622ba435f819d0cd2185421a8667044906de2db862a81e320fc420866a815b02b40788a0482bb27fc0b587850eea138420f82fb01da26ca080c0310f2d03c60148c6f15420e7c17289ff0f3622743ba841f0042119c3d08b4d01db07d405140e3940e1a941b040dd920a19843318224815b17544fc408798fa1bc430c407d88f211b2038c3f11449016e1e08158807f11e40804029940a0edc0148087140a03c41e581490a16122c3b487e10c9627e402d88d900e2201c043864b13f203c40a48a050916142c08d87e100521da406e849b007d016e4ff805b02e605d46268aab0a7626d202dc9f9023614e406e805b01521c4a02dc49b00e60a6201fcb45074e02a42a9402980e227342ea805b140a021c07883cb0292142c24580710ed227e412e803f000e0f242f5825f0fc20ab4549802900e2016c07880870292281428585eb055a2a4c24583c902361f84003876913f2022c12e83cb100e10d45a280a9056a0e9c2b1837900f900a64ff832306060ec401482b5086900fe043807100b6281405689ff01da298c40e8aeb0a1627e4504825d02d605242458aa5073e1c2c0da8b730386038c2e7803e81db01c402d86a5176e1f1445c8434815b1a9440383670f8a22e421a407d876e05ac0a488cf13ce252403e83da80b7175407880870f36142c50283b70c4a1da44fc808b02d611dc02d825d00e203b450280870ed202b44fc40ed93fe201c4418c23015203b2078ca0501e205ac4a540f180e203c40e48a0481e301c44e6807101e22b540ae85d909760dac1368a9082bb015403840f18baa281407889ff0ed2021c05689f8823f0edc28582a308521d32078ca0502d6252c0388a050d4a001c29640ad82d61fe408f8075096a0ebc29d8aab0af1021e32580ad140a021c4a540ad82d62812043c9d1140a01c40038769036e27fc3528ad502ba261c0e487990a1a03c40388087140a001c0ae89d11c5a07246dc81b713fe16f46ca8d810dfa) (ReplayFast.packedGroup 6 0x17be5d4854f185a27ec62384208b9716b42e585b488f702044718b828843108450e8c0284430edc1d182ab0912286423d89ee80fb17bc4b88c0280e311e430783bf119601f431a82210d1601c2333ca05077e198e502847707e2239a1fbc9fb0b0e0fda330c14b0439197e441879f0eb2069a32cc693179e1d8461a80670f4211ba323cd950b7a302231dc03510e10e266198795071112ee49584ba8c57191c3a34629900e30822f7cba701be17bc4fc40ed81da107a30ccdb91a8634bc2ef81c1171e247c52285f28c171ea443d8969074e2a3a303c2f9051d17f64418564862b274c2f9407985fa0c5403c853a8b7f35fc2df89fe8be716f46ca87f108e22c3422d8c130be517de6a1830d0b3d0ffe50389cd13d90c9e2858d9b12862c14526832707c20ffa2f9cd9b149a17dc1ac85f287ff0ffc21645f391fe217c19e85f3078d0ffe1e583fe8bef23fc42f833d080a17ce18d85eb8a6a10b22f1cb0d0b860c6a1ffc33d0a6a0ffa2e6ce1f085911266cd8389161a116c52683cb11fe11222e4cb810d3208ca2e3cb0d0b872e7c29a44cb93fe11b42658a388b7f250c1b5835f0f990d862da83608b770ea41b045b78a260d822dac4510a2516b60bf85128a830f443a242338f9e08cc33b85408af32e6c2bc45a9913e1d4a2cfc5df0a1115766a1886b0ab914562108b80876b1d2c1da40d1973e0ecc068411b855a0da2068c51501a2046a2c4cacd05ad112629a82e9089115e6526874b076a366a2aec5df0fe115362ef818089f316f427c445394e2114a1a7cb3d10b20d3a02ccc6900b10ebe17d84d484c3281c0bd83ae810f0984283808688a309e4228825c82ff153c1c2817e8a73389464143239c460c8a174ce2305d114d67118c8281a3388c068452f9bfe383a290cd390b690bb671682ec867b38b419e451b9c5a1ff228ace2b06790de64ec83788a1716a41bc450993b2211227cc5f31099050e0a188f6845f1fbc2fb41819862362a02cc22f0301006600c805886830d042254461845e1182275c477140913962ea89fc89af1b143b742a7854e27f200ac011002906260c18188845f038c11743db888e0f6a255c38707b5129e3e8862c88a7114c14940e381c6097224ec01f003604fc2e644979a6e206224aca07139a09621f8c47707e2063a23dc081052911ae166846b0ed511c66ca85bd128511ae04e8aa688d317245d44461838a1eca22cc40108af365444544558de62812229c6150b8510c650384310ed9112e4fb85cf13f9110e20683e08883122436b4437809e250a218cacf0a6510ae4ff89850e79108e5768a068843050c64241d183a21e22207c5ab0dda2bba169cd950b7a0b4a206c7f51241100e2de8c3287ef143c59c43eb8eca2c52150c2a1140902564fc8081012a2bca1ebc29314e218540ce43cf9b36177c60942ff853e0bfa1deca05000e112a02bcaf11bf238b402b8db916ed07fe0ff8a06875f060c358856c872f2e6c3a5436d881a103c1fd43558b7a0d544ff435f98d227045ef86df06ab02bc524804e869f2cf436783ea862f0c941f942f18c2a0d6a056c0ad1b110bbe45487c685931d9c498855c83eb388c0fa42bd9bfe0ef20c0c2bd0592205c50e8180859308cc15ecc7d190a2e0442c86da84bb09e42dd414982920a6212cca07103a1f1211ac28f0a762ed210ec235051d07d61d984aa8383037c2e5827e837f35fc0fc41af9586172c630417584f2172c1c2415d850e29ba0a4c2a3059104764fc8ba91406060208dc31b078d044601489fc820704fc215842281a338ac3a44087874a125202bcdf9075d00a602b8c6f005101fe131871680bb274448840578baa015c014805d139a204c495843680bb021c5028a0713f2057202bc5d500ae0edc502405780ae28143ba89f9139a00a4409889d00fe02a44ff83970b9e11dc01488931459016600f802108cd015e4fc808713fe01fc50384e100ae125c502816b08ee07dc37280d100322ef401981c1023a0bbc17881bf090213dc22185bf06ea2aac0ac851f00b2248c02e842081a327fc4fc8a0700ae125c1e7850116d20e8c155836d01021aca02bca07010e28140b5807f08ee100c4ff8853091600a444e8d4314d6306c5d480df13f2280c2168e0b038a36046fc85df0f3638b42358db90b9e2e4c65381430516114c61e883d0b5203440a4850300ae0444123844104ba1ec2068c687115608dc34a8d89069d021e2ea81f5010e00a456a8813139a1764218408787ee318c0fa802900fe10b47058a0507ee124c1db8ba9070a27e450189cd1b0237e46538b43185e0af406881751382040c0038db90f162e4c0718c47045e38b427f88f7010e1a1c2dc85a91a5e10744268b0510b60cf41e3831b0e92388c5cf8b0d128602a41aa410382ea270406881f516860af46178ca700fe10b47058a0507ee124c01483b717520e144fc8a031b0227fc6fc810301a2281408d89fe820734bc05485971c5a22143148355172636e40718c47045e13fc47b80870d0e16cc20e85a9109a250c5828b0d173e040c1eb417581a207d44e68b430052204c4ff807f112627e41fb8045140a124c1db81af13fe05d40b9853a835f25bc3ba832e8207132424084b70205046e0ba81730a7503465a181f5005226b450283f70d4a0edc29089f91026273438e89ff088611540038b550236))) (q (q (ReplayFast.packedGroup 6 0x7dc6ca86f118fa280c6dc8851175217bc5c085f7061a10b423b84e108da11fc243812113fa0934055843510d22a4a090c1210066198c1f88697120d048603587b503921574435818108e20b4c323845b11fe0f2c29a851b078e164c70f852f08ae220c3b38667152e10d40d1870481db17544fc409b80ba140417d89fd005227ec34d86890ef2026c56289f50176048204dc9fd005227ec34485010136162c1e488530d361de426f89f901522a2c076412189be02a431a409b93fa14041e482fb01360d644e682d48137177c4fe8029185a035c3788c7d001627ec3448b930b6a0dc46538c3d07b6350c34d8b430ef2382c02e85bd03ee365460d84df13f22ea40548a030cee2a2c5c0830d0b3e36e403587b5039215744358181013627f401489fb0d12137c4fc869b0ef202a402e85d910f214041e482fb03ee2d844548c0104da000456082ad10d20dcc1b78c5905ae11fc24382f50d21026e224842c80d71e6c08a8669074a17a202ec9fd005227ec06b87310d36134c035861b0dba15ac0ce809b140a017204dc9fb13fa27fc441880301361904482861d0eb218cc41d846e813727fc40188830dd227f44fd85a90e621a6c0e387210d761af4135878d0612069202ec9fd005227ec06b806b0b5e27e40908147077e054c32284770ad6190430e8643102a01742708a6b10a61a1c4fe802913f61b7404685af13f21cc434d8bd7074602a404d846682a7035c4fe802913f601ac398869b0c36067435f81c6828f27ec2c382c3086901ae502812101ae27f401489fb0d3606443218641102a07b44fe8029185a035c3788c7d194e27ec5a18121032212241e486451a5e190c32088151b72306c34d8147024212241e4806b06b2119416682cb0d21051e6fc8a6b10a611dc02e85df08820ef408482cf088a02d42ea8b930a2627e45d485ef06e22cf45c081471b02054c5834147985a31f400585750b662e4c2168e0b13f6051c3da815300322a320f6c9ff1106176430e81530c6501ae4fe802913f6035c0c8869b0c86190409084890792191440a84770882138416785010b1627d417d815308d60f9c43d806b155d07266978bee8323035c4fe869b005227ec39881210322071a0dec181089106464fd86bf15a206720a9cad1108e212433541478a4231743a583b509f2100c36a412193fa00a44fd80d701d503c6078858081d722743cd89fd0e621a6c55085d90bb6048415381c70e4203ac4a68941028e21fc3f3887b0b022054420883f0575051e26987310d361bbc50983d713421dec2078976824322743cd87310d3624143bd85810e06067432e865b044903ae2ed85d9154222743cd84d30d3615a42f3840f0b561bb44d08b490aaa2df206bca0513fa035c2ea89f881af27f401489fb01ae191431c81470c8210d400080630f9102d62a780b51751035e4fe8aa113fa1a6c4fe802913f611cc06b88810b3a0c1c1828903028e1f2206bc9fd08e602a401486df0dce04841e48883011614144fd86a5000e201c4c58281038e1e74128847701d627f4352843f013e262c40385db0bb21e6c441876701ae09d449487e9082903ae1f78307060a12c426489030c4e051c23684cb090a064401880eb093d04864fe84730a0a054c09080550391054e4fe8721038e1abc2c54121879211cc36f86e70f3607dc17d8303011614144fe812106b227344e587070b36128c26c8321038e054c11a871f0e320e840de41218dbe1b9c0fb82fb011614144fe802913f604842e883c90f360bec045850513fa1a940038807013e2d143ce88a104ca0cfc1b9836f064206f4355412182421abc35086f3169d04864fe8473015200a44fd86df0ba2267c1e481f705f60c0c0458505038e22041288a8b0656147c11f831f056a07b40b688ef0242149218fc235051e0c7c62c82a915ba117416b432b811610bc2518bcb06420cac63f8234847f05bc0188871047e126c1d8844f0282152a379c32104ca23ba373c9ff0d191b7e36f89ff18de27f235bc6b70d9a071a36fc50503ce162a0b0c0490869046e4ff876708de058408d8c6c8bf317e43fd8c5c8ba3173c4fe447393fa00a439889fa87a7073c36b42bf811620e20dec16f01160afc0de846d08e60bd215fc48d08fe121c17a82bf06e60f4a188ca55031909d643d85d104ea188203cc31100f11b5e20e89d31286304c5868d9b0dad1b3e705842d0d9d1b5e52686d686d711c41b546db8bbe304a2d4c9cb0b511b5e22d88ff080b0f2c20246d5960a2c34367c85b173e101617684048d8b23fc36246cb913a200c31946b18a361ac22f1c5e3078d1b1629a89b90a36387c358c593078d101629a82e5078f10141ac83c686d7274c1b541e5824a07943e446ab919e2d3a34cc0a90b9e032a25dc9190bb212ea34bcabb0811187e30f87928d2b00c458943fd939a1d441fe4495892a3002063c9d5018d1a4e58680d19c1610b406844d7851226221e7c5d513f10e5e26b839686d736546bf83cf06d515ce2ad85728a63212429844a793f61cc456884a68b1b2a041ad404f93f6270402786490b1a006c2b7835b14b2052c49a44a78fa6129a345cc6104650f8e23b813307c62632343c0f501e625d233bc25d185a27ec52b84208ce322743cd8883100621ea334c99f0a020bec2f881d7181e14943dd87e5127118d64fc8c5912d5) (ReplayFast.packedGroup 6 0x290c5e34025804a122450240258a1a26ac155844b0016014404d802512b6259c02f802b07922812015c44b0132112c019824f0055017e4d5805f0a1a0a541e48a04813301d456c89ff09321d02015caa913f90096225824f05ae04b404c84af098e18c41e8802b01b600940cb409b940a001c2e9409983d6112c03482d7095e2a1a028ca0513fa26ac2258ab509ca27e403180990bae0b1c1d187c305560114173805f0a1a001c4fa83c9143203f4134813913fe0a6403a80510136098c0548712813727f40e38251155102663cd89ab0a1a25944b08ab509ca27e44fd8a05158a001c57c825110f2112c005806312b6259c04d846b059a1dac2a082b5013227fc57188830eb22f3437b409b933a269c4b089fd156a1f0c4fd8af90e4a18e43988a0515a20f2400382dd06b619342c2887f0fce1eb203ec0d90231019e08881b713f5017e4d682ab12c2259c225850d001601bc127805f099213042588afd15fe2c041b4807d0ba5017e502806f0556019c02f807d000e174a03ec7a7015220d2038ca75025210ca02ec52f0a7217343584029805227f202dc33d1286178a007cb0513a62c3442d8c13173e14d46cd8ba30d61002e502800b0d122e4a005c0d70de2329c0058b8113fa00a44fd8b43183631f4616825d158601f450180d70de2329c0058b8113fa00a463e85d50bdd002e4fe800b0baa27e2005c07107461b94005806300b627f401489fb168604cc53a84e3049e01745688477077e1cc428082ab11ca0db40b884850ed629ec22081db06b5002e03889fd005227ec06b8b4300b611dc6fc800b1afe01746ca8c1b14ca1a6c6168ca7158a27d435380bb1b72003c1ac80070a3a147c05a8513071a0dc461e85b91a5e10742858b050d9e093c099809b1619003e23b800f0ed624ea038c0711b72016c6fc800b1afe177c6a189fd005227ec06b8b4318362994653869b06b202d41c6883d00ba36545018c2d0a2617545d484451726050c3788c7d0bde2cf411b850b160a016c4fe802913f62d0c099824f1b72147c28e800708ee0efc0058d7f00ba36544728b2312862c3402b8d2f1b36274c36d409b9646250a038c9fd005227ec5a183bf00e2018c20881e90f92004424740918a6a10b2038c9fd001627fc02e88070f3a00a44fd8b4300b611dc1df88830e62140412784e314ea0dec5b7846f0d6e19142368c4f07c5016e4fe802913f6035c5a18c1b0de231f46168ca70d122e4c12e8ac300b62e0403e8a030baa17ba02dc9fd00b617544fc405b80ba026c1d189fd005227ec06b800b0d3601c443c851f0a3a2d0c2ca847713fe220c398805b0b0e0a4c0698001121e093c03181330f921b0c0b8890311d22dac512808d0235016e4fe802913f6035c005809b00e20d643e58ba900ba0e8c43c805b1b72147c28e800714062d0c60d8a65194e1a245c9825d071a30b42da8371187a16e423b842d1afe27fc6ca8c7d1c1627d428082ab0d4e0f9c1f4865901221ed44818521144a34bc2fc81cf076a142c224409b93fa00a44fd80d7001601c443c805b1b72147c28e80071686306c5328ca70b2a1a245c9825d071a30b42da8371187a16e423b842d1afe27fc02e8d951a8608dc2ef83f70a16382c099809b0c8a289469783d2813727f401489fb168604cc12789ff0f3621e4344876711061cc405486b7121e1e840698b4d0c2a2c2c0fd835b1186033460f80f3174101c64fe802913f6035c5a18477077e002c4ff89970ece220c398879b049e138c0998809121e242435b86d10d8619140c78b87183e01c4256405b93fe265c3b38595110607c44848599100a12440f08b48801727f455089fd001617544fc400b80160f043728501184e162a005c09b1bf2329c06b89fd005230b44fd8b430d3602d42898371187a350c378805b10ae280c2228b9318fa137c2f78b81061a01742de800b07b636542fb8ba90bbe07dc60d806b085a1ed4055855d10d6060423882d308720ecc6dc864707c214d428d83c700aa0b9204dc9fd0052035c02d89fb0b0e0ff43328ca7185a2d0c34d80b50a260dc461e8d430de2215c5018445172631f426f85ef17020c3402e85bd00160f6c6ca85f71752177c0fb8c1b0d0201ac6dc809b0f6a02ac6c0855d015a115c206847105a60af422d840481572e4c3da81c8813b350c6098d2f13a501ae2f8806a8137237421a405b8156017404d8501158a1a9c2c5809d00b502ae4fe85d513f1026e4fe850107920bec04d8359139a0b5204dc9fd013617544fc409b9a86329c06b89fd005230b44fd8b430d3602d42898371187a31f402e82fb0a0202ac18685bd0bbe306c532838d107a36542fb809b088a382c0fb8a03085a163c28f8db9021204842ea8ba882432e4c6a187b50392157443581bc82131e6c08a866881570b645ad409b824201742de85df1a8627f401489fb01ae2d0c60d8a65194e1a6c05a838d107a30b42898371187a365428080ab0b160b642fb809b0c8a0f24003847708da121c3ee885314d604242168df9088a2e4c3cd8e0b03ee31f43348db910a22c145d4885b0f6a157443581c908e20604076412190a227e2076cb0d0c8e1b12055c9fd01da001c65380d713fa00a461689fb16861a6c05a851306e230f42ef8d43183629941c6883d088a2e4c3cd809b0c82190c322805d0a020f2470582fb0b7a)) (q (ReplayFast.packedGroup 6 0x329c61e84470826176443c8025135a365470588a906ce27fc6c085bd1a5e177c2d98b95017a31a402c857f00d20e0c07980731b7231f41cb85f280d313ac4d689ab1c16112c0128a05156a27f44e68731153218bc4fc88790bb222a41b389ff1b02177c2de8d9514062e4c5d4838501c613fc60d814306c6329c61e84471a5e16cc5ca8413017a01642bf80cd0e2e09440548a8b0a1a01a44fe8731156a18bc4fc89cd1532009443c85d911520d9c4ff8d2f194e26ac2258a0317262ea41c280e309fe306c0a18c3d082602f402c857f135a16f46ca8d8106c6111c2d98b950bbe1c5c12880a915162814705850d056a18545f18133013600c429d8a0905322a343638c2d0c061d2c6dc85f281370b1445f818d02de0d6c29d81d314120a62034c29315260ab44fc8ca700d230b43638299141214ec3a784bc80d327e4697844b14062e4c5d4838501c613fc60d8143187a15fc2de8d9506c6111c2d98b951c16107c6978c1b022a180c3a58db90be500ae6fc802b085a04cc246806908ee04cc1db825108962a2c1f9859115c202ec0ea80a307260e54185823b073a0e94539406993fe35fc403806913f2280c5c98ba9070a038c27f814306c6329c61e844713fa02a401089c100de03cc3cb8d2f040200d43cd879d0b6630ac5f98b95181e30b4133841d128610e442d833d078e0c6c29a8b9f1b722c32034c0bb003a0f7c01987350db22344034816f02da026a015c9fd0e622ad431789f9139a1c5c12885d901522a6443c8a0508960edc099847701ae04cc4fc85d901522734398802508962ad4286806f01e61e5c100869900561e6c15b84f512b20fd44ea828917e602d2015c02b0f360adc225896313aa2fcc06a8047040618b425686150b422e1a015c0d9139a17ec26689ff0d6a028c1c98395074a00aa06cc5fb0aa227fa06bc0bb003a0f7c01987350db22344034835b1206185448b40cd9a5e1b946a18db9062902f60128ab5092902ee5e384f113fe201c4418bc709e227fc23b870d051213d44c486790d9a0e3c2d285830a46159c39580bb04ee0e2c146872881770a242bd879b12e60ce205ac0d5170e011c505409b8cc20d6a04acd2f0839021e3208434810b2e4c3bb8ba8804b1e6c012405f93f201bc04a80f3106900ae11d8922804b02a44d5844b005601d44b08ab512ce259446f824f13fa28141e481f7001600941b9836f00be173c0424025804a112c502802b0a1a26b417d8b5b03d607a44fe85d513f20be43e440858a4e31644fc8a0d1391017e225824f025a038410280b704720ac2015c44b004a093c01589fd12c2256c4b28967135a267428689ff001623c409d85e1110617540fe89f900c61e7402f8479125a24a4502800707922cec4fd8085156a21e44fe8731135a112c286817702da05bc48185d9038e121451f82bf00020aa43dd808d10ca089c5a44085935e021c3208561010a0ab412d8434810b02142b88434810b1e7404281870869021661a81fd14860e3c2d18511010a21f44364087956a25844fd887913fa1cc4225800b12ca2a640e385d9071e160c395872904560d6c33a86150c1e15bc5718571055d017e4fe896713fe17544fc844b00c6256c01588f1027607f44418767004a093c0998c1f140a11dc45f818f031a27ec0bb89030e62173c000879700be10d2042c7670702219c14c87eb1325017e2e082f0804b00ac01289ff0ece26ac4fe8965140a0f24498895b12ce112c28684e5110627e43ce841505e6069c3f68035057207bc302862517e629b424d8969048e06ac0cd8786804b27f4015896112622ad40128af90bfe094438d8725086a16c43ad88ac804b2ad44b089fd12ca00ac27289f905f624c44b389a7133a14344fd805f111e014c44d85d9004a1d9c2af84150632092c2d8877f167e0212012c9ad1b2a00942ef89ab089625840338c69156a27f44b2802b140a0f2400384e517520e140cf8c2f02fe31c465384ab0b7a350c61e89f913f634bc5c785090d1a31f448f896700be173c5c98c470b92274c3f884711b722c3422d8399072a27544478087133e237c17d8e0b0a1a3604609864711fe217c04d87e514622e6c22c805c8137184c144875b081210d42d3814b16ae29b41a28a6080bf26ac4d68965005625845028ab509ca27e44cf896711be143402f844b00ea0bec1e48013066627e422583e7093a2784311849b0179017e44a888313fa157c3b389310896269c4ce8ab505e6105412580350fce16c413d8b3f143e1cb40e380fb0c5500ae01589ff013626ac225802b135a34bc4ff85bd05f636042168df9194e27f401285df1a863654705850d13f630b45028b5b03d607a40058c690b760ea42ba883d172a02ac2e784e5172609746238c710d0a30f44e981f9182611c41698439173e0ecc29a86b11c3e26e46dc8646805700ac17d844b0a1a017c015809a80bf27ec5028b5b03d607a4055888313fa258455a855f0c722be438d85b1191e017a055c4b50f91026e22580291062130c150409989c604f202fc9fd0abe25844b28ab510f22be4571871b17c616c43298651123501466ca8a4d03720d7c44c402b93fa25844ad896512ce26b42258ab50c52173c5a289f9074e2f340158a050992112c005896112ce259455a8bcd158e259c225895b06f62b62015ca05049e0dec5bf8ad9126e) (ReplayFast.packedGroup 6 0x5764fc8ba91406038a090cb210241054e2ef8d431a5e36545c7850906f216f40df41478aa20fec1fc84f509ad05163aa81450409024e0498a790eaa051627a86af0a65004e0918012827b204c503413b82ba27fa09cc8830f3621ea094caa113f904863418a24823727342b2899e823300d449e4115900e10aa07bc0f7089a13dc5a74111940e009429b41098bbe317206dca070d5a009440389cd086102de05b8a05003e006c43c85d91152020206cc8a9103e10c205bc44b01b227ec07d8075139a0094356833710f202dc320824f025a02e459480e101420814120870f0a8a036c3b640b78d5a273406c89fb10f203ec03a8025066e1cc40e38251150e038405080b70a6e151430a8be5026a081412a81a081f72734356802500160f7443c8783103a207c2a286d3120a1a7205bc53f01b5028605b80a10409036601480d91409036e26384b9137500a6014844a81b3112c03a864b13f2124c02286ad004a127427883a31476008e011801f0036093c096816b040a0904387819281af2eec175823c81a32a6c02980c4819b00cc01885270c0d02ce22582d70d2a2ebc0cb80b3083103064e689fc817b0edc31240bb815e26644a840b592621fac2b9402b8372191c4e74025804a27e42ea89fc804b02ec01589ab089603444ff80750182093c1718c1b194e27f401289ad156a143405480b50b2e290a05aca0513fe16f46c089cd089627ec0148c69185e0ea46388c3d0b76365405e83db172a350c4ff8a05073e149c6c0844b13f600a46348c2f075231c461e8e0b016a0e0c31b8c7d0c3102d650289fb02d6122c6c089ff089600a46348c2f075231c461e81c51c16177c05a82431a5e28240d78b8f0a7608cc06640bd873e149c22582ab07461b944b5847b0179034606089fd139a009455a836702ca22e421a40c193fa329c4d5802b13f630bc05d82e3004a26b4286844b005231a41d4838718e230f469785b30bbe37e44e681c5183636546dc81af046615fc06085cf100e2d142ea83a713f2180c054874b17e61fc41bc8b0501ae35fc1da8389161a03441db862511a1035e6fc844b049e2a2c23880810d2503062258029026610b40e2824f18d2365470589ff1b0216f403a8427083a2e5463e8471160a305458680d1173e0edc23b877103ea18945ee89b917360ed432340bb935a03044ff85bd1b02329c4d5844b005627ec0148c69185e0ea405d8c71187a13944fc8a03070e2ea46dc80251b2a382c28685df16662e4c62384610b722e5405480d7089601d4502824f1486088206bcd43061a17cc69789d28183281465389ab089600ac4fd802918d230bc1d489fd139a02ec6388c3d156a36e42dd8025135a173c07e83db01820d9c0b288b90869030650289fd01fa350c22584e513f2280c5c98029194e2ea46238461061a36547058df9085a03046bf85f90a162c1442d833d078e0c6c29a8b9f161a02b41c440c1885a37e46a184e513f2280c5c98029194e2ea46238461061a16f42fb8b0510b60cf41e3831b0a6a2e7c58689431a5e177c24b40bd816a14ea05dc45102fe11a45c940b593f6122c1e6814502e627aa039c27f123e300c63480731585026e07f83830a29021e01a824f06222c9a042c9fd138a1c9457c407984ba02142a7406980de03cc064405b88ee253a015ca05194e27f401289ad1b2a26ac2258e0b156a273443c802b0c7219143208c1b0a8a093c532806913fe35fc03c8a030b9e17642ea87a3086a2e4c49f8ba904fe37e427f842d026611dc1b181430e6a063c6978575187a220c3ac85b30f4a1fac3ae8b951b721f6458287c110b607e402d40798baa27e2034c9fd0b9e112c03a89fd049e01a40198aa880d327f42ea8ab513fa273443c802b0c82151431c8645140a00944d6844b0a1a27e40348d810f3a01e40b2843480f302043fc8079195901a64fe802b0c72306c5328b9304fe13fc1b18ca713f234bc2ba8ba91356112c5018143187a16cc3cd85df082626b42de89cd10f219042a28a05004a3654705850d172a01a404089ad0b7a36544fe802b0c72306c5328b9304fe13fc1b18ca713f234bc2ba8ba91356112c5018143187a16cc5ca85df0a1a382c01289cd156a21e4320854508261e6c0348075049e1914502813308ee107c27880c1040a0964043408189e22f1a039c029185901a66978a0317260e0c079808100e600646dc8c7d074e10844f78b81055615fc6a18314805727f43988ab5139a1c5c50289ab0a1a00ac327809b076e01a204dc9fd156a1cc44e68a990e2e094431789f90056195c392871b0caa026c0548a051356112c28680b500ea2a2c14c879b0b621ebc48d87ad0512223c43a887304020cb449c80f901ee13bc27688e10b1102d65028ab513fa273443c80250e6217644ff893f08ee04cc4d583b7100e1c5c01586550c9e195c31782510896143405a82b903de1dc414c40b5816a11dc09989f913fa1cc438b82510bb202a454c8879089603d40198a1f111e1dc41ad86150a7a0a4a05acbc7048e13d41ad86150cbe0a4a04dc0a9089601bc07982010f3616c43d6406985461894214858c805727f43988ab50c5e27e44e6871704a217640548a9910f2281401289ad1b2a26ac2258e0b0a1a306c01589ab089627f43988ab50c5e27e450189cd15322e4c5d4838501c613fc60d814306c6)))) (q (q (ReplayFast.packedGroup 6 0x1b65d9870080cb07ac03280a500da139c00980ce83ef2c140fb421390b6084a0fbc85b03ed084e2e180f882131fc408489d31b0203f46a141f78b8e03e20f0c28b0895063e0c7800b0a590776005880d168d06060fb81dd064503e60fb81e10679032612885e5019103de07c80f6812706044ff40898112024a066c0cd08950826343844a840f18e42294023804627da003c3bf000e18fa055c0ab0895080e230805884030bec4938a06836700940d941ff80160ffa0fec00b0a2d063e0c7844a819711dc34380ca80b330b44fd8a5700b107de0fb83c683f730bc4fd802918d20ea20fbc31b000e0b920b7c16f140d02de05b8a0681b3036450340fb81f6281a012c025140d07d600386ce83e3001c36b41ed8976281a0f0c00705d9077600382e883b7001c1d741cf85fe281a02bc00700ad072600381fe838309cc50341bf800e1352026c007009901260248a06837b001c1a441bb800e17b20dcc007099d06be00387148107020c50341ad8c2e281a0d5c57d140d06a60038b4c834f001c1ba41a38bc2281a0d0c67f140d067618e8a06805b00b450341978412281a0c9cad3140d06462af8a0683130624503418d800e1e020bbc007136505ce00381a882c3001c247413f965a281a08dc0071739043e003878e81eb17fc50340ed800e20ba074c00705a903962d38a068183159450340b9903a281a058c8bb140d02864be8a06810b207c50340799306281a035c981140d01a64038a0680ab22bc5034053930e281a027c4a1140d010e45e8a06804f13c451e4007800e2812011ca790735001e00389f90baa27f2009c013066500263728aab02b2309c17040078896010c4ff84e705f6008c141800701820f2428087450f36093c004849b03d2013c03a80630152080443885490199008e2258023049e0022011c043009e112c4ff800707921d14060879b00a6225c2a481e91556267c348849b049e00c44384009801204fc24583c9008627fc225802900ea139c01389fd0d5a0094070802314d9014e02189ff0d22001c1e4874503d2112c55588fb009f173c4fe404393fa013c0048043018212dc262880713fa1ab4012879b0baa0154441879d093a0774054848b0936182c5798263011a0d4c0588416809f173c4fb40438012010c4448807004e27f435680250f3a03043cd81390baa02a42fe805511422fcc24e821b0a02098c51481dd021e2344046855f0dc209ec1bd8612808727f400485cf0182018c40386ad004a0efc2ea86710f3a0154054849d17e614042458773043603a41318a2901ea043c50f808d005e02c410e400f92620642004c00913f9003627183bf05ee019a004c9cd0012112c12780530086201c27183bf001621e4441800d056a07a409582f7040e01dc0338ae30bb21e7c3ac880f10f6184c4ae87b70d3d00362718007001e00340f584a4801f138c003800f0022129426480431106009c35689fb0e6221e4403850100020aa43cd887b15c60e9c30a81770a62254a007cdb9194e34bc616800b18d216ec2ba83a9004e1ab44fd873100a635fc0218807001210b42258df918fa1f2431c808500f2173c0cb84e50efa2e4c70589f91752311c61e8a0300b216cc20e867d0bbe04e42fe84a7114236546a18153009e16fc007406782da0352029c043100e140401389fb00120efc225800705f61d140f581e9139a139443c8883049e27e4029800105520eec57187a70c2a1b2c3ce895302ed014e0548883089602ac03a84e3077e0a3c072879b027214945a98c9908f20a2419289d70f55010e4e68d2f194e30b401389fb0e62001c00483bf13fe1d140f4844b03d602ac31c80790b6e15d4289877d187a16cc27182fb01ce01d42de8d81085a14043568df900ce093c29f8a990152382c5c984e51b7227e45d48c47140601642bf85f901ba2c1442d805313f20efc22589fb004e2b441488a33074605dc24d80431565014e6a185df0f36274c0768813113a15940298ad700d2272405f83470d66028420d405d93f6183c109400993fa1ab44e68879004a046c6538027185a002c63483a90012306c0e0877d187a27f4356887910a2064c70583c90896009400381f70172017422a874480bb34bc6a18b8f185a002c63483a903820e1c2d989f9035e27ec6dc89cd0a8a05842e7806b02a6180c119855d08021d2c238854d161a191c22d88ff00ba115c0b98434823727fc33d81ad031902e600584e713fa1ab44fd8731139a21444fc85e1049e0094320861502661b8c05c8205015213241ef8bab164a046a0c9c05513f900260c989fb0bfe00944fe86ad0e6218e404289cd038e093c38d80a9086a09b445b897912f61e8c4988a930eb622b43dc87b7001215520cdcaad00a5065e02a89fc832727dc2e789fc8323156c2bd4051949a1cec02840ed93fe36042388c1301d905be39c8518822b00a427181e7077e112c127847700e204cc3b881e281ab112c12783e28017002c225402793fa04941e480070896079c0c8874513fe201c2ea89f901521e740318a51147e11dc0b780270a52035407a83c9000e079c3a286eb13fe220c00581e70a06178408a8b2f0c3d05be003816f037506460f383c9000e31bc3a289fe831f002c406418d930a0bba02ec85f00b9060633c888716e905de35680250cd505ce45b8c0682cb11dc0998b791319) (q (ReplayFast.packedGroup 6 0x16c02084770566093c09988d10102001421481650e1a051c27a828902460d0460f8b7f112209bc138838f0b4616942888523071609f4637886c80bf024c026806913fa0b6c2258a0505a21f243d385d5022631bc054805e8127112c50282d10f9211dc02081070e190136225802909c61d0c04c804c811327fc0558a0480f31ea431980a90361015e014806f011205140308af2809b04cc2258a0505a21f2408386b8808f05ac06a404188961dd2015cd95080215346cd802a80070ee40dc89ff0ce201e44fe8a05194e006463483b9037227fc0d487a10272228c5d48385033e112c4fc8a030b9e2e4c0718c71187a00ec63e891f09560e9c4418d7f01da02a46ca842d0f36177c2718df91b72350c69780470bba054c0fc848b03762c14020804d12862c3402b8d9b1826274c5c080bb00062f1a023c5df1a86329c00c8c69070a067c1b18d2f0aea20f43388d9511061e6c01d8c7d008e112c5018db913f6153c0f789470c722ccc638847d172630f405d864900b21dbc0a98b8f13a62e6c58287f10802250c2a68b0d1b360ecc52683e10a6a060203cc01918d20ee40dc89ff03521e8409c88a317520e140cf844b13f2280c4fe85cf1726038c63886711b2a0e9c44180a91afe1e6c6fc8db9140a329c2558c3d012627e46ca83b9037235fc0d487a10a02138c6fc8db9013e122c514804d02a607e4582894300f1027e305844a8127016411b850b160a024c1c48b0d03e9024e5d4844b13f2280c6538b93003201642ef8d43182634bc4e9404d93f214041dc844b1b4e2f7c0de833b01de040c24d403b8896281404983bf009a0c142ea803a812723cc287843480ef060c0c38434808f17544fc402f93ee04941478031049e2aac3cb81e70a3a147c1ac802f00360504096822d0d82078c03b84f50952024c07b83b103a100be14c89f909360a3c555802f018e1e4a01dc01909c6079c61d89f9049e0454038813308ee08344fd866d0936085410b89470e62186c04f8047007615645c4409f82e217d204ec1e71006097c30689fe80a7093c006804d060a1f22024cd951a8608dc1b5850b03ed0066005801913fe27f401281dc806f2c3440d82128033329c01489fb0ac22e4c22589fd0016014c01281dd10a227e45018b43183630b42da8ba9028630f42ef8d4305b6078441e8db91b0200dc6fc86f10032027422589fd0016014c01489fb140a21444fc8a03175230b42b08b931686306c01b8049194e027c13385f100ea093c07d84b509e204cc2bb83c5006205943648790813f329c01489fb0ac22e4c22589fd0016014c01281dd10a227e45018b43183630b42da8ba9028630f42ef8d4305b6078441e8db91b0200dc6fc823704422c1404f804f04262c340568402813f002c02980371bf227f401281dd1b72177c6a1802913f615845c982db10a2078441e8d81194e112c4fc8a031686306c61685b51752050c61e8237003236542de8327182634bc4e9409d98fa03ac33b8d95170216f411b809d064d014e2ed89fc809321e400589fd05b6030401489fb0ac22e4c01286f1168607746c08a05006e11dc6fc844b1b72177c6a18ca7005230b41b08d2f0aea20f46ca85bd13fa002c2ea89f914062ea42da8c1b028630f40fc8019064e304c4e98b810bde12d41f98c7d0616079201bc9fd05b62034024401993fa002c4068ca70bbe00a461689fb0896350c1ac80371b7200646ca85bd02ea172c69785d50ac20d8c2ba89f917522e4c41e8a0310f200945a181dd183636040a18b95187a07e42388b0d1036084c024c053004a03640d9401986b2002c06087cb13f2002c50289fd009205ec0c181ad015200a41ac880d076e214c4fd86410f36227409e8019013e107a060c0c10895027e2258075049e072a024c00b013e012421a89fc813f002c09e80a90ac227f422584fd0baa27e4278844b140a0edc03a80ca80f32c341094037801600dc027c9fd101a07b201bc0a913fa027c0058a050ac227f42ea804f00f200da04fc5d513f100de22589fd144607fc23b880d06b213a427a802913f6064c1db8209145a032c0b1803315160c4c187824d04ae14ec52583f5006e248c0be81c102a21e1a03cc44b140a158402789fd0052002c1ac85d5031e27ec0c9880d0bb617640d58b1d0e6e0edc2c8809f0b222c742b0802913f627f40c98359101a112c1608079021613340e685510172136a04fc09f09ea1be45458257021615445238135051208c40cb409f93fa20342ed85d9163a07f401489fb02de1e6c3c184cd11fa02e443b89050b02027c2aa404f93fa002c1ac85db0bb22c740278a230221013e502804f13fa00a400583590bb2176c40689fb0c82108a027c3b7001606ac4fe85db0bb22c7401489fb06b2203414b804f001628140d5885313fa002c01489fb08960e542ea85610326042a027c551026a013c21a884b034213cc52341ab93fa00a44fd8587035610d2085c4290816101c24d87bb02c6109408542139bf2382c2168212844336044ff85bd01b9030644b80c082b7247c0ad41b7805206dc4fd402799220e0c0f98026843b31a45ee866d0fbd086e0a7809912bd073e39883d68203093c1428287051e040414c406593fe053c2408065051d072e4fe854714fe1c8a0adcca71701033e4ff807504a6056c1ca8332814b0a7c0e781cb13dd) (ReplayFast.packedGroup 6 0x17544fc400d801631a42ea8ba9070a067c22580631406281465383bf000610b42718d951b7234bc2ef879b0022079c08d85cf035e063404589ff1afe2e4c3d083050ece220c0ae879d027202a42ed800d0c2631c43e08c3d1a8612ac01d81531c160fac02c81f117be00ba008c5d517520e140058c69033e0d8c6538d2f0aea1e6c225800318fa00444988b3317260574638891f187a16cc2ed80151106244c49e80bb1702005c00185db140a220c2ec80ad0a02382c498879b122610542ef8d2f085a36546dc86af14e21aa4388858b100a23bc06e81791afe22843db8d4302a609ec56081f1118e230432484dd1379005e32a8af8802b27fc17d80150d5e06a200ac44b09c627fc17d80e700ea0044599800312622be412780a90bb2005400b81310256032424d863b0af5005e005844b015227fc17d807500c6138c21e81e9002e225c55780c5050a00c41474017800624c432a857a802b1d6c46282068023002c225806309c62814127813308ee176c019888300061d9c50284770266112c127879b00c60034000843514e2060c37a80110cde005446b8119117d00564418a0508ee002c099844b049e1cc43cd8063077e138c00189470a1e186c268843503060ad4320834b0cde1bd43e481a506b6071c46b8611060a02a41d68119010e32ac2808023018e1b640e98463053900462258a050016018c3cd80030ece220c0068305002e00442ea8ba9070a31a40cf8363194e34bc2ba8c1b01be31c461e85b30266093c2ef83bf085a36546dc8e0b0a020aa400a816103921eec5b2845d08c6147c28e80a905b2350c0a980b30876316401340158a02382c50284770896093c2ef8d2f077e000c2168d951b72004400b82a9002a0eec0b081c907ce35fc28f851d05b227d408b841b1a86054c22f81f116d610ea019c9ff00ea0bec0a782050f920a143848331176600cc55440279afe07c2006c00300161f2448182b503d2016c0698073183d000e4fe80030baa2ea2001c9fd0096011c3e58a050016112c001809901d6003404481290ce200fc2598a050a3a147c001844b00160264075800d0f920efc21982d91406041408680711b2a1eec0eb8df91b72002c2258003013203ac502800d0112306c5328c69033e0d8c65383bf1a5e15d406f8c71187a16cc0558d7f083a015c582805313fa009c6168c7d0b9e2e4c30183b501d2366c58680af0121012e2ea89f8808f2814005844b000602641df80eb001a1f24219810d09c605da01fc00b0896000c04c80eb140a00341df87c90866043427181be804f2814005844b000602641df80eb001a022444184330f920414083810d051211dc53a80710266138c020816b008e22fc02f806f006a081404b8061004e15ec1b284b30651000e4fe80e113fe281401f8003140a03f44fd8639007a138c1df87f703ce17545a289470fa602a406e852b056a098c0258172807f175406c8d9501c235fc04f85df007e34bc6a189d31826366c2e78b9304f2002c634819f06c628146538575107a31f42258df91b7205746388c3d03f2054c1b58b05161a02443cd8ca7172627fc4418d7f01d6112c0058db9149a01446238c2d026601041bd83410fd61d72001c1af06b2079c00140af801631a46dc85c5149a0d541d5409f8baa28141df800b00e203844ff80fd0b9e2e4c63e8ca7007e220c6978d7f089631a44fc8ba914061dbc04f83b5173602bc4cc8a310f36062c4a8409f81c227fc50280fd089627e4501800b18d2173c5c98c7d17521dbc6fc8db904f2067c1b18d2f194e15d412e8c71187a16cc6bf803f083a015c58289fb15a218e406c80e9161a024404f821281b3038463789fe807f00fc2ea89fc807f28144fe83bf089627e45018ba901d6002c2718ca7007e03645c9805900e229d423b81330ee2017a01fcca70896002c63481e718fa00fc5c0891f02ba173c5c9403f877e1e6c07089ff1106138c64880af133207cc01f84ad0c1103864fe8a050896002c05485cf0baa27e4418800b03d207ac1df844b00ea03ac2718a750866290c07081008193225c5578b25050a126c55580c881d7093c22540e98712100c4ff40e3940a03f4637815281bb220c2ed879b086a2a5c3ac873e81b3173c4fe40d5985e05fc60d89fb185e071434540c7877e043c41080e8818311dc0aa812702d102466fc83e107ca024407c40ad8a1e23b4103409f93fa281407e8d95194e220c6978db90f3607bc0ef80bb0c9215e204ac20514be083a049cd9517c2250a03ec41d01b901ee099824f14ba2b1a039c24f11a6235451089a280bf01f460640578a162d4406e404d98d20d3a013cc6f13f9001622580291a5e31a460d8a65033e0d8c6538575000a27fc03a824f084e31f450283b702ae20c4020802714a630f42d9804d004a020407f84f1131a0e440b289fd010636046dc842d1bf207142e78b9300e62e0404a8221160a17542258075049e109c63e8b9300e62e0409984f1040a2eac6fc8c6917522a0c10e83b518662c341d9821301f21c3c29a8c51088500164fe804d05b6112c1278133110601a400281670446285435780250a6613d450282d1178e1e9c2ea8c230152015a002c04d00d2112c44189fd05b6017c16887a70baa27e400280f300f601e2002c9fd089600a4026805f140a0b4444180690f4e18cc1db85cf02d6))) (q (q (ReplayFast.packedGroup 6 0x1d4003807b0d9200f4027808b0072000410883c30cda01bc00580c0802f03044d48154802b112c12785d513f227fc545800513f61cc4012806309e201d400380e7017e0a64051824515de1b8c30a8b83005e21240cd400f88e200da002c00f140a0edc002800d13fe214c272800f000a003401a8a05002a27e422583b7005227fc2788075049e04cc0208477040a149c19786f9019e08ec5c18393074a0e72002c44b140a36e400a802918d213945d48385033e0d740078005002234bc00385cf1726057463888330bb6176401d849d002e16cc018844b1a5e00a463484e517520e140cf835d140a1e6c2e78b9302ba31c441980170b66003c00385db0022176401d849d004a000c6dc80151b2a16f4019801d0042047c05e8ae1029231f428384750fda00ac5ca8037128607e420e80d702b500ce22585bd140a0014272879b0b9e2e4c00b80070bb600442ec803b093a02a401280031b7227e424d80331b02087c028882b00462d143ce80790496184c4508553011a188413d872d0dc100ce22584e5140a003c24e802918d22ea41c2819f06ba34bc0ae8c71106600546ca85b3172a00dc4a181f910522fcc0208298806327fc6bf80fd01c607e401b8041012500ae6c0821f1056245200bc44b005231a45d48385033e05746388ca7187900560088025000e005c0228015004e019421a401598de27fc054844b140a13944fc8db90b9e2e4c24e8c6f1b02005c03a801509fa04ec24d8071066a0d0c1a68af2802b112c697802918d213945d48385033e0d740ae8c711066329c61e85b30b7a2814007849d172a00dc4a181f910522fcc020841e801f003c27289f8801f2ccc2258a0502d6093c2458005002200940038069002a00ac31e805900d627fc01a893100be1e6c01f85db006600bc19b80310096052c0da8185119215dc067840915ae0e4c144800f0af61d8c32a82b700fe04dc28384fb169500fe0088025000e01a401f85db005d00160088025000e28142ea89f9000a01840348059006a01ca030c44b0052093c2ea89f90b9e02a400289ff151601d4502816b004a055c23b813309e220c41248205032a00b411481c3137e126c0ea806111ea2bca002c06b000901ce225802913fe01d40b5824f02ae285423b813309e21be4073852704920e541c989bf07da1024090848307b20e94236815f195900b62258007140a0594016805a80e30d5c1a88af2809f112c147853b13c90006000804e80870004021406f80020292036c001016d01ae00080da804b00040124069800210c2032c00104c1018e000808280bf00040d1405b8002067202cc00106f90156000893e80a70004088402d800200b2028c0010321012e0008188808f000409f404580022d5201fc00101e900ee000856c806b0004511403380020dda018c00101c900be000884a8057000405c4027800202c2011c0010141005e000813c802b00040424013800201aa008c0010a85003600080688017000402a400780020b6a001c5330003000c005800713fe0bec000400b8062112a000c007140a11dc0058133077e27fc271800113f6112c03a824f0ee2086c204806d0409000e005813309c6000c447800d0e6600444468002802327dc1278a79018500360068003111e001c5028477077e27fc1438701029a223451589f6801b281423b8133000227ec0b588b50332093c2254003800e281423b8133000227ec0b589ff09c6112c1278771025e0664006844b0016001c502800113f605ac02d8133049e27fc03a84e3040a27f40a78a7900221e6c00389ff09c6000c17d808f0512242c0ec40118baa27e2006c8b5050e2182003c44b000230bc0068ba90026306c630800b18d227ec0e289fd140a05ac3fc800718fa30543c2824f142a2f84001888300b600d43b381fb02fe31c46538c3d070e03542dc8d2f0afe02644fc8db90bbe1e6c6378b87185636543f58adb0a122e6c3a5822f12862c3422d80111b2a10b400089fb1b72100401583cb01f214d43b98501057a03345f4401393fa28141df800d13f200044fd879b1106004c30080071846029c2b1401393fa281400089fb01fa36e46538c2f001a000c164800913f2280c5d4800b1726080c63481fb02fe31c461e8d431a5e31bc2ef8b8f02120dac58684ab01c6116c4e9879b110602d405d8c7d07322e6c01585570026382c00a40138006143c001807718f500362ea89fc801312fc4fb400193fa00044ff8c6f00190006273800106b2076c5024001802e27fc225800b00ea093c0008095026500062ec801713fe112c005814f140a004c00680270dca1204011824f0152173c2ed8a8b001227fc225800b029e2814000806302b100260e7829314e22eac30a800907aa0b2c14d40098016053c50286e50902139c0048c27011a069c286866a804f17544fc4013801a005c4ff80230896173c2ec80130f36176444e844b09fa20442ed843514e2073c30a86ff0df612b40784013879e002c4ff814f00ea139c127800d0aee2d04018848100ca004c0008bab10f2073a011c44b0016053c03a84e7049e28140f3809d0416175410c89f9034e0c042408aab00621e6c44e80d0802f31bc006401591fe217c2f580f8801b003455089fc801b27f400640118e8605ac249844b00c601141d186e50ed605643ed86a3054a0a241bf400d801a) (ReplayFast.packedGroup 4 0x280c0548d95085a0edc70584771b7227ec3138165131a126c4db83171afe1cc401280030026008c34782df009210743e887d3007a015c02e8437001500560038001001a014c02180270869003e000802503b9002e03480368003173c2258001000a27ec01f80070022093c39881b7004a02a42ed879b0baa27e44ff84f100ea2814099847700f620c45218205005a2eac3718615076e0fcc0658853005e0c2c4ea800e8003112c2ea89ff00c6093c4fc84f100ea001c5028001003220c401280a90016112c00289fb09e22e34398802500c6093c03a8007140a006c00f8c5f10f21b8c30a8081005e01a2005c5cf002a290c01a82010016016c00b4015889627fc27880e700ea00142ea8063000200645c680a913f61cc40128133049e08143cd89f9000e173c24d8a43001e2eac41a86e30bb61854017400f8bb60052005c9ff05fa08040444001889627fc50285d513f20f041d186e5000201b443c800b089634bc0028c2d0baa2ea40bf85b7140a27fc4fc824f194e15d42d680010efa30f42d9800713f6018c43c806d004a31f43cd85bd026636e460d84f11b020ad41e1816d005e1cd403485cf0182019c5c984670146091404d889d0e1e15fc2fc807d001d002e29d8aab0b9e0052000c44b13f2281437283a30782018c099824f09e2)) (q (ReplayFast.packedGroup 2 0x220c2ec85db168a22843cd887d0b9e00142ea8671002a0edc007813308ee27ec02a8d2f0012306c31c8051004a1cc40018023008e161414486130f7a1efc3394009889630b463483a9172611446388009175227e44fd811d009a002c27a80250005002e2258c2d18d216ec1d48b9308a231c441985b31bf2) (ReplayFast.packedGroup 0 0x9fd002200040068007140a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a0000080000008000000000000a0048010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a0000080000008000000000000a0048010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a0000080000008000000000000a0048010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 90, 101, 103, 155, 183, 205, 207, 219, 234] 0x4000800a0000080000008000000000000a0048010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
