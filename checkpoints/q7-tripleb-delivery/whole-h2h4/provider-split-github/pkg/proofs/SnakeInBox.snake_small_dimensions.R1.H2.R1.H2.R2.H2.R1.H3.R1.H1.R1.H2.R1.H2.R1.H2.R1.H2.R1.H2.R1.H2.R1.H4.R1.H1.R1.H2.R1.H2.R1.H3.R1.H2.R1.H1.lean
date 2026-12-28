import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x13225c4a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5388f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b45582b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744a88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e851) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e2444780f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a25449815) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15687c)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1c61cc33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1141df)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x11318f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432845) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d459895) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1c5)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10d1df)) (.fork (leaf 0x13a2444688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1161fb)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xde1a433827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10f1ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x13625c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1101e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c45788f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xda19431845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ae324638c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102159) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1cb)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1f5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x73066)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122894))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10716f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021f43685d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644b889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x112a23)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1141fb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1c43682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x5702e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8b1)) (.fork (leaf 0xee19c23827) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33847) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x108177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1131e3)) (.fork (leaf 0x11518f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1171a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15629451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11419b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1101df)) (.fork (leaf 0x19a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c32863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c436831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1121ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x104169) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227448821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109159) (leaf 0x4e01c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x15a2744888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53837) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a16d) (leaf 0x120810))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e421bcd01306f10df613c80d486f72ee4277833886b30d6480e437986b2406a1bbc7090dd20bda0a8ca4d177905365d8873d029a1cea0a7c151029e1ce21bac71917062ab20a3c14717610d365ad834c86db0e5460a839686d72ecc27782f286d32aac63e8aa886cf1df43c08bca86cb3f0c2488fc486bf401c2aa900886b3405c0df901886ab232c49c888d1115052649a8226828f051c0a48738869f2d4c1a6c6ed0fed0cb649a832c867b1efc3de818e866719e434d43318e1e2ac2196c933031d074e0e98bb2865722d45de432593ba271c1e2432397621cec628873886432d045a68bca863f112460a844a861324e40c7430597720c1460b8338860f2e244678aa8860b0cf45dc430384f2093a17fcbb10bea2b0c39d42fd85ba0b5c0c142fb888a1134049848d032d058e4b6816312e50be65aa87f685ef06c43d886c50d7d0bd60d886c50e2a1afa179c1cd17650b9e5b98b21159e2e6a170cb2716560e42169ca0f1422063a168c69f175d0b3e4ef89e117950b363518bae8597037c070819685930f745d742c786c20d740c142c5810202fa161c3430692065a160d039209108de11b8e96857f08dc74a42bd846e3a4a15cc2371d210ace11b8e8e838b07146d442af838a369a151c1c51b490a7e0e28da2853b07146d041fb83f6366a14cc1fb1b310a5e0fd8d96852b07ec6ca429383f6364a100c2011af90a461008d7a851f08046bc428d840235da145c2011ae90a260058d6c8417082c691428784163482142c20b1a3d0a0e1058d1c83ef07dc6814203840633ca135c20319e108161028ce483e7081467141c799aa071c0f98cc684d3071c6614267975a1832132c3d5078509865d7803b017d09063bd86c90e8108ee75488b51d5508de74580011d1908ce6bf86d11b0108be40288071012202c0cd890f12262f2a115c1c9176508a65708bb300b22ee2113ca13142a063a020cbb7061a010418a421b97621d0461b873e843333ec67e82078ca62ed2100cd71036235ca0fdcd8f1b2204e63778bb302721bc45de41f59afe2fcc6c041ef9b5636b40b4c16902ea2ec43888bb2838b36740dc8d9e8387357c6ae8d3917de34ea005c00b1a9e356a005c2190436082c69282091a2e081c683820319f208040e281ef03ea07ec0e1800b208e4114644400b8016325a0e1c1c3194907ee0fd8cae83eb07d465e41ef83de33320e2c1c519b908061008cea8437349c69b4219841608240fb8d4b1a9a34e469d8d271a66348c68a8d0319f62fac67e41c7838e32c40ce8cb2838f071c65a420b9a3206cc68d420983ee081c68241f78412082c0fb81f3038e335c66c8cd1198a331c6608cb5021a32ca105c20519cd08261018cf4840f081c102820119d1081e1018cf6840b337c0018ce0840733b40d18cee840307140fb8cda838b07bc0e28cca83df07d40f78cba83eb07ec0fa8cac83f707ec10090452086321a100c00b192907ee0e18ca283ef07140f98cc8838b07bc0e28cb883df07d40f78caa83eb07d40fb9043208232120fbc00b192507d60e18ca083e707140e38cb6838b07bc0e28ca883df07bc0f99041207e320a0f9c00b192107be0e18c9e838f071465381c703de40f481d8c7e83df002c64641c78386326a0e2c1c5038e40fc81e8c80838f002c64741c5993a070e5d58c9880172e9c6454009801230d400541c1801230cc00541bf801230c400541bd801230bc00541bb8012309c00540078012303c0054005800a2f6c00341b9800a2f6400341b3800a2f5c0034003800a2f54003400180022f4c00141b180022f4400141a380022f3c001419d80022f34001419b975a2ea45e3419797562e9c5e2418f97522eb45e14183974e2eac5e0418195e2002a0bfcaef001505e6462800682df22fc003416b917a001a0b1c8bb000d057e45c800682a71c1400341518e02001a0a7c6fd000d053637d800682971be400341498dea001a0a3c6f3000d051633480068287199400341418cc6001a09fc62f000d04f63168006827718a400341238c4e001a090c623000d047e31080068237187c00341138c3a001a087c5d9000504362e880028217001c2e780048213001c2e68004820f001c2e58004820b001c2e380048207001c2e280048203000c2e1800081ff000c2df800081a3000c2de8000819f000c2dd8000819b000c2dc80008197167c00440bd8aee002205cc573001102de2878008816b0b4c00240b185a20012056c2cf000902ae166800481530b2c00240a785920012052c2c70009028e162800481430b0c002409f8582001204ec2990001026e14b800081330a44004409782a6001204ac1510009024e0a780048113053400240878296001203ec149000901e60a3800480ef05140024075821e0002039c10d000101c6085800080db041c000406b820a0002034c0a90009019e053800480cb0294002406381460012030c09f0009017e03c800080bb01d4000404b80e60002024c0710001011e0368004808b01ac002404380d20012020c067000900fe0328004806b018c002402780c20012012c05f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xacc22c8e6308f239ca22cc4591d0114be726852d9c7214ae71185299c1e116e6fe84519bce0a766e8829383de36f2145cd63043107be22481ef053a0a4c6c18d61051507be0f78dae88933544160cd291a7907ce66081f2850f32fc0f9420b8582082c143902e8417082c81b42c185821124143902c8893082c81a41bd837a3fbc2288fe4837b06f47fc42bf857e3fb42288fe2857f06f47fb42bd857a114c7c642bd870a3e6215cc2b908a63e2a15cc3851f2d0a8e15182b904763ad215cc4571d850a8e22a8ed0853f0a7c151823b1d650a8e22b8ec0853f11547674297852e0a7c11d8eb0853f115c75f429788aa3b3214ac295052e08ec757429788ae3af214ac4551d9508de11b829508f239ea14ac4591d110a3615f828d08f239e2146c4591d0d0a0e15e828308f239da141c4591d0909ae15c826b08f239d2135c4591d0509a613482a3040a361c14b426983de36ca10cc219053e0a541468d84843307bc6d841f38506112410c826b03e609a422d45278bee00e45d7440188022ee2204c65f0cb61022292c1670491148e5928b2b055a11321fec3fd13360f1a088c1b1082a045c088446b964a11aa20bc48f082d0d560d8816d02660442000c00106a909061208bb08a43010c01380da82ab06e4247812d03ae04640aa438b871603621bbca1106ed147e3ed8bb4800f001c43b451d8eea2eca28dc743176106fe0df8b6e8a33291c5de4517949e2ef228ac1c10b49030e0618bae8a271a6c5d745118d322eba287c69d175d0a6e000829a8a1b000c318450b920a2eda206c1b1022106ee0dd840c8a13068c03d40c7818e2eba05fc0bf175d03060608bae818b03145d7430d861a2eda283c19d0051073e0e78bb286170c2c5db42d5800a0b52242c4851779120e2418bbc890312045de4505837205520e5c1cb176506b60d68bb0834f069c5d8406f800601ba0d4c1a9176106ae0d58bb08a0706c435f4337866e2ee218ac315176d0c4e1898bb6861f0c3c5db45018e7e2ec227fc741176113f639d8bb089db23f45db44e583822e6a271c901176d0cfe19f8bb8866b0cd45dc44e1962a2efa26fcb19177d00260048ba489bb2c445df44db8fb22ed2269cb1b177d133658b8bbe898b2c4c5df428f834618ea142c0090b5d00ee5d8870f15861cfa01cc03b00722edc2fd8bb0840b0a3c1428d67038635a46a78d531a7e349c10242859a9e0a12261c27504a10fbe7a783ef1ea106960d28bb0897f2ecc09581d703a512f66f187831bc912e620d8182896f00242c485ae89632ebc07280c0895f2b84256caad18ce2a9222dc45b19a50a161428d5686bf0d7c80644a186be402a10cc21919fd11262248d0c893f23fc5db449b976a20243ee44999fce3fa424c84f5177912667f38ae31fd1125e77e834b1dfd125671a880d1c6d124e7a789811ea1121e16383d9079111fe3c781f9033611ee002819688f339c413f8e6e88ef390c71a8c0b1c6d11d605f8bae86232edc18a8bdf06210b26156839084c30b2413041d183a22eca238c27f10c22ecc2798059045511be0998861176511b65908b1f179511ae59582ad088911965dc82d907f210da230c4ef02ba130222ec8d30bda23f2208c7150e36063a124c25704910cee5d986ed08210a2619d8bb884131ca4395818e840311fc5de41fb833a178a0fbc7250e3e063a04dc0750136060a0fac6e5100e1fea0e2cefd06b63bfa005c1f508ba07140fd82031b1a08040058d2703ee34bc14481c31a85002e14481c30412351c6ac800b1add11760f78db683eb372c6e4845d1b7207d46dd445d8406362414c82af052307bc6da4203852211741428d59040608246a4445d9ad60a146a78d56850b080c6a28d27040b071c6954203838e07dc69841c7850a11742308203040a116c0e344618432340222ec4491a1d116e667805b19a1116673e80071cfd115e75b80051d7111565dc8ec505e23b1a229cf8307fa3e12228cfdd083a3f7a143d029038240aa105d031001240ca104c1f71a6a082c22482091a2507de1438451043207da228c4491a21086667d8cfd043202145d7423b97723aac754823b05762ef2227cbb303b6013417944499a12197c68541cd9aba357c35786a9033507265db88d1138e17ac47e40799766072403c81cc88832efc59287a7163110fe3ef8bb4887b3f0c2508fc488773f0c24b8fc488732a9c62a8aae886f2ee41618197009e0c1221acbbf16a2281c58844338e7a2ec2217c3f9078901065db83150082113422280b10126065a215c595078910a63508bae884f111c212c48d091e065a04bc90d122e066a03ecbbd00fa025c24044219f86296c7e2441f95762334553441d89b62b145db441782320c7a208c76d1765102e24781190895016e02d8bb88813036c0cd80050595101e35886b3179510163cc879f17950dee5d98bb906f613bc1b5833503920284201c079032d0c2649d830887df263c4c4819a87c323345098aa687bf2fd40e743db94ba298c5e543d3865a2c421e8ca0b1412063a19cc33917710ede6f48dfe87671b9c3fb43b1894e2f221d7cbb303a62fdc179414f829e2ec21d6cbb1028e053c3ff43ab97621d4c3ad873c837b3fc40de8ff28753301412443959f863f145348a6b03350e3614080da87172fb406a4389878a30841e043879e423cda1c2cf8f0376)) (q (ReplayFast.packedGroup 6 0x2efc3dd8b5509b9199e5a986ed0ffd19961ec836c8cc72ec42f4866190a213f232bc275049919560f9823305160edc14984bd1b9d194e1a2834717910cfe16182b5067d193e24b8ef10c9b3b4c76e46499e0e3c2424b8ed30a5519061ac84a106f2190231fc7f918b21fda2dcc7a9176914de56185b8801708cc29b86491b9a191c31f800a8c9309a400546478bca36e224ccf9b0afa3e72119cd7f1b0212641198bb4893304745d8428789322ee20f9c64703e6149c14346479762191c0f98601175e17e41434647976e0a1c01e81f287db3de47bb83ed0c8b0fa45d74641a04e082a31fc205040518ee13c85d08c570594315416f976e17b422e816f093d059e0b3863989d2130231bc4bd1b7518d67748ef089ef13dc2758aa88c6705cc0ba8aa68c63357c0738d5c82d705ac28b45b7976616d437685b703ed18be5d8877f00771c3c01d43d1831e0f4437582f48c5701543154179970227ec58e415f82f2057c4bb462d977e24bc313462b8056141a313cbbf16aa171a103c2070ca20e5a2bdc627187a15ea314c4eb098115ee5da88070af5189e5da88070d9a10fa198cac3066118965d88acd0d9e0c8a311c4d9083a2ec420883688c430a9414d461f893e05bc276461d9766015c5d984f3026e05c4115461b97621c3c309461990b22144125815917610a6e15b829a87d327741f48bb68c2f02d41d3819682d705ac28c461584ae059c125435186a2065a03dc09100f5184e5d8877b0d92090461d851a8c231dec0cd460f9f923f2c1b28fb51f7118367dc8fc68c13378c0f48de48c0b12f46e7826a843313540e3c5530a29070e0e381c30431180e01c85f5017d1806143803903e517fe78385fd9dba3bc22fdcde30f2a37922fbcbb102b2178a2f3c0c3007e02fa2f2cde303be37922f1cbb1032e15cc01881ac84032ef41008c17090517865d886c90f2a13fa2e2cfa91f7116d62e28bb28a3b16d4280433b97660cec376851c8bbf383470a45dd84f2092a2edce35101e38da2eccac3154d09be137827d0911097612e825717622b0c12045d785de0ba40c145d583fa07fc0c145d384de092a2e8c25702b2092a2e7cf271e5d17366f187891bc9172e74c82b11d35159e5a8856717790fb67bb83ed1ef1122624584888b93096c12a8bc88b8f133463e84e08b8b1bb4570833b0a3b047c28e45c1900a17022c9c8070b25170e13c80d28b83202c5e545bf9e8e3d722dec27902e6091a2bac0570ae916ee1ec83c2824713f409184fe8b73104455345b78cba1fda01dc03b0b6b311421945b39f5a3eec7e445b18742065a244c489179116be404819a84f709ec5e445ad878e30741e145ab8e121c340c7459b9c2a38a2214cbaf176e17c424f859b027a30f421445a98c860a3a2d3c24717fa09322d2c5f3093e04fc21945a3811603622d0c5e703f5054e37088070ffd052e0a9814b0ffd04ee276813b0a15118626584608b3f21242c7459d84ea034a2cdc13d0276143a2c9c6e50ffd1646421858f8e1620f20d6cbb1034e2fc40d6458d8bd607ea2c4c7210e3a063a2c3c7170e26063a2c0c5ed03f515fe20a8413030515f650b8bbe861f0c3c60983128af71b3428f457990861c6441e45778aaa133225cc207175d0f7e5d983df05e505de17181768833106425c45758056056c283457383ae076c0cb4571976e0ab426c830c8593155416383d5059105de01681770a0d15be3d38bb486970fa44e48bb685cf24341a58bb6838327140e0885305cd031e5d780c717d203022b6cbbd032e109409484808ad7020c06145359e563d12297cf2b1e7d14b67818f188a573b6477644599db23bca22ac45908a914a671d8e4e88ff38ec72a4479853a389222dce111c49115e7088e2a85270a4c6ff41ef83de3762159cdbf1bb10a560f78dd284d736fc6e9423b847611e4782423b8476115c777423b847609ac14a82b31d4108ee11d8eda84d71144135852f1ccd1146228852d1ca11146224852b1c79112614e85291c4d0a7614e845b1c250a7614984511c010a4e145829d1bd50a2e0f782931ba907be14581ef1b8100a6007800d033a015417e802880f7068c04081ff00f50d7e3c481f108fd0b064f5861a838f071c29a4219838e354c10c84491ac90a2e0e3828b058235520dec1bd06bd14c6298835e8ad33efc7e745639f823f322b0cfbf1f99157e7d28fb28abb3e947d845599ee60af22abcf4d1ec5153e7a58f628a9b3d347b0454b9e963d822a4cf211e71151e77c8f0e8a8b3bec788454385463b9211bce5b046d150672e82368a7f38cc723453d9c62391a29dce331c9114e67038e1c8017002c6fb4537801637d229acd530515071e29a81c71a5914d66948d408417408410542afa03e082a14cd02120490a4680f90248407080c6ee42698406376a005c20300163782102c2691b85080e29a8291055e0a6410282031b1514d61348dc68a6709a46e2420ba046082a1acd01506b10d7e801835e89433ffc25041bd9fb606f2298cfd903790afe7eb82be88a73f5415f42bd9f020af215ccf7f05710e167be838508a63e221c2c3851f2911e6775845784763b5a151cea705450a7e752829e852f3a8c14b44559d3e0a5211dc2b308aa115c74e823b1d59115e22b8eba88ab115476442379cda08da146ce6b05190a0e734828288b3399413542b38a5e) (q (ReplayFast.packedGroup 6 0x3bd22d9c6f90b651dc646688d3031d1dbe6a781c282a3054463285168edb065c15582fa8e9b2ebc070874c8b1b19f42c64761850638fc72944d389a613722e5c1170889019e1c88067073104d609a81108507172c14144558b961152146c5cb051915062e58540846f172c11b423b8b9608ea346cbb10eb6060c08b868c8ebb2d543d384dc89a7316c269475b8306045c3acc57f084a0c7a3abc273048d014e02985068e9b2ebc01880c689c32efc593891d09c11d1e02c85c28e872efc5c2892f09b91b964ff86e48bbf390c23b84950bbd1a4e12583a90d2519be3378bb48e83378c3ce8de48e7f3904705845a8e7b3f0c7e28a6b07c9071677e8eff038a0d4228dc51b187613fa08ec11d17691cee3be8781059d1ce6002819a8127024c226473784c610ca39ac77b0a01023e04786d48e671ec43da818e812f3bf404b8efe8e632ee4279805906691cbe33e82268e5b1bac281472b977e24dc26e47298aaa137a057c3f900aa141c05780d48b9739841318e5e8407172c10187211bad080e1018df08e43378c6f28dcf180637321f2cfc307ca3f1227ac4f517711c7633d858c8ca32ed43d78b270ca2047442284da872f0aac22140a3813e028c1cb40ab816a02ac1cb42c5975e0b140c1471391a21682388cbb900b20fe419a41dd83ba07645e443c3936203f41e1470d955e314c5524707804a010c0e546899b760acc5d88ded1bde17946e6826a87530ea4125468787f2175c1c44519977a1bb457085188a7707ec2c6853a8abb08a4115453f828a1ba229dc03d176d144e29f853b1c6a38dc7168c0b1c41051628781450a25126677e8eff092e24545db42bd857a126214bc2bd0ab90a0e141829684d309a46f845cb840637ca24cc68709310e163438fae85470e147aa8f6c853f0a7c2e582a31dcd188e14f8ee289f70a7c7704385870a1a2215ccf71057113d627a8bbd15c213ec5d944f589ea2ee2131c623176a21641318bae8c472ec442a8bb48c4312e413c824a8c33132431142c9964e0b222bdc2e906ba188224ec57b17691246209862088bb211430c42eb88ba2eda14dc2eb0535033e08080ce88773f0c7e2843b09390f96255849084330f9410c447d977a0284058847c861f0c3c5db42b38a660aca2b5c56b175d171e2e38bbe8e0b023c06b47038f6a1ec4380c8d911ae063a37fcb5109a51bf6561861e8df72c9c266459f96aa13322c4c8610b1220f2211c8610f76167a14dc42305351be67b782b88def015c28346f5977e31a446c822709b91bc63788bbe8de72edc56185f509d91bc648e8b270ddf1e9c31346e98c3e066a1e5c3f70b160f2a372c6c70a051b7e2e38bbe8dbb22c42da819a89fb111c226811d083a13f236dc3f907990f4613a83f901ad07ae5d9805909f60bcc0f581e71791033e07f80cf0f460f4236cc0d717c603621f6c3ed0ab910862108bbc8daf0a2c29c83b70bca373236ac0d717ca036a369cf590da31a247b583848d9b378c0f58de48d9701641be46118efe1842361c7b90f6e063a1d3cf4f074e3d42360cd5f01d6357235fc365072a2ef234dcbb302e61a6a35ec0e70d522eba35dc7fd18961fea35ccbbd091e04bc10046b78f4a19742d4446f8cf2190c3d2846e85e305840b28182818b03145d740fd85e22ee207cc48901f203f421246b5815a065a30bcf4f0c2e3d42356ce21092a38a471f4661976217d433045b388a61a1c2d946ab80c215ca352c03103b606ba351c65d0f7e0be2237c9310cba0a3a16bc46f08e10a8615082d705350c36016830c88ef391423b8e211c511a8638686978bd207ea24ec49d17910ec67e18fc5087a0ec2195ce350cde38da15dc2bb0655047608e86d11761124624884a9177a065c53486968d3f3d747e48f6f1f760ae434ec6871f591a6e277822a89731a0c340818e86f70aac1bd43938cbe25b21bdc39917d20e4a1b5cbb306f62ee45d9805109de0ce4023836a809f013c1c54085810a12e234cc7af164e2c7234bc003033501065db82ad00811a565d981cf17c607421bdc05906f50cc6467833086970d2c4de83908d2709fc3ff4691850208aa346c043007e06a2030c0d500c2034a184c6830611159e1ec83630b5907e65df8567125e1332060cb5309b9019605f8065018107c66f18de503e207e40cb468b855a0b8218ac1a50112069a153cbb7054e0c52300c0e301ca2f222acc12908190aee15d8bb8852b0b1c2dd4293976604b40eb81ce846708cc6e68baf0c0234ec14a8bb3076e18dc14942058466373c5d98bb11b7617941028dd71bd90fb61f68558870b0fb41c24533846614ca22ac5cb08a90a5e2e58296853f172c14f45438b96150a134c23304d107ce119820483df07cc11981ee840708cc1014479846607cc23c4449846607cc224423b83e608cc2e5823b1e31157e0f982330529114611981f308a114e611981f305250a2e11981f30515070e11981f303850a7611981f3053a38aa298c00b0a710a1e1438530837b0a1c0de42bf850e0afa229c28708a5126624c855e8abb12642ae42b987da0ae215ec3ed1eea0af2344c4991f411a1e24c8fa28d0b19dc33d818e89cb276c27246758cee19ec113467382da05c40c1467182f605f40c1466f903a20640cd40c5818a2f74061466d976e00b4187466b976e0d24019831285bf0b7c17281828cd3) (ReplayFast.packedGroup 6 0x9ee2fd8741033509b6136827a8b4b16945db4891856a065a331c663031d223e24484808b3f2efc3dd859e898305cc2ca84c0911b078c0cb475f80a20ce237dcbbf0f5e1bea306cbbd1f6e0d9430641bf837e2f2a05ec1390ebe08aa05cc0b9017a1412445c6051113191c4054887825a07523fcc7f918ba1fea302c2b3101618143e344a580f21292053c2bb12d9027e04f80a70681023e06f808e84032ef4096848f040105de02b817690db382c70a886d176922165c18bbe9107037c382473f90261cfa251ce3f051903c66af8d5d01e21b04251847a82971dbc0a5450f8be2143a3bbcbaf1a761dda440c257049216e4349487f8036006400e85e290f73c2c2a448678a4e12545da434f976a11e424a852682970acc4054143977a281c5de8b5317661bb41a786670676050c0a546ad800a103228bc27f0b4d0a6670a86ac82d72184391887a801327845ac88670011052e28b816b0296066a105c299041521f64678b87155121ee42287c090f321843d0886a88f711ec6af447f892a11fa43bc28d053d207601b881c90eb3d6415c48738c463bd2438cf5b0571115622a809690d71b84403886a9003310c400486f9abe101c6ae486d88ae207a157c6ed02d50a4614882ae90d72004621815290d31ab4141425184ae05641284865838609aa42ccf0b0f91215e79d852e90ab0244284484f9da615023e2cf491eb918d631a87f28a8311643e58ee90a550d7e1af8de282f32d540bc40af85de02ba14fc541053d08de11b829e8a8715042a14359846e150a14cc35905310a461ac82908a931f142a4484d8f8a3cd23e4c7c51e6509a613487c88407080c3e4428d9cb20a323e3cdef0f8d13f629484fc8ba7174c5df479b8cfe1e6a186c30d176d0576207815d099618a2372c7a30dc90b361668bae8b1b23442c6457b882615ea305c05b175a182a133c05b04cd00be0b2802e908f00c407081db009a01ba2d9cf470b6520e610487711551013e070804e8987095c26145a18c0e1682252c2cb01a9014e172805282b7056c0ab818280a7056c02944a3894a128c0cb425f84be3f0a41bc8610f4220f2419ce3f08fd20c679d8f428dd71bac3d187fa905b19e433e818e904f0f6416385ac904b23e4473836890470edc22b482185b210ba189c2c3062514665de8b5b1166282428c41a983562f740d44205840a1f1a344c6890f8d1f2e78487ca89870bc426147b79762095c0b087b68f3f1c8c3cf481f892a38fa40ec3dd062d206e1ea83c889cb2dc455f885709c9206602d81fa8bff357c0788d5c8a5311345f8844684a309e412842df806e13641ee82df062d035e32f82cb01ad11ee6ae80f30bfd11560dc81c4865714a422a42258502034a111ce351c6e0cac112822308f5012e02580be834f07640d34817870a3eea294c7eb0a51205676a8bb717723ba424b8476902736ec5d88bb31b9e17943f847b3976200dc3d940fb81f603e2315c2ef0c5520460fb84ac901f395c14646b5808e1ad2405cded0f8d1fd60b08134854f0d0c153435f86be37923f9cf070f951fc613583b68fdf00e401b84ec84bf097c7e247ed876e385a3f5c3b708b5126677e8eff093224445e547e99dbe3bc23c4cf070f963cba324c6490f9506ce6f18de503e206cc3c447e3800a07323f0c1a303ed0a0e72982828fbf065c16182d48fbb0edc70b8e288bff03d45e444a98bfe1f2a228c45108a9097e25484ab032d069e12f81a6805300b401447138c0e1c4a3edc4971da51a665038b8316a21a6223bc52b08ed1f6603081968faf38d44068e368fa309d412347cd8dce140a371cbb10bea2b0c0a64151977a1b8c53581508f3f2e1c430883c8f332ec43bf85ef08651e3e6e6878f176517fe7748bb9176e3b5424b85fe8dcb1c7c37386e48f1f157c1db86370ca919267748bb91dbe3bc432447898f121e3c0cd46d78366066a2e9c7a716a61b7a129c25304da092a250c2530ba50de625083788cab1e6469386d68467349c3cc82328a5b1e64693865488ef11dc296454988ee15221c3c477070d07be69381ee88f3349c3cc84788893349c3cc84488abf349c2af44519a4e1e6422845399a4e1e6429c428b9a4e0a2a0e1cd2703850ede3cc83b6853b1e64693829c8a631e64298400b8f32002c7038e1e86b31e7c1ac43798f3e0de23e5c4771e391f263cc8e048f8f1e6470147c588ee3c7a2d7c6af0be214321e0c3f90781103640385ae805f00bc0144053805e014a093c12708191f065c3867f107908ee3cc84771a4e3ba411d46418f3e06f432047bd8f32349c2af83b70c8e14e2257ca07095d11fe23f82828f6f2ec401b87b68f73306418547b79762045c3d9c4d903491eb655d89fb154d00960128043075d1eae03480450d691ea62f9819a8f4b2edc26c830a8f3f403c5b0901088ef3c4c1b18f1487f738bc23b43f3884a01841f983fb09110dd65df8b83140e137a168cac306e90b361688c3905991e6e1fc83888f3337e42dc8dfa85cf3bf41738efe8f2b010c0cb478d87ba1de22d9cf5d0b651e2e34e8fba861b0f9c1864007909a001a3c3c723095d1e161f387848a4f14a422a403d8a4e00f45d8421984b208623c2c033062d1df613a85a6878b0fe41e2477987f20f223bbcd271a9e18c41454775926e24bc1ea83c88edf349c3b7473f9c2e38a439f477389f6)))) (q (q (ReplayFast.packedGroup 6 0x142249fc2ed05b22edc5c18787940e1e1a453cbbf1706229a49ecbbf176a1e9c50389168dfb2edc2fa86fc8a7f2edc4678bb1176e2b0c29f48f585b6156242dce2d1c850d4656183508a7f2ebc5db89c70bea1b8c2d2853e87030e0434a46d790b620f20e9c7410dad049609281d288cf119c47a412b8256075c0e8493b80a2076c0ea49398dfe2efa498cbb9056e1cc2492c925176524b642487190f8124ae0cd840d0cb6200a494cbb300b2249e5d98133124b13cc11545cf8926173a491c2c7054124867a7839d1ea11d7e5dc82c309e61d7c19f491f8ee22a9a48dc7710c791b3e55286cf09ea08aa47dc8fb177d157627a855c918f231c7a84919963e2d0436f446b89b211aa367c72315c22a92330cacd0d9e1982485cac3121515662648638822b04542ac47e38d8217ec3f181f08c53132431449178aaa131248acbb707ce00dc2b843a38aa20e8c1c742d385a61bfa093c115024d236646c81fa855f0abc5de47cd919e1eb22d5c5ab0f99227e44f8bbc9223105c48080c580420312312cbb10bea1892486c2c707aa1b6a3d4cbb10f5214721b5c36b1771242e467890a8f3b03f4467842f17711e5604a8794805b00b43ce41d1976607445f381d292171c645c3889a8daf17ec36b81f0921324bc37f4299976a382c14c451584b6145247dc9fb11f514765d8870f0c221472483c3ef0006127241dc27f10c2092a41ac835177a059c5dc4835977e16545a88a07120e20d441d889f09ba159c5dc44c38baa130a483cbaf0b2a132c5dc49058cbe18fa47dcb250989057647d8bbd0b2a05741768bb892070f64062408b80fe022c2844901882e16c247fc5550b3d23f617184c091f72efc5038835177e23ec41d8b530e5602ac5dc48fb906a1a045df868305a6227a47cc1d7023206ba47bc55509bd0cfe19f819684930bc412448f588d208aa37fcb510dfe316c26e414d84c6095c0a6485791521fea368c6d110ae3d6a220cbbf13f611022d8c197084a16c246fc139026e1fda45dcb83044e1762457c28100b20752062cbaf059603140cb450b976e237c285403d807a2eda0d4cbb10232075c0d4478f977e0cb421a46558ede1e3a296c52d0caa2ec23cfc7bb0f3d1c3627a84e90e1909a61348de3040607cc6dd8db918023792043c087177111fe23f8bb48a7314e4457479d802222ea1c9c539072516962d28bb082f324bc0bc410182021e7238ec0cd0e3905ae3d0816a8d33247434c480189ea2ba2262cbbf09be31c426247ff90021ffa454c27f115115d6177857489cb2c8427243fd87c60ff224ec49d1e9d214e429888a8c0b181434446ff8dfe2efa1e9c0d102022efc5a883d291e724ec2d440bf807202fa236c9b7137611b2478c5730351010e5d9804d03a6010c06e48ef88da1332476c2e905de175417485d705e204d2464cac30e1e0da231ec9fb11910a3e31e828e85730ae47ac8f5b09263c9c29748a7914e2efa475c1b907dd1e3e3c787f091d331dc26e48b187f222c2242cbbd090a2fe4240446185da235220cc41908c1239e7e88bb9125e24dc055479d9762104456188e68b771e7421945b1855614a224ecf51074e16c224dc3a103e1113e2ca85ba889b2ed4592849c8707126c5da4381976609e422740fb87020e0c22640f981f203ec07b842491cf1b1433040ab8b2a02aa2b5c3f900b201821e0c0df0ad5059e207859505da059a055c2ed0781028e05580a30901238e1ec8081072123860c5831e91bf30e4271449b8c96126a0f4c1db03d11c7646982090e39237613a85d5048d0a961528446804f0744013822a9137226c55448db817a235e5fd81ca91ab0f643bc48bf977213cc02c88bf0e61222e445868891a3019c35a83989197060c339805703a9176638c85d88aaf3d242ab83ed0ac20a1c105837908a63f247dd869d0df220c47af48c9957610e2429c80b097a1a223f8cdcd17662ec46dc84bd0fe1212e7a88f4f1096214c463c985131a2f2a44bcbbd112e065a462c19705520bea40fc81f17690e4e457828281b70e4c06d48c38502023a201c04708051a565d98573032e04b434a40c581060312460c081018922fe60c8336913731e4553422f9136242411748bd83060bf445d47a38f461f3245dc6730ded222e2998bb31b9e375c44548b99c2a38bc2ef48b78f06078c5d948b581fa233c1c448b3975e172406348b18306015403041ab883a2b0c0d548af8ede14cc6eb880b1c2e0a7440f8bb4834f069c5d8460988a61822309cbb10e16184a455c3d90db51cfe55e8aa68cb30fe43a346458e7e0a3223fc44908fd08960488224835306a45d846419a9e18c42af46098c822212147c659051d0f8e1f1864483e3378c6f281f1176212f45d98609111922a632f80d281832efc3dd80c0914f1eec26e48a5977e2e044978434914716e43d782489143016413c83f901a9227e5df8b510e8507a60f48432838f135c0e3479b84ea17542d341bf88da06fa138c4250912013413880ed01a9132e176879a82cf132c0b3489d8032006c00e846491371704485822e810f037c1658087056a0cda44bc425056a12121a8c5f50865022632f82f8810f0d6c1a84077810e111c044807703a9024e0498444810f025404381d48bc309042f082f2866b0ce40508334817b09fc05e4895870e152a449c34706210d0615a83430681) (ReplayFast.packedGroup 6 0x191414f42379b9e09a41028e1b11f2392c11b880f1c1622e214cc29904661c642c7ce4b1b9e09a46a78973038608dc445880f1c360b4670588b8853308cc6e782690532392c6a781c3111623e470d8237101e382c45c429990a63b5456188510bea08cc6e782691766353c13c81c3111623e414c8dcf04d2353c0e1888b1c36382c45c4299853e0a34168857d140e0a645dc4559926a1ada14ccbbd1a9e070c4458bb307f2016427988a10ab2252414c455997660b2c252812d02b2072c45b843285a32e0c5d9831505a217645dc84f501fa0fe402c89570142091425245258a262072198cb8512110aa616c859505522e0c37f8bbd081e1562154ce4b0a66080c6dc860511f2386c11b880f1c1622e2119c5df05522ee42c7876f0a66080c29282450052210c1fc85910662281c5de8c7d0e1e12f431888370cea353c69d897910161854119852d1262089409a8db88c2b23e442d8e17053e0a3440f8e0b08ad177e154858f0ede14cc1018843066231f438784bd1c4225c441b86751a7625e440585df053e0a64146458f9c961884154858f0b220cc43b78e4b0a66080c31482031c96214c76a8bb918fa095c017861511f2386c11b880f1c1622e2314cdb90c0a23e470d8237101e382c45c46218ede14cc1018971046e203c3dd8e0b1c3118564a889530baa0c0a2c8c2d91771163e2ca85258a4a255c5dc452586620aa4292858f1b7218544298ed505520cc4292857d0e161ebc5c28a07142a284c5618bbd097216443b4887d02e60b8c314461588ca1dbc302458f8c761e9c5c2884302b2095c50a8a130c42163a292c331055231f450a8a130a4a11944a8876f0a6514963d788430972163a232c9631c9623e470d8237101e382c45c43b7901e08da198c465076e2e041548e0b08ca214c76a8689066216e43d785250b7a392c4b18db91c3225dc0f98884866318541988689108620d42c746158a62392c4b18e190a2608dc40787bb117209d430a8db90ede18121dbc95717710cc670585311a9e070c29982031c32144c25e8db90c0a22e414f828d10da0edc3f887770cfe16443b4833088cb0aa44298ed508ca1654344488592a220764a782368d131c3c18a44658552214c76a83dd0b2a16645dc870f15860fe416c8aa707c20f24469873316aa1caa18acac31702233c55342a985521a246a781c285530aa47258dbb03e6080c47c8e1b046e203c70588b885530aa46dd81f3040625c4710876f0d12177c14c887685532ee415487b7176200bc16c890c8553214c76a8bb9118209144428bb104ae165439184af177a2ee416c8bb1006e136418a846505860aa440e442b85c610aa4bec1c30a65216e70d8e1707f5214e42981f304061dbc30288f91c36150c70588b88f77388424a885a86ef037c04180c886132e1442187a10b1e0ddc1848b850f762d4c25c8a0f09b925ee154831090a72ee416c8dbb0ede14cc101800b10a6254470d85130a86382c45c49778016144c7058e1891f3002c70d851290a725dc3b78533040625f44298bb5177e36e40ac825717721e9c4be803711820fe44528bbd11f21d7a429ce2112e2150c2ef8853111625ec5da48f989b223e24bec76f0a66080c005898112ee2efc5c18dbb0e322ee43b7853310a6222c5da88430f4e20dc4be86751a7625e24c0ce1b0a26150c70588b892fb25f43c6497f865a19a24becb8316aa1caa060cb83140e03022efce1b1c5a177a4bdc16b1a7625e66a7863103dd25de3b785330406002c72583590a26382c70c4975907e2ef24b9c00b12e6144a2d5c2270b5525ce7058e1892e33884005853d0a2612547068e188767197c43083b290cf04cc08844498892219a25dc4f509760da228dc51b176125be17683c48e5b0fe411246eb8dd61f4c39643998ae60aac05081dd076a0e624b5c22909ea2ecc0e58bfb0ab9236e5d9827f0272236a06dc0d50802036a46bc5d9176d089602c8224869703f446a8bb8811b2edc271849f05620d2a03fc07f011a0d840ff8508850b159414248c184ea023a41fcbb309e604dc4b3828100b2235a3e5c5f308651b5e4608bae87171e8441f86d6806b00d4022838a84cb004c00682c704c916ae0c786c50b5514ae3e58ee90a5525a61ee86da82872ef4570814292cf2ecc02c84f30d212596040866483bb0e7c1cd81dc92c7080c3b78532826b175409a81828f0b2d5419e84dc8b2f0a442cb820a85f70ab4264840f01260bec161878492c32b6455a8ab085ef1b9c17b495f81fa26b41e4466f821619ba34dcbb300b21a6a274c2ed085d12de13a84e907fe159425b48558baa215237dcbbf123a1bea4aec8d704551f6e7748bb90a8a151c3ed84fa92b719247974959856213b2050c71101420ce24abc3dd05b20f12181c159060524c65dc83f91261254e25e870f101612bc5dc8dd7177a0fe44988dcc92a32ecc6e684bd1289253e45c880e82572ecc0ac812a8293155447b81490b8d15663388558929b19cc3ab494b87c616b232ac65508b512ce07e841d096610e2475c8eb093908ce6a78baf0c6208ca463c8c71e9d25265de82b5091a12122a2c5451dd23bd2107c20f042a034a135c76f04d5251e15884448d5701641fc80d28d232ecc09b8690836b06d435549459bae202a055c937125e02aa08ac4150229163e430858e9287175c46a49418102)) (q (ReplayFast.packedGroup 6 0x9fc02d85c30ad6044c0bf8b551706281c34c88f70e56046a0bfcbbd177213cc310813307f209142c2858b0de20ebc1c0833503ba0ee41da85d700920db2089cb83108a2ec407f85f51586177c2ca811308660f8413386850582156457681811071046e5dc83f9048a16542c2858b095a13d41cc82f2814320ac0508b5510c62e0c5dc80a50ece016c08d867b0cea182c1fc82c111522bb445a84cb095a2a9c0bf880112fe1bac262411b81422d544318503177202943b3827f108a016c1fc86cb02b222a42e180610de222d41b5811b170621145aa84e5140e10d41ba8961095a099458f840709ea1b3c166411b977a13cc494871b07021bfc00282b5066a103419b82ef0bae1eac163805d0092094408d836c8d9f1f5437f40a180b609fc3b3850317721f245de8a071706029421a83d3126a08241fc8bb90f922ef40ac8061116a08941b586cf095a04c427a85d70141140e5c18bb9014a1d9c13f884500b62ec407f85f50e322b0c089843310c6099c1608aed0e0e2e0c50385030cf625fa383c82f0ab20fe428180611426060441c817306d5140e561871917062ee42ac83f90ee20184553863306d50b5e3f38502821f0d8c1b082c711fe15fc2e5410d80ce2402060c361026902965db80c1176e2efc5c188fb055a2d545dc876704fe211402d88a508de24bc3a18bbd044e15dc2be84f3021e04341fc84fd0d9622fc24780a508be1c1c3ec40c187aa2ee41fc82d9177e1dd41e480c106ba0d845de867305ad080610088968fe311e441947938f260fba0bccb2502f106060c088008b5322a42d447e390e614e23afcf4f074a3d42328cedd0ca111c63f687e308350b5e5dc83f905b209fc23882d7025a22c43af411f83a61fb2089c11f022610ca3efc7ed10451e4e3c988c684e3109407782708f9304dc27986208f8f1b040e247bd839a0d3a328c4db0ca11ede364851a8c1325940c1411b87d2046a092c1d70249143e2b088590c11046e08d850e8d3f218c117464f9b9a2ecc298855f017914e642c864f0a7118267a3869f0c111ece2f9862e8f1f0ab418b47858afa103c44f476f8f76383445c436b97720bb41b547459dba1302390cbb115861e6210ec21d0442034a0a0c51102821aea35ecbaf0d7a192c28846139762210c30944599dbe116238ec11309c51c6e27980788e17113c3f586c106bd1c265d7860111650d06279805907f20d0237fc7fd0d76236c3fd4097812e2edc24b8bb8838b07145dc46b7977e24cc33446b58c8a14b234dcbb7032e0b0c1864605856625446dd430d87ba1812172c2ad05ca0c322abced51dba3d9477484a91de214cc7978ffb0aad19be15a87de8a63373429845579f6e155a328c5390c8b3ba477842898512307419b462987f2013a312cbbd082a25221c6c09100b20b2c1c64623805a060a1a1cbb7068625ea0c6c44908ed02f63f686370835005e3fe80bd0ff100565dc8017002a175c49840b18ae6063415580b1088503a612f80e9076117e607e82d911ad00f62fc803c85670acc40587c70e4209aa123c279048d102e20588c48c4325745d94615976a12543b04035806600d4185460580660c3a2ddc5f30b75177e2ca80ce88070fe45dc8bb30ad60daa067c0cf176901e65d9805904f201e219ec80b0c8e070a067c0cf0e2a1c6c503859906730cb449c4229937626da067cbb50b322b0c5038aa711a60f8419e80cf0f1d02865d98bb90ad608a405082a70672100c1ef41e383c6072a2ecce0b089116ae5d982790d35164642886248b1f21843fb455d976e17d44e3849e8a93112c60984468a8b38a425141c38386202c3e3872110c914c64be8dd70f8e25446dd886482972ec46dc84bd029514962988524876f116c23f85130f760eda0f7c97d03dd14e678687c88a673c34426452d9e1a152227dc6230a89136e3118ef689a713ec2a244c189f63bda146ce4105190a0e720828284d309a470c44bb84d2386a005c2690015080e1018e1888ff080c70d445b8406002a22bc52d08ad113e296845a883714b470b42b38ede0aca20cc76f0a65070e0e182b2810b041c04242fb8e6616aa16dc2db05f50cfe19f8bb887831e145df413585e204d20a1c14317650b4e0068854836f0b4c5df41b5836e06d21a5c01712450cc629c847e85ef1c2c42e884110790b8e570896a85bf233c1a542dd8e120bda154c2d912d10a9e570855c853b0a9c5db429987822eba132c92f0acd00b616e802c818303045df423782ae219a119c0fd097504062698bbe81a3034438e40ff81fe0402103c1050cdd08164b38bbc82ef353c318829c810b1844364874480d301a41198bb3010a15f45038bbd099213ac47e4085846602140bb87190b1d05de0bb82330b1d05de034859505c608cc4298ed5010a1dbc5c18ac3176608142ca82e3176613d426484c1081e106c5de8bb902ee0cc414a42059562233c5dc844f04ca159c0bb835d08320aa2042c2331b9e09a41028e1b11f20214119820510da1dbc409408590ee382c45c40698466373c134876f111623e404282331b9e01a469d8bb30c62353c3de408590b60a7c436828c80d31e9c1198bb305322ec402983dd006e095c0ac8237108a16443db81ad0f66075c08e8651058e01ec15682df11a2155426d8085040e032403486b48b23373c13482051c3623e471087bb0ede) (q (ReplayFast.packedGroup 6 0x9e40b98bbd00b213bc03c838f00dd000643c879f0d061a040ae82fb044e1ea44568000871f0094450406f8e322ef40cb85b1055601ba1a4cf3b07c50cde2b0853c864f0a1c28d42b788e2082a0f4c6730f2a0adc2424189802e1c64561887d177e2e143d78315142a0f8425c85790ed209e42be890b177a233c27b836b108624bc47f8bb900b222841fc80e101be08041938059056a11cc15b84a5031207a2193c73107760cda0f4c1cb0ce6068c0f4430b807210ca17ec64712890b06031838e80df2b0c5de8843084a13045de84eb0402065c3b68b61000a12d420182c080672edc02c8bbd09e60d24019866b01c201bc18582fd0d96079426a813307fe0fd4193888e8353070c32381a8866f2ef42128337090204b40cb87ab06f513062f984fc890715a4260441b9f520e1420d860f050e120a289c78b0a2516ce79783e2872b0fbc1ca85af8b7e153a2cfc5b306f1163e1bc82908b0f15a422b83651f69160e36984531f52183a2b1cfa90835047e42c85390a56047a1f1c3eb1e860fb41f1854f8ac21be429ec2870f16146e10585139f9211c2287c54b0b7e14361f686f9099715843c584c1850e3f24241c29108e3114c1bc446197620fbc2d787b685473d641514385870a158a22dc3851f79115e34e856288371a747de440d9e923d7a1f5cf470a9d0f8e7a38f5e87bf116c29e400b801614f21e9c45b0a250f1e0058512850f3fec14341bd9ff606f21bccffb06f10ce61f18599133e0f1a058c193016105262cc8148839f0f7c0e7410b86722efa042c10b01090f0e0e1847082f31e9c0bc436d8cf223ca1a5c71b17650d0616c8340802300441a54351881e23d2171c58307d50a0633d850e83df04c422b402d801a00b20e2c5990785069e3f18bb882630acc20d410f97620b640d340a7814e120a00bc017177e2e0c3d78281021e2d44503843507a61cac49a83d904122ee439683f908c21de44a1895f0bf204c455282e3176106562be857f122e0d84471411b86a22ec203dc36100f5043e5df87af1706005c5aa8bb9177a18a439688c307f2016410e82010afa1054395894281cf0db41c940178de20f645df8b5517061ebc00b8a07086a0f4c49e872b126a08245dc83f900b21454132877903de2edc2ef893f176209e408d4017977e2d545c187af06d62ef400b8bb7055a2ee427983f900b215ec28a82d90eea0d84395834111fe15f413c86cb059619cc03b4087881e13ac2c340179f6e2ef424a8e211a9e25f422d853d0c621bc47938bbf16aa2e0c3d78ffb1eca0dac7d38f3b177213cc1fc80590af61d1c13c86cb01ce197c2b580e1002e1794315815904ae059c37f810f08063f440da880d1da634ec0aa897909960b2c24e847f000a1eec2068543038a0b2c002805907f213cc1ec85f3032a163c3088763010e14320cac929075e065416241c59b761ddc20d8e29098e134c1c3854b07da07142608edd1066382c3f5401787f21d1c32f8bbf16aa2e0c3d78bb110861c6456180170d76163c373874b0a3610cc3e985ed0b3d005e5d8884307f21d1c32f82790af601642798695048a0ebc00b84a50b761ab22cfc32d0b3d1a5613c805907b20f142d682ef06c20b1c3398926821f0ab426c810f0a2910b63c1843284032ef4279820083eb2d6c0fa432b855610b218bc32b109d01f603e8154816b02d41bd41ef81be020c36c80630cc9062634a8189120106a60f7880a834f00dc26c81a9034e0c5a34bc4d90f1d191608187f28b5f0fbc3c88792814f2d8405384848a8b2efc5aa86fa862f0f9c156831707470b0c32980830745073e0e782f3027209fc31f41df8cba25b2055c1df17061ebc055843483bf059c5de41b589e6056402c83f903be1cb441f813711da22bc19a81b483bf0fe436582790ad6196432f805909e61ebc0ac8b55002e20340aa854502b2016427987af16aa005c2018b83108a13940ef87230b82163c33a87650959077e403805904f213cc0ac8381075e249400281df11be066c050869f0b5d15165db82d90682065c1c0893b0272163a28ac2d91035131e71084950a890fae263855307d614522fdcbaf0cfe1c6429f450f8e2e1a5a0e2cfa7038a097c2874587899223f20f4c18f0b0e17b40f4888d086510c62bb85ca823f047c434436d8bf61d041b6441f93fa107a216c431085a23c2299cae1055d110e32285328043008400f801912062eba0abcd5f0d5e3572089ce210c921fcc089834f020e110a092c1570249013602683ae8c17034445d45c18e4620da2c9c10308ed081e71b82071c69041601180210389040e0818105012d14ae084810b012d140e00c801b03890dae5df87af06d5132e44482b286db1ce40f841f586da22a40fa44438d821152032c0650585101e5db803707ce0ab448a8c190f49100e3d0865b1012005a06dc60101b50486090871c87730bb4455437d977e2d4427040e787f2039c1be43b5904618521ccc9c712950dd62958f2e867b375c19e436d96b6164a1b5cb8311f50c362e087fe85cf154422142cd976e0b641a4830c858317840cd4267892a128a050c829014109463968182816b02d42944181883a0602069c3f901a6175a0c0c2b1055a142a0bfc7f30a65034e02e80d282272ee43f9864905ce1ef2050c0a1177d02965dc82ed080502864158bb9014a0fe443180a10ece) (ReplayFast.packedGroup 6 0x4041ec893702422ee42d685df176e0b643c64251804e2efc2cc856f06fa2ee4150859917723c9c03c82511da60a942cc8bb9176204841ec85ad06ba0a52152cfb504a90a861288bb6816b15a424182871f863f1414884ab016a0de212acdb903e6388424a83df0002392c1ac8bbf02422ee42b385d3164a3e9c77483d91eca3cec5d88279048e17741e2868700b225bc3ce825b04aa382c0388fd104060a9c3dd88c9101e08ac3ed877309f2139c18d838702c63bf42a5885907da16fc37c878b090603941d8400387de000c7a783a706de109a14ccbb1024216641ec85ad06ba0a565df896f0f3a1a5457088c884a304841ec882083a7116c3078470804f1bc401340a795861dc421c4027977e009c5c0892f16aa0402013c0a703f62ec40538bb715863b4c1ec8bbd000201e42cc8bb90af6074c01382ed0789009e0008bb91dd23c9c5de8db903e6392c710849507be0d6434381331c16080c3dd880f0fb61dcc1c3827907b20f1407e8bbf0ace079c5928fa71fa22ef4279857b1eca2ec456183651f6e3cec03c82510e1e009c1158329063a120477e848f10b2185c2874251977e15bc1b48bbf0d561a5432f87650ed20be2116c93512661dc429b41fb97622edc5df87a716aa0404395893512662ee42b3859505be14da0e9c4f3176209cc09b87570752077c0e988cb0baa098c2eb870f0f060c2c37b41df83fa1d5a0e9c61d104d029e5df8b55011a2efc5aa87a717720b644ab85990e562352046cb81125e040203cc6f1014e023403c8bb8829b27ec47d87030e7d01e60908bb702da05c416382ad177e24bc5de80790aaa079a090cbbf125e2e04503893881530fb479785610fe60a1c2818103041623ac2cf40a7811a2edc0b8816d058e2ee41fc851481472d540ef408d8de22ee40518bb1011a2b0c0ba88cf02e62efc5c0889b177a0da427a8949014d0236000817502e62efc5c087cd125e1e9c5aa85771b7207cc710849507be079c7748f271e762ec456188cf11362ef41b28fb71f4e0da418a8fd102e205b472582c70af60f643398e0b034602044718203044e199416482b101521eec2f68ed3011a0724175880f06b2134c3b9899b13420e1c159815f03f638540e981210ed621a46e7853904d60fac3f585270c923cbc7a1840d052e1584143820b06f2114c7e4878b10ea0fbc475814d0bcd029e0b880a683cf1bbc5df41e39c1607ba0e2cf430f8a21d414b84ca830f2ec442588c708c21e5c3e5411f84161be428940f9850e0ada061c3790415028e08f86f1177223345df88d30e6603f45d88ac302e22ffc0b6817502e60b1c1ec8295090e0f2c0e285850bbe08fc1168bbd09e6124433981a3128202043b882270cca180c36280ff05ea12b403185010186179c09c876501f2028c2408197065e078a08fc6f105322ec45df817102da0b1c1ec8bb90b5a177c5de857b04a200040b68171058e0f645dc85ad0b16161411f8bbf1762177c5de857b0ce62504040866500c6061c32f8ac30b3205cc0ba87ad1f4e0d947db83691fa2392c3d38b55023e373c3b287690fed047e7698db903e6125471083df06b23ba45dc8f271762251423f87bb101e1f6c3b9838703ce2164082826b023d079e6dc81f3128a3c9c7698f3b1eca0fac1f183ed1e5e1584143820b06f2114c7e4878b0df216fc7a8898f08aa1fcc7788edd10d2382c70a41879bc6379436681f103ce061a14cc17102da0b1c5dc82d911a90a4e138831e83f307bc3b041e585fa0aca0dacfd108a503961fa80e50d9506262378662830f0e6c1cf8bc8830b0ab41f383a282c73d3c7a8839d074a17220aec5930a5d056e561851c8003000437840db8ab6194a00bc4d908150006000801701b5048e1958bb081b72efc3d788a4816b241c2c140ab89e60a4a047c2ab0169000600b80010afa2efc5c1892f0cd100065dc800107f203843654001811e00045d88bb9177e02aa047c00117622ee45df8bbd036a0f645dc8bbf0f5e005c4978b85177a00045d8836b018a08045b08577011e036a062c01f0189036e02c8bbd09e616c4011827900dd023e4888bf1030a061c14c8475084a0204152815a80df15cc443819680670c844774001977e000400b87af114900b636a8083058100065df87af002e00042be8b550e8500060168279177a00045db82ad07ce2efc3d78017125e2e145dc808f00de2ef42798949003600ca037c201084a07e429184cf09aa023c5de84f300b208042128b610ab615940378484814f09e4047862900f615ec0cb85d50ce60454128402d8e3209e41b58bbd00022edc1568bbf0f5e005c4978b8510862d5447f804f1772101c02c84f3014e00045dc8bb7005a05b412282c70551029e2018077114e18b45098a1516422c7c25c85790b82218c17980a709e6016413c848d07f21292053c5490a46047420e85e109fe048c20284090336277c0b1407987ce0e4415080810ce5013e2be866880670e340194001802e2efc000818902e609e418480a480032ee40c484ef002e2efc3d78785125e2ef40008273026e05cc17184b7115e01e402781e50a4210041fa865f0912029a03cc08f12922ef402c8201084a065c5b0855b090a0784037c2bb01b500065dc800101be2282000c18906d62b0c00b8bbf177201645aa84ef02e6100c4978b8511fe1ebc3c288430002))))) (q (q (q (ReplayFast.packedGroup 6 0x113a096c3650841048e0ae88ea821f0fac793808f0a1a3cbc2df87f30a0623aa05ccb83086902b635983da81573d9428640a38a9a1b4c1f6841a811f3cec1f58f43081a143203ec4190c09009e5df892f0eb9008e5df892f16aa171a00ecbbf16aa138200dcbbd1f6e10ec19b40018002006c139802704ae05641278bb903fa07fc5df8023140e1e9c00e812116a21cac4a1405183ee12ba011c001003609cc013825702b2093c5de8bb90aea17542bd401d8002006c13980270b32174200dcbb9008a12547108bbf1772009c3788407003a04840008b53140e014408082650bbe36ec0f983df1c9605642c2858b021e3b4c1ac825710fe239c3d387290e56137c00d8fb507b23d9479385e504be01f401182ab06f6127417081dd1c1606b410180bb0f76203c15984d3070e1ddc0e9407d8002009c0ac8257177e2ee4203801d02422d4c5038051020209942ef85950f4e1cac2fb8573023206ac03e827906060b7c03882a7155d01f612b8659060601744a14051804e00042cc863a80372ee401386f1080e00745df8b53140e1e9c00d80270002166431d401b8882040439482650bbe01140ac825710fe15d45df87a70036048c2d8401d8de200745dc804584f215aa00ecbbf00fa15f45dc80270f4e0adc47d840716aa2ef412b815900360114467892f0aee16c400e887f177e2d54279815902ce023c1504045804e2efc3d38bb9177a2d5415b88fb003601f450a857d080e13cc12b81590aea15ec0b3804505760ad42f18573032e01440518319108d028e15082511192234c3b8832d0346028c0c18401046e04cc1c4823503a901165de8bbf0f4e2d5400d80590089023e12888c8808b2ef42bd857507b213cc12b8159177e0a2404781db00620d4c1ab8045019202040c18133022e12040ea86a50916135c136408f977a10940cb85b1090202b42bb8133126e182200dc4f30036008c02c815904f201ba03ecbb9177e1e9c15b8b550e5601f4041866500c6196203ec11f177e2ee415b8b55020209942c280270aea0f643d3872b11f6245c5de84f304ae056403e8bb9004e2efc3d3816716aa1cac20382df053101f643f812300fa16c404782011202075c08c812d017213440ca8329096602aa0cac3c907e20cbc136806e80fb2ef443f812300fa16c2091c123032901f603e8bbc856f000401385990c750a967e885bf0df207ea026c1db04f2013214ccac3177e2a9c080871504590a566dd82b284ab2efc5aa832d020107ee7db8bbd1f4e0d94265409d8b960b1a013c6f1177202740fd80270afa2ec45df8121127224dc1ec85ad0bbe2edc16c8778813b009c5df80010b322e041ec8bb90b5a02741b0867304aa09cc4a683a9015e175212acbbf1702166414a8bbf1702166401383d90b5a02740fd83610ce63c9c4ab8ed304aa0a640fd42559f6a095214ac957176d07ee15b8295176e233c01382a50afa07ea14ac3d9177a009c209841517720a942be82950c450a161fb858b05090ade1ec8bbd004e104c20a8bb9054a15f45d882b7176e0a5431142b7977e15f45aa8101081e24d44998536854b2efc2cc8b8117720f642d68361177a009c20a868683d70b945db41bd9f523f2430681bd057e0de42cb41e19fa2120a08dcbb110a2046a072c54d0fe60fb407241d3977e1e9c24a8e211da638544348edd0ca215343f58527109e3cbc3e286f9057a1584143820b06f2114c7e4878b11f63e9a08fcbbf16aa01e2072c5611e5e0a1c3e2811e811b3ea40e94079811a2efa02bc3eb07da15845db8fd107c60a1c797820b06f2114c7e4878b0df216fc7a78f51074e263c22a87f31dd23bc2013c00100f22efc0138a0700ae2ee45de84f3129204dc13986291182196407288af0402065c2b2855b042607842e4824e80af2efc02b8bb717720b640f58937125e1e320f5c057177e009c5038bbd176e2ee416686f1055a2d543d38c7d13f601e42bb84f307b209e402c83f9068201dc0cb82cb01060b0406e4057977e009c5038bbd142a284c63e80791762015c0d18361044e10443b88bb903d616541dc41eb97622b0c27b85ed0de20d840408665177e2d540008aa904a20a94132858b0b0a196407282a104f201741cf824f03d61cda152cbbf16aa2ec45618aa904a21bc41b087a70aee238c15582a184f201641fc84a480af2ec45618bbf004e281c5de807917720a842ca826503ce0adc15281df0af613cc02b42b7800201e41508595177e2ee40138a9b140e2ef42bd84f317622b0c113819d0bda060c099827900b216ac2ee81d504c610b2150cbbf004e281c5de8bb90af62ec45618b55142a284c63e8079054224d419684110ee20674554818304a2077a150c1e7177e009c5038bbd177215ec2798bb1158601e415082a503be015a150cbb115862efc5aa8a07177a28545098c7d044e10443b8819d1552060c12881de80af060c2eb805705410a9632e8b550f4e2ec438786bb0fa61f3c27f874b0ea21a8a150c27907f20cd425242518eca1da4482865883bf09e44944027804e077c15081df004e068c1b0825085432edc1ee8295977e1e9c5aa84c50e560204345425187b22ec45df8b55020224bc4998bb90b5a165416f853683bf009c009800d177e16645c088271771009e5d88027052a000403c82510b32077c01381210d0e2ee214acbbf16a2) (ReplayFast.packedGroup 6 0x7609f8bbf045a04fc28b8bbf04e2059c79d8fd1177e1e9c09f8b5506fa145c0a980971c963b4c7108d39083212541ef8359003a3c9c0038fa71eca2edc5d783651a9e0fe40d988b500fa11fc3dd880f09a60e1c0458dbb11923ba457087731f6e216404783eb0fe6143477885bf1dba06540de408b977e1e9c00e8f271c963b4c7108419092a0f7c1ac857b1eca001c7d3813f0a2e3f440d9807d08fe1eec40784d3070e373416082ef176e0fe445a8d4f06ca3cec5d784e516aa054c1be826b06f621a476e8651031a3edc1a686670cbe022c49b8361058e1cac0f3857f05e2045c0888b7b0aaa118c0f8822f030214a2045ce4b1eca3e9c7e883650af606cc6e6818d1f6e1bb45708517177e2d547698bb71a722ebc139872705e21b742da84af0116294c1f78b7b1c160d7c05685bf031608ec37c82f484e716b40d983651fa23d947258e0b03163cbc1858f430df2028c7a7890706fe0454284868684e32d543d38153177a14641c6834d0dda24ac32f86590b6d08b608381bf97622ebc5db870f02361e0427287a716aa0df41fc88b502b623244e78ae50e9e1d2418641bd8c9e21a20c6c3eb1a722ebc047850d109e16fc2938f4f1ea20e9c0ca849b08f1062e5db8d39175e213c2938655054218d2053c2dd014d04fe5dc813f0b2a2efc2cc8bb7175e062c09f85951fa22efc2cc8e4b1da610645d98dcf03ca11fc1e98359000e3d945db81590bca06f41398e0b1c2a22e440784d31a9e259c02c8f3b177a177c49c8dbb123a09ac79383b5070e194415b818c837b2ecc2f2813f0b2a3f442c58585177e16647258ed30832373c0f2847f07a60d640038fa71eca2edc71087bb092a1e9c5aa801d101e23dc79384d3070e011418183f91c161b2c70a80ed10d23b743288171177a3ed42ef83491b763cbc135831683172ec407f822d16aa04020bac3b10a9d05c65d986cb00b209e40ac84f3075e09c41c0818b03220e5a0b4c6590fa202440b68686827f2ee409f8bb717622b0c5d785f510a22efc5aa8bb30b7a091c1fc88b5053205d40b8816d0dc60b1c19c86fd0b4a1b2c35e819a827f2ecc0ac8246827b2ef47db83650ac206f2003cbb7063a001c5df8b250b32165426287b50279001e5d78bb7063a05a4003413d977e2c9426287b11235001e5db8abb177e13941a08b250f4e2d5437281e70882145c1be8937126a0cb45bd886b0ee217ac1c7861f09da127c0cd8a23121e244c117813d027e1aec4aa8007037d0c765d78bb7177e1e9c5928bb3063a13142cc8246873715ec09a413b976e2aec09d86e8863b05d40ac831c81cb216407241698efa1f440b4831c821f3bc408743918c3e05160a2842903350e3e1cc8bb882772edc55d813a871b14cc5de413b8276127c5188259845e10fa0e3c3d704b2071a0fcc3b5097a1f5c6dd81f8870b040c1f7437d8cb6202435d41e388f6078a026c159009906ce13c85a682272ef40b48966820b1fcc2958d39175e044c3f98105036500162ff81cd000a01ba1bdcd3900fa2ebc32787ed06cf357c6ae86c10d520d7a0adcbb7176217d437e815a86af2ec4208853e82832ebc3258809028102965d9827901490d4e387853e868316445d84333975e190c199433786be0d3a197c199033e251c379432b8b7e065422743278dfa0732190cbb101fe2b0c48f431d8cc22ec217ec845106e1b9417e43198a6a1b42185c83108190c2679d83ea824721d4091887085fb107c34242fb858e0f541e642f98f8624d426e42f59e5e14d4051cfa701450b961638514859b063c36186e70ffd0a0e17685950711097e5db88cf15861572055c599170202aa103cbb900b222fc030889083872ebc5d888490bf506367d383eb07da3ed41668f2f0b7e3d0c172410f857e191408740ef9da62edc7748bb91e9e3d441d383a1131e063205acf3b1f6a2ef47a1840d016903b67e18fc5087a097c25380ed01dd00fe01f830e8267070c70a8d39175e38a43b08283040e04ca179c3f90a290ade7748ed31dba3bc46e78bb7177234e45d78113097e0ada175c3ed1e7616ba07cc20307a502b66af8d5d039a1ac405640f19f4e1064101807d1172203c2928e151c521d8427d83871dd2069c1f583ed0b7e1be43c5856901f20a1c7d4820b0da60de47a184531e5e3f24078864885cb1be4369878b1f5203e62b4860f01f10b8e21c88d307810b865de84af0e3e1c941968519177a10d43df8050859b3ed45de8fa71e9e3d441d38493131e1cf479385b2820f0bb416040b59f4e1be43c583ed0a1a02d4083873c85830fe41c442bf8886023e1f5850d011e173c2df42bb84be023a15bc84f0fe61f1c22440eb81d61c12077c0ef17910a9e3538366821337345d98bb11b7609ac08441519eca3e9c5de8fb5140e2b840478fc31f8a054425589070a9a0fb41538f3b1e850a9e20686f91f4e3ed40478fc30f16054405a42a19abe357436086a908a90a363918ab515b621f20f8c46308d2112a0c6c1f108aa0632144c87b0d6a125c32640f19f8610f429380f10ca904263f58637021109b6082852b036506f67d38365037908de11383c0821334e45d781090fd5075e6af8d5d032a03cc07a801b8b7e1be400d41ab89460a342ed835f0fd504262e6844f0e1604240e6412d8da6205c0968482832b17fc0ab88ea82bb0e141934133839a)) (q (ReplayFast.packedGroup 6 0x1be415e80ad025a03bc18c40ad902e120c2cc815c800f2ee40038baf0196043c0568bb110a20d4c5d840ad800e048408780cb015a2efc0038baf176e2ef41fc81130282068c3da836d0cbe167402a839a8283042c003411387f206742f5872511b2016c2ce80910735043e5d780070cf219f408540cb815a001c5d78bb7019604145d78bb110a20484089853e820b04844ba40cb8cfa19e40828bbf125e2e0441f80ca820b2ec45d98059177e2e044678121044e2b0c5de870d0c661a42065c1b7177902b65dc80070196043c044cbbf16aa1e9c1be8d4f1c963b4c7108419092a0f7c1ac8baf08de2edc4e38b8102f2233c090811f02b61bc4509810b07f23e9c5de8fb71e4e07dc2f58ee906ca059c46c87131fa203cc02d8dbb052a11fc3dd880f09a61dcc1c380ad0cb21d8c3b38088815b3734135810506f60c244348edd015a3cbc18582970ac20a1c105837908a63f243c5814510d6201c0a0414587de21d479d8f42828322a435d410f800e2ebc237867d0215032e00380cb021e001c5d7846f0cfa042a087cbaf176221442378bbf023e284c1ab410b977e089c08f40cb976609e45df8b550f4e24bc0ac8b81004e133463b855507f2091c127856b0196162c0908171177904167698bb71a722ebc42c82a108320acc23f813107f6203c328885904da0e4a07acbb7176207045d785f510a21e9c4e388cf02b61c3c3258141023614445a18b4f054d03ce5db88cf175e271c42885f50e1e2b0c37e801b010a19f40a2401b975e271c42885f50d120ccc113400797722efc0038a07177a0d947db89fb1f4e31f4082857d1eca392c7698bb71a7210645d78d4f07f2042c0a9810b000e2ebc0828bb7177e353c5038bbd06ca3edc4fd8fa718fa15f47b28e4b1da634e420c81670efa3f442c2858b021e37340a8807d097a11fc77483d306b23cec70588b91c2a203c26987730de23c9c1c380a9076a157c6af8d5d032a0a8407a80f30a9621641f6801a82a3001c2be8bbf140e2ebc082810b021e37345de81671fa2353c1b28fb713f63e9c63e8f651c963b4c69c84191b760a5423f83d306b209ac1bd83fb101e134c70586f11e4e0e1c79d8151027d054e5d88db9029621442fa84bd0e1e2b0c23f843305fe0f4c3c1811d06b215ec1418fd11e763ba40a9827509e60d5411281371195054e6e6826b07860fec40784d30de23c9c1c380a91c160ed20a8c1f906ce0ed209fced31a722ebc76e865106120d241f68f2f0ac21504143820b06f2114c7e4878b0df216fc7a78f51074e06544c7835f0891043e13a8bbd09e6056402c8045026e2524037c93b00dd042e0038baf020a2edc5df83f9140e2ef41b28fb713f63e9c63e8f651c963b4c20c8e21092a1e9c5aa86f107be0df4793835905063f440858007175e04145db8bbf07f21bc41418fd11c963b4c7108419092a0f7c1ac8f270f4e2d541be8a07177a0d947db89fb1f4e31f42be8f65021e21442fa870f1586021477480970a8e0e1c79d813f07f2011436581b3060616142c58199033e0a4a09fc07d08fe1eec40780a910d2382c70a410f800e2ebc0828bbf07f21bc41418fd11c963b4c7108d39083212541ef83591e4e1e9c5aa837d1a9e281c5de83651f6e27ec7d38c7d1eca36ec14a847f0f76203c26983871e76043c3788f271c963b4c7108d39083212541ef8359000e2efc14a847f0f76203c26983871b762ebc1fc82831fa22d543d38d4f140e2ef41b28fb718fa3d9427981590bca196413c8059008a197c37f8e0b100e203400281550516241c0e9410f9b9a09ac1bd88691dba1944184834907da3cbc2b08541050e082c1bc84531f921e2c37c85bf074e065419b410b9762052c428870f08fe186c3908ee90f76025c1f78547101e0e1c3b980e51de23b744348e0b1c2902b677480ac81e3382c078410597722ecc003857d177e281c5de84f307f209e402c80450d96041409b89490e5a259c0f481ca820b2ecc02286590cbe01641fc8d4f177e001c5038bbd09e60d947db89fb1f4e31f47258ed31a7210646e781e508fe0f4c1ac857d1eca2ebc3dd8b550de2203c79384d305060e1c0828bb11b7209ac1e188691dba194479d8056820b2ecc0ac804d0606073c0c8842511c100760988e28800f00742ca8599027e2edc08380071f4e04fc00e85990b2a382c0824107977e12bc38f8725021504167258ed31a72106407c835904062ef41b28fb71a9e2efc5db8baf09ca3f447b284950f4e2d5437884c502023c9c58f8933126a20440538ae515b636ec4378ee9056607bc79d88b909461d84269838701533c9c76e86511de20c24054834880a32efc5db8baf09ca3f447b28e4b1da634e420c8e21092a1e9c5aa86f105c20f7c26281011e4e0d941ac8b1f126624d402880a710223edc5d88dbb15ca2b6c12882b31a9e21bc7748dcd08fe0a2c1bd87bb10d2203c76e865109a61dcc35a8ef10692041479740ad9de2041200ecbb9020e2edc5df80ad176204fc0a880ad176204fc5df8bb71dd23f447258ed30832052c23f83d306b212f46dc801d000e3e9c7b2836502d20fe46e688b504d623243f68ae107f63edc40784d31e7604440874151977a2b8446480fd0581044613587ed1c160ed2087ced30ee60a2476986f1011502b63be801c811f3cbc0a8408b8ee63c9c76e8651021d) (q (ReplayFast.packedGroup 6 0xfe41c4857b05de1752047c08b176e029402f8bbf17061e1c7db8bbd175e2ed46a78723108a3f447938ed30832388424a816b106e0bf41ef8f650cee19d47d380a7095a0d947748dbb1c160acc101876f1c2a150c2638e2909a60e1c0478b5504a1023e08488330ca20512046c09701c9022e5d78bb700be02940688bb480e32404212841d12b214a202fc0a5176a001c5df805f00e207f40ff808b01e62ec40038071176a07f40ff808b02422ef41fc839b00aa083a045c5d7058101c602f8bbf1c9602947e88f27176a001c2dc8ed3176e10645d78e21092a0f7c1ac8b5506fa0fe445a8d4f01123d9470582030f76203c26983871e7602b47d3808b175e001c2dc8bb5014a017c5df8b5506fa2edc0df83f9116a022416080ad1f4e3cec7938e4b1da6388469c8419092a0f7c1ac8e0b04061eec40784d3070e3d946a78fd106ca0234177815904f2016432c856b01a6092c02e806d00e2026a046cdcd00fa38544348edd0ca2136c0c582bf06123cbc7db83ed06163d0c57086f91192028c22b8dbb074e0654143835f04760a4418c808c81172ef47da8ae1140e23241578dbb1dd204cc76e865101163bc435f81030fe6023a056cbb7177e139455d8b2511f61b9422681e716f624dc4998935065a0e3c09d85eb187a127c276822f1462147a044cbbf176a2ebc08f846f0e5e022204dc4f303aa24ec0c8875880bf001c02f81ff03fa16e407c85d7177a2294160405f976a2ebc04d8e4b1da610645d98dcf03ca11fc1e98359014a2efc7e88f27000e16e43b7880f09a60e1c5aa80ab1eca02b41f4827900b20b042d682ef05d2017c1b182c70ce61b7c03889291c162c941158e15063621a47748efd1dba194477883090fe63cbc2b580b4815b029404d80ab1eca2ebc5db8bb5177e2d547938e4b1da634e420c8bb31b9e079423f83d306b21dbc40784d3070e12547108bb1158621442fa8db91fa2001c2dc827900b20fe445a86fd0582382c70a88691dba194418480e9039a353c2b586cb01a63cec22786bd00e624a4293827b07ca3ed44278ee9025a02b47d340e9828e053c42b83ac81572efc5da8baf023e11bc50980f48137001c04d8bb5020a07f40ff85d70581026e5d98159177e2ed400385b916aa09e402c83f9013607d44038bbd09e6249437f813911521ffa04dce4b176610646e781e508fe1dbc4078ed31e4e2ed45d78bb7014a382c70a88690ca2056413c824b04a60fe40e38059177e2d541e9835909a60e1c07e8fa71fa2001c2dc810f07320c941f4805f06c60bbc2eb809b1e761b7c0368071125204942aa81d104562ef47da890703b6064427c831b086a152c2df844501560dbc1d880e90375043e6a78bb301fa054413c8f271c963b4c20c8dcf03ca11fc1e983590ede203c2698387176a12547108fa70bca05640528fd1000e16e45db83f90cb215ac45a8e0b00ba043c70a87eb10d2149c76e8651109e0c2479783ed06161be40fd88a50d0e01c449481d11f6a076c15d415184f205645da80070b722edc5d78f6507f2233c08f862d08de042c090824b08ba15f42aa819d0bd619f45de86590ad61b2c1978391002a017420e868c821f34e45d7826b0abe0c9c6dd40f98af603e207ec0070b722ed40878bbf164a2ebc0f3893701fa0fa42d640fd975e001c2dc8bbf176a05cc22680fd164a079c49a893311f62dec5d98bb709ca054409dcbb715760e0c09d85f10bd6066c0c788990d8e09642854173976a001c2dc810f0581054613c845c81eb2ed45db8baf01fe2ec4428882d06ad02962ca80a505da0b02052c0a5175e2edc5da80f5000e30144e388cf02422ef41fc81670af62ec40ad85d50bea214402a86bd01a903d65d9817302420812052c0a5177e2ed409080f502ce2ef2052cbb302e60292087cbbf170223ea07ccc050c3a1752037cbbf021e1372011cbbf125e2d542cc88e90045001e5db8baf000e05445da806f0067233c33f89c7177e13943d78845170624bc4db8bb913c2277c068828d0e461f0442e803280df2ee45db800702a22ed41b58fa71eca2efc5d784e50f5e21145c18fd11da634e420c81790f0e1c8c5de8fb71a9e0d942bd83f910c212545aa85450b823c9c33b867b0cea029c1908255098a1adc2568dbb03621e8c3738b1f0fa63ba456d8ae5056621bc70582cd100611fc07c88b903de01bc32f865b0a86128c79d8dcd0b3a134c02a8387030602a403f835f066101be27a83f900b209e4396806111da01ba0bccbb7000e05445da8baf01a32ecc5df87af108a2e0c1fc805903022efc5d9817916aa1ebc5c184c505f21adc10482790b8612b432f84f50c4204e410f87fb0c7e1f4c05080d10fca0b5c4bf41818cea28545098559031e082406880a1107905e63d78b83176203fc38c8ac307c21a140b88579126a16a20b8c7af17062ec407f85790ee20284305406f9772056402c8279026e0cd40374151800e05445df8bb50f5e2ee40b88167038505c64528bbc82d3152c0e2415d977e0b7412a415182a22ee20a9c8eb0b7d054617683f90b2a0e220a2c2b31c2a38a479d83eb0a1a16fc2498495061234e45d7808b0a1a0cac41941419e76075a096cd39056609ac3f68e291e760fac5d7808b0a1a20cc2df819508f1001e0038bb4821f31dc26640ef86ba0a6a065c67312cd02b6797830b1e86) (ReplayFast.packedGroup 6 0x3e9c7938fb7008a203c14f87db070e152c1f68561050e082c1bc84531f921e2c37c85bf034e1d8403782b30eaa3734088406f91921dc447286430a2203ac212831f09fa133c2a881e280c3032c5d9405f9586233c02f870f00c100f620782d90b2a132431c817d007901865d785f510a2006c46483ab0b19017e5d989670e5a19ca024c57b005e030417940458832052c23f8e0b117100fe5aa8bbe801b2efc02e8bb5000a2d543d38bb905b20fe43ba81010afa00fc00a8bb1000a2efc02e8b55176a1e9c5de800d17720b641fc8775020215f401f80151b720bcc1b08f3b0712162c2c283d508563f447b284971dd2125471083651f4e3c9c7258fb71a7210645d788510e1e12f40228bbf177a2d545da87a7000a2ee416c83f90eea04042be85770af62274156827909e601643398077040d01166e6807d08fe0edc3b78547101e0e1c13587ed10d221cc2ab861b0e42353c1f780f0807f2efc5de805d001a2d545da87a7000a2ee416c83f90eea040450a8a130afa15dc44e82ad07aa2ebc237882d0e0208dc0fb819d007e00145de8bb907f2067401e8fd11e4e125c7748e4b1a7210645df8bb5055a2ebc237804517720fe444e8b5504f2094430c8093040d011603e83b70a8e0e1c23f876f101e373416c889d1c420d947d383d51f6e214425e86a10bd2016c3038d4f09fa0c144758425068a1b0403380611e76157c05e83bd04de21a410c81a71b7205a41a7895a807f2ec426c809d021900f616c859506a205ec17d4015805e136415682d907f21dd421882e4802709e45da87a716aa001415683d5175e0b641fc84f30af6016401f82f3008a1dd41b085770ce613f403b803d062500365df8b55176a2ef40028bb31772005416c83f909e601643888775060a079c080857d00be003400982c900921d1a02fcbb300b209e43398929124a22f422f83010a4500fe24782d907f2011416186cb007e109202ecbb5177e1e9c47d4057977e2d543d3806e80a306a403e403381722efa012cb830b8100160028bb880473cec0914005800a1bc45da40078bea2144561870f0109001600380330486008c01980a51fa23c9c5da80070b723b4c5db8419175e392c5df8599000a373403e847f07a60d6447d80431f4e2ef47db836500ae001c01281ff006616640528bb5176e008c0218bbd00a20e6a02bcbb11b7217d44288ac3097a1c3c04280f304d618bc7748f650fda0fbc2bd83fb101e134c3b9838700ae01442ea4057977e21a45aa8edd06fa3bc40464051800e0fe402a820e804b00cc0038599014a2ed42dc88fb176e008c0218bbd06ca3edc7d38e4b1da61064002807d08fe0f4c1ac8dcd1fa23c9c3b7880f1a9e134c04483871eca3cec0288f3b014a00cc00380230b322ed42dc88fb175e2edc0448f651e4e392c7698d390832001403e847f07a60d643b7880f09a60e1c6a78043177a0d947db8fa71fa200947748195037a02a2028cdbb04d60dec4348e0b027d00960198007176a2efc2cc80a50b7223ec7d38023175e2edc0448f651e4e392c7698419000a01f423f83d306b21dbc40784d3070e2d541be8043177a0d947db8fd10bea2144561870f010a3ba404b877301ca3bc476e88691c163852002c033000e166411a8023014a2ed45db8baf000a07f40ff8043177a01440198007000a08fc5de813709e622bc0ec8059046a24ec2c2858b008a19641f9857304260aac0ee82b500490146279813717621c3c08d87830af6232a021cbbf140e041a012c47d05a900165df8023014a2ed45db8baf008600cc0038bbf0b3208fc11a8e4b004602947e88f27176a16e47698bb71a7210645d782e111f62d542798fa706fa0d946a780450cb2016404484550cbe1bfc7b28051004a2034403838702aa001448381a908fe1dbc407805710b23ba43b94057940e0c247db82ea80872ec407f870f02361d443aa874b11921a8c3b840259c42106424a83df06b23ba42a340238066001c1218f2708322ecc6e781e508fe0f4c7698e4b06b2001c0118e0b1172203c26983871c2a00cc11f8967177a07fc0fe8bbf0b3208d40528fd1176a16e45db85850b160fe42eb85df176236ec2f2812b04d60ed43288309020a23ec21a8f651f4e24dc1f683c9079e3cec4b38fb51766084410a804303a212740ec85bf02e9008e7938d3908322ecc6e781e508fe0f4c7698e4b06b21dbc40784d3070e00cc0038bbf0b3202945da85b9176e2ebc02b83f90066162c2c28f271a7210645d98dcf03ca11fc1e98ed31c960d643b7880f09a60e1c5da8e2100b2001c5df8599047e08d40528fd10b722edc5d785e500463d9447d8fa7004a07d449e85df1b7609ac3f688691dba194418483ed1a9e011436580ed00ba3ed41a48f2f0a820d3c6af81570d523cec1ca4057976236e4067826b177a3edc47d80ab1f4e3d941b28d4f078621a476e86511e76015a02ecbb300b20d2c02684670b6100960198007177e2d542cc8bb50b7223ec2c2858b07f22ecc02c823f046a2ef402684f303be0ebc2bd81d90e8e011406983f300ba0e040c1809f03ba0ad416a819d0a0e0524058402387f200cc0038bbf047e08d45d98bb50b722edc5d789c7119e008c08f862d024211bc02286cb0afa089c2aa8bbd004a17ac038403380be02940458baf176a001c5db8bbf17061e1c5de808f0066)))) (q (q (ReplayFast.packedGroup 6 0x3d0c14b806110ea0ae40128d3b0bb2205201ecbb905da0f642178bb9177a1bc45df82650f4e189c592857b1f4e0f645d8803d1da63c9c5aa80011766019c56180a307de0bb47db84951e7636e40f98951097a373408f8b81142628540688d4f1c96119406280cb0c621b6c40784fb0ca20d8444a85bf0ce20a5c0578e2106fa026404f806f1a763d0c43a878b027a0a8c2978e0b0475019e5de8bb7177200f61ee8bbf0de21e9c1328627055a03bc2aa8b2505b6019c1b0803c81bf0fb442c82a481bb2edc2678892816f02dc28240db977e07045c087af0972012417b82cf04522f2a069c2971e8621d4067cfb7177a3e9c1b280ce81a3218425c8578819f1e2c0f0403583d62edc1ee827500f6220c0c1806b006a1d62057c27511ba02bc1d440cb9b9a36e44328e4b03e62ecc5d884bd128a382c04540c583e6251425d8e0b1171030e2df838500bd030616388aa815b16fc37c8061977a3edc1b28060812b18c425e8d3b07261fa4705844881132164056405382fe014c02f808881072e040a6401f806e0f9c04a8697003e020c0c280f7019102561568697058604640d781ed012a0b9c32940bf9a9e18c423c40bd97621b2439a40b99dd217f2056c0530f1202b205ac0970932217c43540b18d72225a056c30b011102ae07080df120102a669d8dcd1766353c3188019014a0d7c3f840a59a9e14c46e68bb30c82007600e86370fb9028e3d98bb0814324843af89071792134420b409f976e233c4e3815a813b2ecc1f788c715ba0cea04dc5311b9a2ecc5d88db9097a21943ee40999b9a36e44328bb3176212f424a8e210a4e382c3f540918baa049a047c8450b11023625d83c680ff01fc25d407780ee12ea045c7df0c29013679d804c80bf16fc185849300bd0136026830b1e860ae2002cbb50009021e15684d90f7215c2006c3ed010d00160068121000a2ee40068bbf140e022c2cc893906c60bca045c00517720f54410408987da1be4030406f88b20dd2030c78b08ae018403780c280e3158c2c38061052201c41bc40878b7e158437c80610f1601bc2c7407180de01c41b28fb50b89017e793878880a73cec02f40518832014423f83d300a6150c40784d3112a01747a78f51074e19444c780e6810b13c413b828480ff10640f2807c80ef14c44be833c80e33f2c0da406f9f9206d2030cfd1050d017e29683ea80bb0e1c1f5405990f6152a029c13107f5013e3f683fa809b1fcc7984045817e2eba00bc01700e1006600c80c4807f05dc6a78631026100265be8008805f16140e3402783fa1fd200acbb10cfa0052004cae50011009642883a711d610942f784fc8037054c37c40158bd20eac3504013908a19d42e0400d976a2efc5aa8013008a16645d7800d108a1ebc002816b004a19d439582f31771004e5d98bbd000a2ebc0068045002a2ec40278bbf0b32009c33a80870afa1c64422801b0ab205c40098bb8804f00145df800d0f5e01142cc8b55004e1cac1798bb8802b00145d9804f177a0ab40068bbf16aa136402285990f5e0f54029802f0afa013401f892f002a2ee2017cbbd000a2ecc02782ad09b2014c01780450b32009c1798bb8809f0dac0064045800a01141ea8821177101160068baf02d60112024c919177d01165d9804517622ebc006800500360f544108bb880372efc3d7867f003602844964045800a0f540228821177101165d9800d177a001402683d500a60ab426c8bbf125e00fe1b58bbf17061bc4017804f11fe043200dcbbf125e1ebc5aa801b0ab21bd4140400d801a2ee201ec67106a100365df800d0b3200145c082d9058100be5df893706c20b1c0f3857f0aaa172a006cbb50de2003200dc46f021500365df8005176a2ee416c83f90eea00342be8b55020100360028bb900b20bcc1b083d51042162c2c28f3b1eca2ef402e8bb5001a00bc5d8803f097a3c9c77484971c96006c76a8d39083236e4159847f07a60d642a3838707f200f47e883651f4e3edc5d78d4f009201146e6880f0ee602a442c839306120fb40a04059976a01642be811e80b300145de805d177e2ed4006802f176200fc5dc870f07f22ebc08f8a13142a20b402c81a301221c040c7859d0bd2206202ccd391c9601747d38bb5001a00145de889d1772125c1fc803d1fa200bc6dc8bb1003600fc25e8f271dd23b5420c82b308fe0f4c1ac8547070e0d947db8baf1a9e011479d880f0ee6216418480491b9a09ac3f68e0b076a12a4797830b1e860a5c2b0828704160de42298fc90f1621d40918195089101265de8bb90af60fe416c889d04ea0ab409b84f300b219cc10386cb03aa0a1418286b900ee02642ad85530ca500fe5dc82d9177e0fe43ba8bbd0af6227413a8bb312ce187401f8061026e13cc02c816d05f60404048807f050a072c18280dd0b0a15f4100809901b500be5dc82d907f215ec44e802f00920e6c1b082d300fe017c2be811e80bf109426c8bb9055a105c07d866f086d006e0028bbd00ba2ee41fc803d05b22efc3ba857b113a003413a8bb507aa392c561805f000a2ebc41f81670092006c33e811280bf017c7b2882105e63cec2c2858b06c2018438783e100de15f4171406f975e2efc5da870f0236353c2fa8ac30c5e088c428861b07de0c8c08e84bd1a7210646dc82b308fe0f4c07f8fd11dd200141568bbd06ca) (q (ReplayFast.packedGroup 6 0x3c00d841d1dd200bc3b9885900d2151c2be80dd1f4e0f74335801100022ecc00185990b2a2efc5db8bb917621c3c16c83f90eea2d540808a15177a0ab4007801b083a3ba43d385770afa0f7433588c1084a152408e8a131f4e37346a780770a6236e443284bd009e125c3188f271daa03440c48e4b1a760254705880f0116112402887890ca211dc012401180ba3d9417983ed002202b2010ce21013612547d383dd055a19ac5d9870f0c6216546e680551c160082016cbb705b20f740018bbf0b0a0a7418885230082024c165834504de00b2017c495000237346a780770a6236e44328bb3176212f40278003177e166440784a31c9600fc013c0131a7500961858006804336e44328bb1097a1fac41985fd01861e2414b8f4300c2008c43a845111d634ec4288798803701ec460857b07f22edc16c83dd053a07ac01a869b030615fc048401180062ec4156800117661c3c2c58f4f1ea2058c4c4837306e2263c28e802504c1003e5db8003177e2ee416c83f90eea166402b400d80f604d2005c5fd00ba02241f6850300360182003c297009a0182001c003000e00045d9802710f1001e5dc80070c562efc132800300022ecc0058bb9000e18ac12b86570f3607f417480c080171e9c378862716aa201c37080670aaa22040b082ab058e030447185d680072ee400183f9116a2ee40038bb707ba00dc04340038002373401384951c42002c5df87a7007a2ee4003825717660994378862716aa01247938555164a0df41ec8fa7012e00343918b830cd2218400981430afa284c50a8d3b02ce15ec1b2807d00fe1eec0048f650b5a0d8479d806b001e045c001846b1da6150c6a786410c6200843a6801d0eb6128c20e84d300220da2006c007004e1bc45df8bb904ca1e9c3138b25005e00045d98b5506fa025c7d383d9164215547938dcd092a388400582571c96003400386f1177e2ee413287a70c4e2c94017825702422ef42bd862b00660d841dd82c705e23cec125804b04fa01947694033977200045d98bbf023e284c1548ed311563cec02585d70fc22ee401386f100022ecc5df803d04ca1e9c313811f000e2c940908bbd11560aa4315857b0afa0f645aa837d0aaa095c2eb81a30102238c08582b1006602ac20e81c900da0f640e482c5008a1fbc27183fd02bd01b6162819b0fde26842d0400d9eca16b41ae836105e2092479d824b107601ac03680751c1609a43dd880f053e11ac76984d3001a10d4333834d16f620146a7865d09d2128413e85310b361d84328805d07da01c4298859b0ec23b4c3c48ee90bf901c61858f430df201c4369809d014214640fb400d9e76025c7d38bbd1f6e059c1b28003001a2164774877280132e0c3918b21051a002425c838b059e11b2035c3d90b5a0d84343406589b2007a025c0271c9600045d98bbf177209943d38627023e001c5928121177a059c6a7897d0a620edc6e680770f76203c269857d0de200bc5aa837d012e3e9c79384951c42095c0b0824b0942382c13e859b01421d8444a86510b7e0a5c06788751e8602e43c4403381020fe41ec86d701920e642c685eb0062016c2d18016804f2efc5dc800704ae0f6413280271772001c0908bbd0af618ac03d84c2804f16b41ae836105e20ea44518033177a009c343403d800e2ee45db83dd006e2edc043401195c23ba47db877310b2003644a800c800f2efc03587a717722ec40328001176600443bd803b0bda00e4387825d000e184c370880703722d54349807307b2031c02585d70d0e0304090810b02fa197401e86ba80d700440008bb317621c3c032825d0c26093413f87a70dc2201c32b87fe80cb2efc5db801100ca2ee416c8055083a0d0c033c7a7100e06e40008bb310d62d5413f86bb07f2035a032cbb7002206e45dc805505b210741a188c10d3501565db82d907ba2ec4364800117661dec0dc870f017a090410d803904c60194187403d80022ecc4678689119215f427a8949059500465dc8bb1002200f4561800117662b8438783d902422efc50384e90f3a2aaa01ecbb900222edc4ab812080772ec4561803a802300f424a8f3b177200046e68bb11b7207cc4a8808d09762ecc38784bd07b2004456180a307de01547b285670b5a2efc37881e706c21e9c5aa8f27164a3ba47d38d4f12ae0b0434388651da608cc027854300ce38841be809b012e128c2a38773112a037a033cbbd082a0fe431488c10c4a02c42b683290439015600888cf00022ecc5d88ac301460fbc01e84951e762ee46e68db903e6254425d870f097a2efc378811f01061e9c5aa8b8107c22324793857d142a3e9c77484f501a2353c725846510ca013c40787db112a019c1fc8bbd0af6021431488c100f602bc4a48425032e02c4242812f042e0874110820d0ab6195c02a832907a2096c060860100d602dc3ac40679c420df404c87dd012e1d840d387e90b7e1e24069401197722edc16c82c1176e3b544298bb905b2125c1ec803d177a125479d80011b9a2ec46dc81f312a212ec5d9870f097a2efc378811f01061e9c5aa8265055a2e04793857d142628547d3866b01a215dc7258d4f0c622194027880f09a6019c1fc8bb7177a004416c83d9118202bc212854900d6243433680550586087435c40679c421f743b0865100ba019c3788f270f123ba42fe40678616) (ReplayFast.packedGroup 6 0x233c497862d009215dc00489111c9606843b08dbb0ca202e4774834f00ba017c23b8006803f3d94774800b1066382c3f5401b8022005401b8ed3000237346a78531011a01dc5de8bb3000616642ca800f00422ee42bd802b001a1eec2a18d3b0c822efc5aa87a706fa0f643188e21003a099c26984951f4e3cec03c81011eca24d477480a7001636ec0544015800237346a78531011a01dc00880391766000c2cc8595001e00847938fa71e762efc5d88db9007612f4432877f0ef6013c77483ef002a3d9400d801f005e004c14f87db1c9622541f680610df200b42df401f801e2ec40008bb30e1e000c2cc8595064203340ae401b802a3d940008bb31762004401c800f00761dec3bf83ef000616547748dcd1a9e01dc2988db910ca12f4027808d0c623c9c2cc80211f4e3cec69d803f04ce0a7c3ed889507da018437c85bf034e382c198401580022ecc5d880110072003c01d877b0efe0fbc561870f0c62353c0018bbf0b2a24bc00a8025060d00465dc8bbd00022ecc00185990b2a003c010857b07b23c9c1b28fa71e763edc5df858b0b0a373400f870f0e4e1c8c392871f176236ec725825703e6008c7698d4f0c560ddc2988865001a006c71083b7101e12543d38b5504aa134c1be822708aa0d7c0d187dd0306004408b87450ca20694705805d09a21fac293806f08b23d0c1858053052e3d94030846f10ea12c43af870880470b64032401f97722ef40008bb3000616642ca800f004215ec1ec8fa71e762efc6e6801f1da6009c12b8d4f0c560ddc2988077001a02343dd8e210a8612543d38b5506fa11541af80231eca3ba42a38033003e3b4c0008dcd1a9e14c40468bbd1766000c2cc8595001e00840138bb90af618ac00680770f76150c1ec825706ee2efc5aa87a706fa11540118f651e76388424a835f00523ba42a38fa70026392c407800b0ec2382c2cd4033820224d40538dbb10ca1f74251800b1066382c3f540299b9a353c298808d0a860ddc3188fa7176634ec32080a51c1606ac3f584d310663ba4005402387b2009c12b83771772003c5de80011766000c2cc8595004215ec315800d177e2d543d3837d08aa125400f8ed31b9a353c298808d00ee1eec2a18e2107f23c9c79d858b0b0a233c1df892f023e18b402485770afa284c50a80091c96203c2698023138e11bc085858d0bd6016c00b830501c20d6c02380d504be00a2011c37717660d7c6a785311f4e2ef46e68d3b018e1d343208e0b01c616c404587eb03721d1432880b90a4e028402c85bf0f12008a014c2390359008e77482971e86008c030400b8ee62ef41b28fb70bfa002c0818052804f007c769800f00062efc2ca859900022ecc5d88db9097a2b0c0f980a312a2353c3188027126e24bc638893505be3d941b484391616089c2f6803b017a1d243a787530b0200cc7258281005100ce76980011b9a07cc4a8808d09762ecc25e8865009e150c0018595001e3ba4561859900423e9c79d880f0fb6002c1c9892b1a761a3c0b740279a9e00045d88db903e625445d9800f1586028c00185950b322efc1f084bd003e3b4c0108fa71e76373400a8f65004e392c01480ff0d0a108a013c08d097636e4432804f0a863ba440787db004e002a014c0011b9a023425d8d4f10ca013c2a186311dd22ecc00185990b2a003c0108fa71e7634ec01f82671c161f6c198800a802b3b4c0008dcd176236e40f98951011a12ec5d984bd10ca013c2a1800f000616542cc8bbf15860f847748f2700423e9c79d88cf03820c541838a1515b62b9406d81871c96203c01687db00ba16fc14b806110ea3d0c0148851013e005441682270e660a3a014c6311e4e00046e68d3b072601bc705844880171dcc7938bbd06ca3edc0d3800a803f2ee45de80011766000c2cc8595001e00842bd83d90b16161415682d90052095c26c8697003e0d1c0b0816505e20b1c47180810aa21804064402997722efc0148937125e0bca014cbb9092e000c5df80690b2a00045d9800f17623ba42a38ac30146166425e8021055a2ef41ec8f271f4e3cec6e6889d11d622540198f271e762ee424b8003177e01a42ca80011766003c5d88ee90a8e2b0c0518bbd113a23ac44a83f90c6212f416c8599004215ec1ec8fa71b9a13d46a780251eca0bcc1f6836100c21be42df802d1c960914121823100520ddc0c18115067d00ce2568825060e15f47b283ed00c21be42df8d4f005a392c118884306ee0c8c212811d11fe111a016cdb903e6251425d8865009e203c0d380279c16022a012c0011b9a36e40f98bb3176212f44a284bb10ca013c5728adb1e4e3cec5dc849700062efc0348595001e3ba42a388950b322b0c1f080211f4e233c0e08315142a382c06d87df1c96185413381a70b7e0a5c03088751e861e243f484491a76046c4288015138e20b439989b700921cea010cbbf0c7a23ec46988cd0e65006e25d82d0801f1bc40074011892a000c5df8599000237345d987611066392c01380be801f2ee42038bb717720b640018bbf055a0fe45de85990eea003c3d38b5503ce04042bb857d005a107479d8f271daa000c5df8bb700d22ee416c83f90eea16645aa8101005e134c24b8bb1001e3ba43b9885900ba00046a780211e763c9c5db8bb9092e3b5400185990b2a2efc16c83f90eea2d540808bbd055a))) (q (ReplayFast.packedGroup 4 0x2ef45df8dcd07b215ec0088d4f0a6201dc0468015006e00c40158ed3001a38843dd84950f4e2d542a180070e461c9438f8e4b02920954407857d044e134c0d1865d03061aec4068e0b0b361d84004846f1eca3ba40054009822e006448884250b62064c0948504800f2ef40008bb3000616642ca800f004200545dc857b002200ac0068bbf006e3b4c6e68d4f0a62023403b87bb0a8612547108fa71e76001c00d857d142628540098e4b101e134c00e80bb0166000c5df8bbd00022ecc2cc8595001e00845dc8b550f4e00c41fc8039119e0ef4497846f105a271c3328577021614ec00b805b001100767b28ee900161d84705859a8037004400380b3001e000c5df84e5177a00045d985990b2a008400a8bb90af600ac0068b550f4e0df401b8ed31b9a353c298808d00ee1eec2a184951c423e9c79d8079095a13140808f6515ca2c7c49989351dd202d42a3801b1c16166a00dc4a300161d84725823d011e1b541d986848013018c06c4007977a00045d980030b3216540078021002a2ee42bd8011005600345df8b550f4e0df401b8ed31b9a353c298808d00ee1eec2a184951c4200c431883d91f4e3cec69d80190c8200741af845504ce134c00d857d1426285400f8bb300320d7c69d8bbf16aa1e9c24a8f2700423e9c79d8bbd1b9a) (q (ReplayFast.packedGroup 1 0x2ee2001c003177e001c50389370b3224e2000c001000616542cc8bb3000e010c5db812105e5001e37880011766000c2cc8595001e00847d38f3b1772) (ReplayFast.packedGroup 0 0x2ed400280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000008000004000000000040020086000000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000008000004000000000040020086000000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000008000004000000000040020086000000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 85, 86, 91, 101, 114, 158, 183, 206, 215, 235] 0x80000804000008000004000000000040020086000000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
