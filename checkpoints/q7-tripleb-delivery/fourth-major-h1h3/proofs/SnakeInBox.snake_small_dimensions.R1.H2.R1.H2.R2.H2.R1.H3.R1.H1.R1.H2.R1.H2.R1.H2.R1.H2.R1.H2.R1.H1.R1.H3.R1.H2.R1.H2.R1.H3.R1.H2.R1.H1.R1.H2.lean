import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x108139) (leaf 0x1de39c71867)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x107151) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1141dd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1722d44c839) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10f1c5)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1722644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1cc31833) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6a054)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234467851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0x10915f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1b235c6a8d3)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x114197) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec598ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1141a1) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1da1b42682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11018f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x109147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x11718d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10c177) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(conC h 11 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da39462865)) (.fork (leaf 0x14227c4781f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15a2744888d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc59897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10f1ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a2540e815)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x10f18d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1662ac51883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1101d9)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec598ab) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239462865)) (.fork (leaf 0x17e2844f897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2744680d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619431843) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x16625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c48821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11318f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xda19422825) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0x1ba36c668cb)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10f1dd)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16a2744c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0x1021c437869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439855) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1101a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17e27c4d88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c436831) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1e634c59873)) (.fork (leaf 0x10d1ab) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1181dd)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea19431845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61ec39853) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1da394668c5)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1942a845)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x10e1d9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x72064)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c6a8d3)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x115197) (leaf 0x105603262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762cc5583b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c22844f891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11218f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103153) (leaf 0x5a034)) (.fork (leaf 0x17e2dc53837) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b45588d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6589b)) (.fork (leaf 0x111195) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc31853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101d1)) (.fork (leaf 0x102a03) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10d1a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10d197) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61dc3a873) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x10d18f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161ab) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8b5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe618c29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1141b9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x11318d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61dc39853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62ac51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1141d9)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1161bf) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45682d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15626c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x10e1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f4768dd)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1422644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba15426845)) (.fork (leaf 0x1762cc4d83b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844f821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235462855)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x104169) (leaf 0x1be36c678cb)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104151) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1121dd)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61ec39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2544681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c437851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x16228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d439865) (leaf 0x122894))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ee3cc738e3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c70f42b3856634ea1c6c2b31a710e2e1598d3687130acc69a4387856634ca15bc2b71a590e1615b8d2a87070adc6944381856e349a1bec2b71a490aee15d8d0e86f70aec68643798576342a1bbc2bb1a110dd615d8d0686e7002c67f437185ea329a1b7c2f519490db617a8ca286d30bd4650436785a2321216dc2db18e90d9616d8c7285db0bb463342fb85da319215ccc5705f60ae4624436385f631121b0cb210b090d665908524869f2c742884061963e0182023cb1b008d0d1e4048b32867725bc5f78972866b158c3894333931e26ac4b9433195b6209c519432f91a20cae4d5896c8653170c58087a4864f18a43158b428643068c35f431f966620045228a02863b2004522883e8617386c0008e1c861306e45944173963e05c40b94303811a021a17bcb270d921b1c43882e10a1900e6171803905d50bbe59386c7175e1b1216ccc7d18fe0b4e2b28b2a8577340c1518d04856f34846918171965205c433b8b2c856b34445bd8d12856734bc1538d3081a716dc0698b2e820b33bc6768cc116e9040666b810119b1002e0058ce919ae3364158800b05e20bd46748105192e329c65c800b05ea0b44674810519d6333c6688cc1196a32941818c94856332ac5b98cac820b336466b8c8d16d2323a005c309020a0bd465482f119360bbc64582db18f60ad415982b705760b4c158800b1fae3f54605400b80163062158c2b1184d0b4e1698c3085770aec61f42b7856e313a159c2b318bd0ad616c8c6c820b0bd417882d105b60bb465e8cbf195632b46538c97193232346478c8718ea319c08282b9056a311c6248c43186e03c461a410598ae3144629810505ed0c2617a82f105a2334c66a8cc105fe32e46538c990607321463e8b6518fd0bfe6608cab16de32b217dc2fb18660a5461a42fb856a30da17bc5fb16490bd664e82a5193d0bc616882ef19110b4617882f505a20ae415a8c5918b6314c6238c49188630dc0778c3485eb0bb463442f185b631da177c2ef05da0b6463542ef85b631e2176cc610006318a16dcc6f052e31c216cc2b305a23172159c2b70566313215bc2bb056e30f215dc2d3057630ba169c2d305b23f547e98c0885b3002c60b42d385623092168c2b30572312a159c2b7056630ea15bc2bb056e30b215dc2bb05a23f4c7e88c0685a3002c60a42bb8562308a15cc2b3056a30e2159c2b7056630aa15bc2b705723f447e78c048573002c60942b78562308215ac2b318520ad415b8fcd1f96300215bc00b181d0ad61588c1c85670acc15a8fcf1f9a300a15ac00b18210ace60f82b1963e306a005cb1b181900260048bad00150abe0048bab00150ab60048ba900150aae0048ba700150aa60048b9d0015001e0048b8d001500160028b53000d0a9e0028b51000d0a960028b4f000d000e0028b4d000d00060008b4b00050a8e0008b4900050a5e0008b4700050a560008b4500050a465908b1d167d0a3e58f8b1b16790a3658e8b2116750a2658d8b1f16710a1e0058b19001109f658a800a84f72c4c0054279961e002a13bcb0d001509d6585800a84e72bd4005427195e6002a12ecaf100150956577800a849f2a0c005424b9502002a124ca7d0015090e53d800a845329e4005422394ee002a0ffca75001507ee4e4800a83f3271c00541f79386002a0f9c9c1001507c641e800683df20ec00341d99072001a0e2c837000d06d641a8006835f20cc00341ad9062001a0d5c82f000d06864168006833f20ac003419d8fd6000a0ccc7e9000506563f2800a83171f8400541898fbe002a0c3c7dd0015061634b800683071a5400341818d26001a0bfc691000d05f6347800682f71a3400341798d12001a0bbc687000d0586342800682bf1954001415d8ca6000a0adc65100050566326800282af192c00141558b3e001a0a9c59d000d05462cd8006829f1664003414d8b2e001a0a5c595000d05262c980068287164400341418b1e001a09fc58d000d04f62a680028277152c00141398a8e000a09bc543000d04d62a08006826714fc00341318a7a001a092c53b000d048629c8006823314dc00341158a6a001a086c533000d040e298800681f313d400140f789e6000a07ac4ef000503ce276800281e313ac00140ef89d2000a072c00709ce001206ec00709ca001206dc00709c6001206cc00709c20012066c00709be001205ec00709ba001205dc00309b6000205cc00309b2000205bc00309ae000205ac00309aa0002059c00309a60002058c00309a20002057c4c1001102b624f80088157110c00440a986f60022053c379001102961bb800881470ad4002409b8566001204bc2b10009025613c8008812709dc004408984ea0022042c2730011020e0c3800481030604002407f82fa001203ec17b000901ee0a1800080f305040004077827a000203ac0bd000901ce05b800480e302d4002406f81620012036c0af000901ae055800480d3020c000406781020002032c07d0001012603b8000807f01c4002403980da0012016c06b000900ae0338004805300b4000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xdbe2028b9507f90d9e49a8931168509be1e28b3684cf10cc204426384c6099c1378b2884cf1f3c5924263965e098c1338b2d0fa62c9217fcb2f047e1352118cb2f047e08c417ac1eb03d20a22178c57f0c150b461a8893916610aee14a84f8856f2cac3888bd10e190ad6331870885672cb433987450e71040646588c7051903f64b88bf312d9002e15a862b05660adc16d8d1f05760dbc1b3800b05a20bc417a8cff19da340465582ff01fa32b46778c7f0b9d03f66428c99020232b46558cef19da323464780fd0be62c92080cca7192a329465d8ccf020233921b3c367196a0dcc0828cca86df0dcc082836f199e339c0058d008c5734f46a342b59ab635643158d49056a352a315c2db1a360e141c6837b9a7a351216dc37b0c560db467382db06de3342315ccfd06da338466b8cd919f633bc5bb8cec86db0b6c6668ccb05fe0bb615c8cb085b70ae41b38cb685730db4315862d05b60bb431482b88c5b0b64641462b8b9a324a314c629164a31442918c528c53314402f8c528c4f38340038e0e8c4b391c0028e488c4739544278e568c133c344d88f0a885310a45998f6d14c63dba214cb271eda10a47b7460396663e6429e8f968bff3ee41578fba86e33f040048fc286df0d9c65d83710b9a0bc464b436786de17fc16c83668bff173464a45fd9c7220a471d4205840a2cb22fdc40b051a212c4b645f596562af42ecc66b0e11174659481cb00a60f7a2e6cc8d0142323a2dbcced19de18f431b8290837b3a1474c8e9b1d163a3473f8b991ced06e627f85e680fb2ca40dc807d0379168e14882a5051d1686426843c8b3f1414364459d8a822a1c23b459b915e2d0a2ccc88d112e147c2cb8291114e2d0a2cbc8a50b1d16562ae87128b271c3c59545918cd61c3a2c7c8ab0521163659981ef035e28022c2c5a509fe13e22c1c17101421ccc10245818b461694146456b9666280c5f28a048ad315343ab84228acf241c59845658e0e2caa2a6c75b0ebe0f4a2a5c31b06220a3a2a4c4290071151e01e831b05c9150e6e18dc50ec62caa107c20f1659150629e8b3288e711cc59b453f8d862c9a29ecacf165514ee592860f0a4a14e630d82908a6f103420c8b408a6b209c49640fb823a0a3c01d80fa80bf017c59445338192032c1444531873a0e6c144452d966224345f2890e8a4b2c9430781410c15146e118823917161e9228cc9091661145e4ff8b3283e324b40f889228a2718e431d8b428a23291c5218a41148a0a443198635168513de7a88a491ea513d64ba8bcb12ed13ce59a8405172e0ffa278cb2f04ca08da1d9c3b3099108766e1821d1b8913be31f8641168513b636b86d3168513ae36a86db1685102e46e840a89d3211c14644e78ea21d345a144e58f661e6a271c94912860a4221acb2907c210d4270cb7d037d137e3a98b4289bb35dc6c6442d966a0e4421684c889b7244459844d9966a0e4421784c889af24b45e0892a8937262c24d44d584622cba269c61d0d9a1f9a268cb2903862dfc1ef44cf946e2f9c51d443f82b610fa08dcb2504ca046a266c6610cb1132e2e885d30c1d13261fe8b34898b3e041558f82893f262c24f41f1829207c2260cb2f04be110225fc84312e912ce7a88f5314aa295c14844af82362c92254c9af07c5028605085811649129e7578ec4894b3c5c1548f1889333e8c24c44a3973611d2250c73f16591216242845f1471127e2d4884312ea2fe421e449d965e16d4580879e893716d4580884312e1118e2318fac8933118c7d54497948629045a1448d8b5217a2245cadd0ce628ca242c485164d122651a8bff1471117e22f8b2688e32b6c23844878b46153a242c18302fe1afa241c667052111fe2da8b0112e510560a7841488f72ca421983de88e3209c4914465928a2d0a231cfa7055a3ea2225c44b1649117e0b081770d7d116637d86f9051911563ce8bdf0f45113e0bc82908897182c5e1860c888b16bc2f34443935624aa220cb2f03c208ba21fc1570d81070e0e18b28887b16a44da8970884b05440be82908847227444f8b428843179c5e185e48837054c14844179042223220ac1b5052107c60f88290842b370c10a8dc48827223c5f5888c87eb1ecc1fa423384662cba1dec3bd166110461ea8330845f08bc597440f91a226ac4bb440b91b60a32050c0a10b062cb21fbc471166d0fd64c585b50bcd0fce16082bd05110fbe594816f085e0c221dcc2c507710fb649181ab12510fae55f8aa687d32cb40b2820e83db07ac0f081e903da2cb41448ae50e6a000433a828c87cf0a8c0f081ed165a19d432c43e5904a248a11bc237170e08ca1f1c92b17d224a21f0ca7107bf06f459443dd8eae1b543f343db8eaa0f4a1ecc89117ce22521ebcb37155a2fe455443d593b2276c14643d39142226c14843d1965e12d40f4822e878b124c23643c3934a26b45a143c1892a2bac59643bf95fe0efa1ddc93307750efe4c1897b16850ef61d8890d077724dc14843b985860a22047c08f0e110ede5968493073f027c102411f873e2ccc56683b6823b047408f828e876f200c5228a00876b22fc461828c8767275c59943b1966224240da890c875f121c38443ad864a0c8c144432b917a0caa1d5c8bd12e50ea6183830d051d0e9e7e48fd886170c2c71343a5861638921d1c30b1c450e861858e20871f)) (q (ReplayFast.packedGroup 6 0x254a25dcb07101d10ee58388b8809710ec0254063897a018a128c4bb04a10ae615c876685f70ae466e82fb0bfe33d21bec2b906fa131466f46038c52180a214c4290ea51f9631487528fc73d3c7af47e19e9a3d7a3efcf4f1eb91f767a68f5c8fb73cb479f47d99e5a3cf23eacefb07491f4e76d8eee8f9f3b6477747bd9db63bb23d8ced91dd91e8e7578ec68f433ac4762479f9d0e3a723cece891d391e6e7448e9e8f330e2c739430b9bd60c2a3cbcded06151e4e6e08dd48f1f36fc6ea477d9b82375a3b5cd951b51002e0058d848ed3002c6c1476799ba0df215cc767057232ca3b3ccaf19910dc67d88370871b3ebc1b843859f623ed21bdcfaf1f69031e0638d6c86c7031c6b5400b818e002c6b742db86c6354a063c76706f60e341c280c705b634723b3c3631aad1d961b18d5486e33ecc1b844639f4a118a301cf950c051d4e7c986028c8b3e44322473f9f1e1912214cf6b085118a67b484288c133d9431445cd9ec617321d2cf0907490e8e78383a2894b3c1425286091e2112962528f1c8c5f39e4312c5fd1cc90e2e71b838a871338d41c443839c660e0a311ce2f070117f61c786230c4a38b42fe8e3c8c4b189472546238c463962185cdfd06150dde6fd837686d337e41b446279bea0d921c7c73d071e189c6f9862f1c05189e3138e108e7b377439dcdc70e7336c439bcd9b0e6b362c397cd750e5335841c3c3751a990df667982fa86eb17fc394838706fa345467883748e5334f469f45ff99b613166578cc485b3310c16c43a798820b621b8c3a706e217fc7df437186e23f1a1d3c3a7098a17fc7de44c586e23f12214c4c51efe10a47ba44c5898a3e22314c6291efa10a47b94629898a3e1a2e6c5cd1ef610a47b845cd898a3e121d2c3a50c123c521d2c4a51e410e8e1d186091e250e8e2528f1e87430e843048f0e8743129478d438b87160e842fe8e4487431894729438b8c4639821c4c389071617f4721438b8c4a39421c4c6231cbd0e0e1c183890bfa39021c4c6251c9d0e0e3118e5c87030e041c185fd1c7d0e0e3128e4c8703188c72d430b86160e043178e0a8703189c70c4377874a0ddc3178e0886ef189c70b436987460da43178e0686d3189c70a436587420d943178e0486cb189c709436386c60e2c0638d1907050d8e69e8d4285f70bec1c4838106ee345a17dcd3d1a810b661b485cd05b20d9417d83630c5119be3378b2a8e4b274459947219eee29c47bc471d9e023bfc38e8eff06be3c0238ec9871661166e3a187470e921d142cc881d0522147c44885970b35125624a8534828b0a8c0b481448aab000442588230fe5153e14b85550a9d161614b80c1013e021a289c2950b09133615184cc8a23290452185130a21132e2658b248e370a5c24342c7858e0cba38cc2630fa90c76002831c86df0dbc59a47118bd22ee42f7470f96561c445dd870e887f10fc593445588aa2cba05fc2a5017d11d623a8b3688db11b459b447788ee2cda38bc73d16591c3639c8b2c8e171c3459547078e162caa382c71116551c0639d8b2c8dff1cdc59646fb800e1f9a364c6c9164d0cf619e8b308df300043f942ab85562a1237bca0116651b1e1568af68987001441f42af855e130a362c79f165d1b0e3cd8b2e8d83242c598436181420d8233cc171164219e213fc00104fd1afe4868b308a8b000c2a246bb8546051219fc33f16610d061a08b30868b0d14598437f85520dfa1a1c34316611a6615386988d730a5c043402f852a00ba0dfc1bf165106ee0dd8b28834f069c59341a983522c9a202c40516690ffe1ff8b348807100c59a440188022cd232cc2a30cb108261048b2c8417082c5964207840e2cb2106c20d1659101e2038b348d63280c59946af940a2cca354c6c5164d1a9635f8b268d2f1b1c59346958d822c9a349ca0716651a461578b108d1f2aa459b468d955a2cda004c009162d1a2e5528b368d131e8459746878e122caa342c9fd166519de5578b368cdb2aac59b4657954e2cda089c113164904460888b2488df11bc59b4235846a2cba11bc237165d18463088b248c870a5c2a746158c2a2c92305c60b1649184e3098b248c1b1834592460f8f462cba263c60f16490de63ce8b2e86db1e6459742ed8012131a063c379018e33dc0828ced19de33e43108b2519b2337466382ed1956034c65642b19956171c65640c78c860db466c8cd705620db466b8643018e0bb46648caf06d2173416c836505f618a41b18c4116b2310a158ccc1198e0ac417640c79956031c656465584c208e2329cedd09c63b7a0d2c1a5164d19464c285b506750b2616482cb0511193e3d685630bd5193636c83ba8c972ca40b483088c9325b45f689728b9f2cd42028403160a173a323cb2902ca071c0e14117822e2c92314c62918a90db61b68ce08c07180c7ce46458c063e6a321c36d19c50b6616c8c808b9b17346484641807a00fc172463f9656158431dcb2b0e8e1c32187ce8b061e3a3231ccdc30e96371231acb2b0e8a199438846339dba24e476f409785c6025c1724631800a0a3a317ce0104c637fa316cdd11ba6370c6e28db7171236ba315ce8b11463a322f9c7351659173e427896c8a470bac5ab82e680bf017c2918b2489f32cd41ca83fd885e0dba0e0c1c116510f1613187c916522c9421b805d06110dce55c8ab51685) (ReplayFast.packedGroup 6 0x207451c4aa594e21322550c6c117c21afa4fecabb13f92a7e04d828e95372c9c3648bcf0a7d2876745831b1d190c364c28a1c80770c3401d82e8952b2cdc37a8adf0d152a4659585610ebe1592310ccef0c4233b2547c8311396133a546c9cb10621aba544cb2f150f097c11a4a8589ee3d62541cb2709fe2a063dd869494ff0b641d38d5f0b4529f659a841d080529ee0b781c094f335c44eb86d5164d29de231873f0932299a53ac6ff17ae17ca539c4cf104e125c5378a3294cb2104422828c8dcb1b9459545738e8e15cc38647698f562caa005c3a70ed229cc6ae8a6b14ca002a539c363001529ae4eb8d4894d33c8c3928f24874f3444599866f1a250b6653482d90a1a0e9a534cb27074e011416c4a679f6e0dc2532c2db018d15e62de85790c8501460288031005d255659780c512a929662de85c1051906860ec81a11249243e4878b2c833f06d40cf892c94ab07640d0892c94a700cc0174a51822a04cc30640f181e203bc3054a4f8c2204343054a4d8c3604c42f649078c36141c4838a4b976e17a2495cb2d0ae624aa51fc61d0c3e2d0a1a3cb31068e28762b1851889b72ee426d483b94162edc41d4a1b964a0a4428f853a94272c9430c85730c21013e018804f005d102621784088e3715e438d44218f76142c210483b96561d1441d4a0b96561d14334859294131edc2f74a078a1e00ba4cbc7c1046505f6343817d0e15244659587bb12210a7e14f827e86bf0d7c4cb8b30940b00dc0174a03826a04c42f24a018a3e2ca44ffc265164927f64e5868e93f715fc3a049f9813e021a4facb2f04be08ba4f8c923103624b40a4829093db15fc49149e79ae2076c6b942fb82e21c5a15ccd5f0bf9041615c810505f526fe11f89bf1655278e7358e7e93c335c43688d7293bb148428949db9ea229647a949d79ae2073c6b949d5964e1994368869693a73cd47a249d1814217ca4e4cd991b4105360aa814d0d7d271e38081790be5077e26d814f0a3107760ee81df0511271604e80be891305e40c284888377014c0dd49c3925a052449149c19b861d746e2465b8cb619623a4c7430e912366596874511b126fe3358b26936f05fc2c949b1964a099408847498e922d0a4d4cec113473b5477449a19dd23bda4cfce29052638aa4cecb2f04ca08ba150c2a104fd266e09081030c19206e40d892d03b2225a486c90d077624a24cac2610881263e1e9829112fb206c44b490d978215dc48641258d2a049434b49799e72258e7a48f5885a30b4414749618fca1824231873f06f612641c6495592aa2cba4abc66b0d49255611f84f092a71d1c148494f84c22c924a6cda11b6d252e36c86a492732cd421784c888372c942bf892907da106c308492b8e8e1c02490c561122524463328686921f1d1c2bb8700921b0eec148881b1259242e2ab8642921318545df84c6920f141c30d85ec920b2c9430c85750c21240e5988805159a1462480c8f7166923fe2bd864291fb264c28588f98ac61eec2f348f78866132247ac29103de06bc34248f3826a04c42f448f18d0e05342c948ed916222b45a148e98c3215742f548e796661074593866b14c61aba41ac83516592396538840085270d1c1498b30915f25fc4c684968b1f163c3ae8761115d163e3ac87610ec61d742c78b42915f22bc14848e394e210cc44647ff8ffe1552470cb330d5e20c409081330d49236e20e804105c508261048b7d041523663398716919b071c18d48c594e210023a8c72507fd1d361e987510e9922ee1b68bd50d89140628082ba9173144441885050e21228e5998b43092e296c35848158fee205437c48738f8a1f3424b48718a4a131c09a883090df1364594486d8d3a1a6c14648698b861eb430c855d131617aa2a4c0390a92298c593485d8d36133242cc55f0c3217aa42bc5c3130a157c30c87b30bd520fe14883d3103a225a41ec6690521071635781c50a2d20ee3348706907327344e7828c906f1fec37c48358ae61d1c250c4a117a61c02135c9cd04d520ce0ee814490632914417ca47052120b6392839116662af432b482b8ff61552414c26304be1b12270cb2909c20f7a135c7fd0aa9096e12d826b1681204e36187a503c21f24596481188da203e0f381e50511202e3e287a70d8920260b486ba900f071c0e5828e8ff3097c11f82388a7b14f4599403d964e00f40e581a88feb272c59947f3806a00ba3f8c5bb0c851d36211874d07a51fbe4e988210df11fb64c3835f16610e867938f0307411fae7708ef28fd33ae476947e79d723b323b3ce911d4d1d4e1b28e7a8e7b399c73d46279cce3a02311c6270c451cee6e48dde8e7337246f247378cfa36ca39acd9d1b651cbe6ce8db88b47168c6c6437586ea35a2317cd4f1ad118961ba8d628bfb353c6b1438f870218bc749438186ca189473e43658bfa0d941c0838f1c6117f62fe8e6886cb1ca41b2873d1bed1ca6340873b1bc11a0633f87391b9519fe33e87371b6919f633e87351b3d19f62d1872f1b1d168e1c387291af10e1e1ba83871ac90c0e14b8013075a0c0a1bac37d06ea3542269c7b9000e134a043c297019202340ef808687bb1ed400383dc86370c6c45488b30622168a243c8d90aae0a5c378857b090d162e4df858a8a5f26fc297462994e61a022ffcaed0cfd14a6584867c898b2c2429444bd960e))) (q (q (ReplayFast.packedGroup 6 0x2ccc55e851690e72cac55e88f0829717a40a585e690e311541bc84b7166d19be09a81190c2506a63358b270cde19a446681a88fb72c9443988708fb32ccc24b8b43158e1bda28dc51b0d850e961d287da87070e943ec436986d20e0a1b1c3631afd031e0638d808fb72ad43ed438b956a3cea1c4c389133e0e2c73a4b83871239c2568c3891cdd0e8e77c83a28b57034c2d58b248b8f034c2e38b248f832cac3e045c581a6171459248f596562ccc593866b14c623c434b8593026e060447a4a8d819a2ea240cc81917050476010811c93fb2a3459947218e422cba4dfc41d15a1058e0a381628ae715cc5964245847e09144df8694932f27f459b483b90762caa46bc7ad132d18762d387c50c3a131a3ffc9cd0ffd202e4058b2e8fdf235c3f74a538dd2156c3f8482b939a20aa3f9c2c50fe50c0e0068302872f015c529429f872e0a7a2dec8d30b791f56454854b11661f525b1cb63165d2a865508b308adf1b842a9856f0c8522ee45d8b2e97d71b9c32f869b0cb115b6374856d0aa61fc2135c8c704d5150625b8541151611ca58ec1e30f1608ba406c293163a203253cca791ae518be311862e97cf098c3e4823697cb26142d4897297c319b45ebc4b916690af637082bc979b098c1308a7594ea2cb233bcadb0ced2f2656f866c978b0e4c1ca82889787033c35c4bc18cbe1a1a3adc75b16852ef656d83d68b7325d427a82330b712eee77b83a297532ea45994bb9918615ec1f14bb780b600ba5d9c427055d2eb606983aa9757142c28682e2975320c433486f6974f198c32c4ba1965a097c0b4820e973f291440f8a36973b098c1174b7396562dcc34342bd8ab60af21d5c98507552e6606780d105111c7638e87d894a7030c5294b5f96fe0c645a04a85950a18cc59844af940a0eb208bcb25022e2d7c2574ab99dca129655c8ef509492e2e3d98b8a972f35c42758d72841308245964b938bd62ebc2f6464d9ae235cc4f0864c9723060c1484a859dba0d5476f412999de33b409486211649299e5998f2f1e6a3d2c3f187e508c6299c24c873f150a18225c6c8d5135e25b25c5c37917ba1b0a4d0ced513420e8a18cce8b06323a325c1c8390fee1be25bfce8d062a3a2a3f5ce8b17323a321d0c7eb07412df646a896c89d321242744b7b80ba2ca252eca5d165125f64d5897c8f532cbc3e187a90d8912de25b8b05165d2de659289b50c152dde2dc8cad020a336466b8621018a33041be4b758b5e155c37082bc96e72f5c2b240a381460a3a5b7cb2d1b5a18e45b5cdb71b992a06593850b150125e655a8978938b26d4592440f865e2f14207430d92ee2f144b6421d861a2cc210ac21d042a2d0208ec11d13892da646788d305190af6469857d0c850a7e1918285057a0a7a5b3cb33157a2a325b2c00d058a00d45ac46498b861922316cdd30c5a36b46db4b63846a2db4117464991a226bc3244b558f762d525aec0d1005d2d661448533005d2d5e27f82ba96ab262c28585e896a726144b74b518fda262c5344b4f9b861d746e24b4d964e08fc0d34b4b85ce2e3c17240c18182030c1444641812e19041474b499dd23d6477b8f4907462d1e55a8f3894bb10cc18446918f5e29743484b45971e0d0259fc55f0521044e2e585c9051904460888b6b02252cf659785cb16212cee3d58686967326ac4914b238ab22c863fe828c963f212c4b044e5965e21b42724b1b85522d0a588c0b501622c445974b198f9217ca587cb0f16652c5e3d68b2a962b1eb42b185e6834b2c9c20e81a49627000c1474b118f5621b43614af395e62ca2587c6f7179e1a4a0d2c04103492c3641286f896170cbc4d5884d0bf52c2659481bf16ba0702583c35d11b52bde14987fd06792bd642388368a6b26ac29a45f58bea2caa579c05315e309a41844aef8b862c92575c4b5165e2c145978aeb15de2caa1fac50b07e92bbe5998abd11a22bb64e58adb15612bae3758b2a8beb1bac2fa416382c61aea47fc66f16651b9673b8e951d2e18ac731873c8b7b16f447f41e38dca078c59645398c3214e2040c1a50102069a574cb25098e2ef43094ad99086262c4b84ad385160baa568cb27166619ac5318694959f298c15f8400958700dc0d24a6985c22e541744961936a170c4b64085811202141ef47d5854e0a42390c6891796183a26dcb3109b61b021d3cb330e423d2c3f18a8512c10b6e1d38d5f16522c9c6a589d705b6359c6bd47658e422582301c7210c051c7638e87d4874329a438e83a08b9b1c842e644a58e3a1292311c3a70ec90d964cf862285b30e9c4cf82d906ca3a021c1c99f07051a061d382d90d0237921c4c99f07111e664cf879886c70e9c1b14ac1874e0b6a1bac2d9074e0dd2063c3a7018d0e061d3899f05b20e023a9c2d9074e267c3a94737874e0b6439b467f874e0b6433f438f85b20e9c4cf838f1d4d189616c83a70c491ca61d382d90e512aee16c83a70d02377a2d1c3a705b2168a1c3c3a705b20e1a1bec3a705b20df2082c3a705b2041233ec3a705b219f46dc476b80161daa3f2c7210fc910a639084288c131c8430447db94d21f6a3ecca690fb10e8e38e83a2874b1c7477e83a4957329a47944ab594d23caa2d6c5ad0b620a320b6c16d0d752abe0b7820c955b18b46cb8da08ebb1d843ae829095572cac36e8aa98e8e0ada553c2911062) (ReplayFast.packedGroup 6 0x32142f381210c7d33164da8974998704842f54cbf8a960b9a65ec563056b2b3415a4cbb826a043444749038ac6240a65cc703051d26f64de8008996f036406e8caa996b036450d4cb38f8208d2658cb33019a036c33489fc98cf2ccc4018c668df31ff441186f8995f24cc06b41ad835a2ed2656cbbf0c2932ae4188a3d099e2074654c6730521329e41884ce994b1ff46284ca38ce6133a650c2a50521321638880450f7f2ec464285ea8f6f1efc3db8b4284af0ec40a68290809b095c59740318062013212bc23b04ae08d264fc7530ecd327656b8b428bcb04342f24bb591262ed444b45018a42140238dc6e10e35326e3fe821c993322a41484c978636225a64ac8bd135625d263bc82718ed31e63a387450e92229c1484c77937215fc5728bf898e705c4267473f8e7e1262605c985117a2f962d489af12e929fe45e89af17c91e8663b8c790f411f8e63c87e2861731dc63c830a94cf31e453343a798f20e9a069cc7301a629fa3b2cc790ec91d9e63b876685b331cc0698c0b05b11a060698c730d011e8e63b87a2894f31dc253437581a60dd23a9c0d318e61d4a39bc0d318e61cda33fc0d318e619fa312c0d30c491ca60698c730e512aee0698c731575168e0698c730b450416069810489bb31cc26e467d98e6034c33e476b98e61daa005cc73001636546d5446398f2118a24ccc790931324e63b8eaa992331cc6c94c5f98e636424c9cc771d59143e2878c5f05d5143e4c9850f0bcd240e4c98902990f158c3d6864f0242179a327c7ad0c9e321c3884a039406223a647c9b9191b14844464569904e28f21edc56907b6108a026c04d005d2e1659b8477170a11ba645c5a70a7217c262fc35f18bd322648c855892a71d144a94c87808a32161af82e282ff06142b2817f02c22fa2212cb250b4e26e44828a1a871f1eb44c285b5084906160bc818514710e066398c7701a60e043b38c7b071d29de63c842914ed320e0038b40990310bc59a4c7f98e6034c31284dd14d6168a39cc73906d131f602f830898f71fac73b4c799f3e2b9c7d04c779d4223547514c759b7a18b2385c70b1761113e06680e502c22cac3d686870b2615742274bb18bd62ec42f749b7830a26da381c74b04362cb2212c7030c9e179c09084248e171a1c212870a98e7361c0f18d8898e32cd420e83fe955b2cb46d78dbb155931be26385d5057531b65a38f4898d7212c426828c98d3037406c88311665319e5998a450d2531964c2891298c71cec1b240458a1a01145934c61965e09845cc822e98bf01142f34c5d9b86085c6e24c5b84c208fc06284b504712f7e0f18bdf165e12e46114c5991fe1bda62bc84d16d1249e4938bf51249313620f8400983b16d46264387851a2da437c437d81a62c9466b8621070d0ac61be80d3995632b415880d3164916fe6d18db71839078e0f185bf165d31565688e828acf2cc44c985630acd314e6ed87911bb1314637386e90519313e59a84b516450df61be81050c423362626c7b306f125ae2bf892e92cb25944b5860a9647107420044db9662136c591852c989700dc593850d15352fa651c8be9147531262d98500988f3a2c2a58e8c988b3a640de8e8b1d1a307c73588a9169e310e1b48dcd1bc5310674587d51d1930fe041828e86ef26141bb4bed80be01644494073867a01cc1a243778ac6244a1b4cc0b06d10c2e605877d1b7a0c2c6e887991bce1e7c1bb84a715a21ec4741871d1d321f747568bed0ec90d966058364987b302c1bb479798161e5a61dcc0b06150e0660583808ea7302c3a9438f98160e3a61ccab3147d30de3348538986b0d745984c3390e62d9a3f1cf4107163d241d387e31e6a1d9479884f71eb130c623e848118010abe24082ae985f2cbc25a8c2295632cd41c884028403234455841fd840207f4184406780ca019c102449f936a127a4bccb37157e230434747a19cd63a140de879b1d5a1e8476087b11daa1c7477487dd177625e43b243eb966e23241f54c2d966e2c04468868a9857169c3d687a4939337443168639139130a61e084931469309e3ae8b2a984b2cd420e83fe98472cbc5448b6d13e930866b886d91ae527064e08b2a983f3a2c4598e8c983b373c60dcd970e69306620f8684972304945c88696982f28cc5fd8a34982b260442184f498271fb44c088da967f2c0405980b10b962c2a06bcb3f1661018e03180d698230014148407f965a0984105807f0409303e2bd860a97e72c0422c8aec967f2cfc1de4933966224cc5f946499602192225fc9ab097d153e2b8854e981b1bbc378828c929f253c1174baf9652097c1f74b8997122ebc42c4c0b9be21f046f740c7818e357c6b34c0996562af43434c078d0a30165fd85169807291c59888310abe0ef25f1c57f149d0a6e14d827e8183030418146ed96661bdc5f186ae8b7f1bb459545bb8b7616fc1464c01839a07245a045598ab2190a5fcc92317e224925f6cec11eb23b547a48ee917762d1a4c3cd4b0c5e2c9c6bd8d7d13ae35742fe46bf9662261c35f4b5382022d4a4cac995165d18fe31f817d052124f6593850517d9119649e846497e7200c26d4bed822a2a6a5d4c5050bd1237e46f85169713157c30c85ec96e323444d7896c956b13fc2f7499f965e13545b882348f272b1c363477d8f261df46e18dc51b7636bc5c48dac919b)) (q (ReplayFast.packedGroup 6 0x158c56685c70b66316c2d784d5165a1f045b9866304d60a32118cadb0ad106961bd838c81db08c459a8d9317461c945958acd109e2c9c20e8a710ac61eb42da89850a2a010446d8b070a4603b410e81a501021ff447f852908662ca2294c84d17de3144389814d1b3114564c282310b6a2cac59a8d9317461c944278b27083a29c43278b15190e011407a834f0a2a14a44898b2b109e2cd4593841d130a16d464387ad0ac6364c5d18725159a29c436e863f10b1244e4258c51130a1eb42b18acd12262fa40ab87089b33209c0c28c990636223c08681030be1244e5668a471062244c4f981510b2921664a987130cd2198c148856f18d518fe31f8d2e84632cbc59a8d9317460e741cd872516562b344278b27083a29c46a88b290366158c4c2823103c2318462d8a87164a1f042f5850f10b2186c413817f193108c65968ba314e236620d9cb2f073a0e6c593841d008214cc1188b4d036600426cccb751af2365633a8c6a9b273544593884f18e130ee4258c3b18d519565cc86549a832e646a049a995a21ec4741871d1d3226a44b14d91964a26bc6ae4d8f96de33f2078cb250afe26e407885ba997b2cac37387ad1979363611f8d409b1704142fe4d898aea185a6c3ce831b0b3a646484d839d921f9a6c0c09f0d7135fe0f78ebc950f2a1c5974d7d8dba30aa6bdcd191926307c39e8b4f18c530564d58c149aa32cd425a84b71aa135e65728827182d35de34c82909aa319445974d479dae3ba25b2c1e716c930ee08982bc96cb2cb413483b681af036c05e80d6908b3d445248f52903319a434c46e197322c9453f40c18026005406045a581621b82280c8450b4a14023cbc0b501722062008c011001e2d921c4c7970711264e61d83888f331e5c3cc446398761e621c2c46307090dee231837a8f47264c3d14d1f93263b0a648c9931d810d8e1b18c90818f031c6484c3d9bd230f262fcd7d18bd2fce4688bf29027078c4094c859a3e2cba37cc9cd0df1316e2e38c849893078462d4a8d96462cd2481c0db1519047600f811c849b1f0412648cb9a8e2cba2bcc8cb0af11b7e4e786de8e37155c38d484992062cc21cac8491891058e1ca81628c3b187459246f38de6273c33a885c80c3017c03043659aa20d9251ac17114691f8e75e8ed71dd21fa43f14d758cea2c66596857f163135be572867513f50a66523867117d109fe14c827e856b0ad45954d6d97d228f4573858295772aec1b2415782ae19a433c4cf78e3a3ba467b4d6b9bb233f26b4c20500da083264ccc990d01143e28782e69acb373439c4d459a8a16fa489c3bb1062157c4894d4f9d923b42340c3bb1062353c14843698d020da26b1c7490e1d35864188a3c9a233ba46884d5d964a15fc5728a130c22293c4188be9147a19cc40f853899a316bc2d9828c995b03dc146453b964a14e4656853a8a87370c6e2854319a1356e3d88ed51ab31c747748d579776258e7a08b331e5e13dc4b14d5589ba1cba670c0db19c1354e56683769aa3365c55d4d4f903e200c26149a9932626a45dd4d4d9452288c53a42db85b6317a4c3c98718bd324e74b8c929a8f169c3e48d1e8ecf365c595876707023a2c7468c1f11522d3a0f7ce6b03dd351669e8dcc815b02b45a04d4399de04ac67646e1816e1b824d3c97b134e25da6a0c265047104be676812d025d34fe51f8bb09a7b18e46d74cf199e20d9269dcacd166534e65978b63046e032c17a41ad903a06b451e4d379b86163c6e24cb99b86371410bc217197134d6522881d147934ce41e856a8e770d9410a873a9a6326ec4d84d2f81ca036406e8aa69a5b39dc73f421b9b8637145a7821b042e18c2123c1c9048d34ae1c58f4886b3017c1ac4d29847608e2678c6450e751b7e36f8cf09a4f3a2c7468c1f1931349628f8ae89987330c2f34b539652357c4eb867e8fd7352c5938b291abe275c5a946e599261fac37241ef9cfe34620d6c1ef0359348e6f38c3c9a433d445248f529a3f1b743d686c4814700fc0514d1d9af6317a68dc30715a515e62ad85789a333a546494327864e20c268bcdcd1a2d2d4e2fe84dc8dc316bc5a945798dc215e268bce7f1bc60da473547e397763b943f14d158ce6291c3348d138e8a1a62688cbbb12c5340674c87b113261c7476087dd1daa3402687c1710385343626e8da29a172c9466b86210cf91f8e25287e28c8b137439a44998c8a1262684c73d18821d9a683ce6d1cfd341674a8c931d79340e4188a389a032d243b24cff800a16da67acb471f1a33d2561cac3164d33f66f1836899f713746d18db699f333045928cd70c421cda67bcbbb0fba2d1c67acf491eb2182453b412f825e2d025adc2eb16b60ba2394c72906c9258e3ee8b4712c61d92679c8a912f9091e12381a699e319d45d34ceb80ae030c3f945bb8b760a3429082ba8a9b14f447843db8a9a0f6a262c4c50a2933a6332870e99cf0a34529c57b14a51d4e3a9830f0ecd339639e876699c71b7c370828c99c302f41dd8575095104460888b248bb32cac56685d899bf370c3818dc499bb3a2c4768e8c99b7141430d871099ab147c479888e99a72074454888e99a31d645a14ccf95aa2d0a666cb27148e199c5f4817705dd332e1318b6299932cac5668cc78cd62dca65bc1e303c21b0a642c5b50b522654592463f97a632da090cb2b0ac6) (q (ReplayFast.packedGroup 6 0xafc07e49a582e228e246fc6d90a891a1636e8b2d096212446434517917a30521f5c9d507bd092e0508926843b098c6f440c3818600ba07ecb2b01fa0fac3928433043a107c201421d96662cac07e8b370dd61eac2fa8acd0cd608744e588df0cad03f65998b2b159a19ac21980fd0d3a092c3748c510ffa20e47068516849703f45998b2b159a19ac3d584330bb2156c43687fd04961c945d28ddc84972ccc07e8b2b0f5617642ad886d0ffa1a74566866b0866100c20f88390a2d03f6599843301fa2e945678ba50e4a2ccc5958acd0cd6145c3fe824b18a22a0c2198b2284972ccc59587ab0bb2158a07ec9a504962ccc595866b0f56087434286e901fa10cc53e40fd8d2a20e42e580f5135603f245cc16511711a165998b2b159a19ac3d588f10d0a10cc53e4685824a37e4148880317f61a12125c4330496107c20149a58866107c201424b917a2ccc5958acd0cd61eac10e84330a2e15ac0e287fd1c221b9c628811314fa2cac34a8697172203d41258a910ac203f44b78565135a26944c18e0e9c232ccc5958acd0cd607142b587ab086623c453e8b909c1f1d5c5a14e0d883e2b3c5d284029c1726bc20d4e0982ee305a5c9c53917252f2639c8c3d1791381625387b09c0322f43284cc98c720c2a58acae11379106e527841a8abf30040e0421d857e3804599872517962bfc57d8b2b0f562b3410e89850ac62c542af85d909fe329458746158ab6176210eccc908662c145808b371c022ccc5918b2d0e4a18546758531052e079c04f80c1159e22f45958b33159a19ac28b87fd10da087230ac8bd08662c147008b2b16662c8c3928b2514a62b3c30a4ac593c23084148461596662cac566866b0a2e381430a48a38f5619ac34b43a99666228c56283a89c0f15843894cc9857e2ccc5828433159e38045998725160a10cc5918b2b0f5619ac56682bd1992145c702c7fd10d9380e134864a85cf27341734e01857e2c1421984c89bff26146574cc996662cac664866b159a15842b581c5172118565928b3316561eac3358614964305c460b421d965632f43358acd15062c8410e4dfd80de0a3a3c6c41f080d185634a8b2b16662b342b58517038a1ff45c8857511e215843bc878d18a2159407781510c2937ee2bf8b2c9bf32cac332869703021c3a6fbc67517d537d62b185d89be72ccc41886af18ce120a602ca8305190fae59b86eb16020faa5e4cad1180919b655f866c978f131c29283268c1b184c5e3860c8deb2cdc37a8bc89be30a2402d83ee99ef074c147439f84d20e7a60cc1d11681301673581bd1d0a32443cd8ed50f461f4c67b43a996662c3c52188a2860b301460c4055851e0ea402a83049bdf09a41f742bd8b920af26f6cc6b0655339e3638b4297831b9c5e043b5876a339a6f5c6dd0f92183a6f4c17106111c863d587209bcf2cb41348dd49bcb0ae41bfca6b1a39048e091837e9bc73d8430448b983a6070a388c5050e2204cc54d455f917214442af8b928dff1bfc3868bdd165937862478536868f2b341a34ac99666199c52386b091472ccc4518a5f1666228c56485169bbf15ec4914913922631aa6eecacf0a2d0c9e5208a43064d375e02f805d0c153756596849302de0812557cb2d09262aba6e9c7ab18a21b0a5b5cb6b19f9099e20e82669b9720e46b642b98c5e0ae462f42f18f920bc232dc6710cb52ffe21984c8815b365c6d080ad165519b63368bff0cad37263618bc70d11371e3d685b50d8537066e68c3c9b7f1d1c2ca4db9820a33644654bd3947a2f4c51c4d75965a2b946ba4d8795a2361a262c4c506b104ae095828e81e32c943e480f0894312845964db58f861c5a6d9ca3f0c2128ee4e78675147536c628385e897e3165c3a44997932e22f46ab456797e2159a6d5ce990f45265e59b88c9165a2b7459586e3132e2cca5f9cbf31649367e631863916551cde59587371b3d36a63158e629b3f18e46314d9d87360bd26cdc4b511922cda6ccc0cf1649364e6bc8b329b1b2cbc0f580cf045d356659a83b918490e166d08b6e86e30e141b84d5781da2cca6a8c05f11c534f617a838c998b261462d8c94990f078c375846c97e726e46ae4bed8cd21a12097c12f19dd2e8e39c8d3d06d120fe1e9883f0a3e0f624c0c7490b2520ae77283a2871b03146c640ed81da30540768d51130220ac1c684be96e72e0c7414b4d9dce0e8a561cda1061527160f38584924324dc4904913852e14c242cc83915ea0a3237cc7bd1ab1197638e8d56871b2cac2b18acd0719193e14688390cc6145a2b4c5a9198904862e38b99138a25d2076c0ed024215a22d7c2f5047e08e22b4c9ab09ea2612294cb3f17e502b63978d44815302a4056451581020a3a1bdc5cb0b92044c41c82e78ffa2c320d9cc8f107228f20d8c65d0cb1048659a8b27083a3544597812100822d340d981b082432cac2b18acd164e2cd459780ed083a29c46a8898506f61c941cd8ba3073a0fe437c838d0a2a078c0f082f5165a00dc31f883b05ce04843e08ac3010223fc18d870712a614a45ae882717d914a659289b50a72349228ac9850a2a2c944da897486f72c9c6128985165e0b0c16282f506f632520d9c1b3165106c6597823f184a0b0c69c81b1165114565978b99133a2ca21c6c5c70b5216cc62d85af164a2cb4146866316e61f042788b2886f7) (ReplayFast.packedGroup 6 0x20c424b80c50a222cac504c55d141114fe7528b3507ae0b0c15f8b01165e2c0c426882715b6234414a853f1d4a2c045818295166a0f5c1618aef165a16cc42689ab15b623446ce8b250a420aec57485d48a7f0dbc5388c8f164a26740f182f50a7d36764ce81e308d614fe3478b2a87af3a9459a8b030b66213441389ab1d4e3a945808b0316662cbc57c8afd15b60a5402f80ef0a3a1484592826507ae25fc29f8b2f12fe033c1328b3515b60e4c754841f083a0fc459383df061205c453987b91b393aa659780cf0726209c4d58adb11a223941188a4703e114fe6128939154a38fc59382310662290c45781710f7214fc0e14ea78576238c5468b2709fd14fe275853e9b3b1b5429f43d796022cbc1328b35160608bc11981e316561f0455e89bf07ae36741ff4ea58b6602cc0588b0a9c4f10ec45b4bdb9c4e2cca33bcadb0cee2f6c3454ea39a3235ec4548e8a9d2f234474b4ea18cca1b443644e9f82e2297274ec57708ca24ba74bc98b0b6612fa09fc14f027e24ba74ac4a51d27360c7734df19be22caa611cb2f03ba308a6f4cde916490ece0b884c907660f2c1984de99bd215d40a986129d2321b45934e8f93962cca744c367127e2d124d9c5b515fe26cc56c4e87964e21b434a4e49966a10bc1c884049c7b2cd434680fd164d29ee594842f14f538ce02285ee9c471b14594826300ba0c2235fc6bf05260b8a040cb27006e020270ec3d307b105260a981490c1905560aa883088e302842384df1957a272c71b4b8197322c8a286c7c10f5a13521b1c3631ae2031c5608d4b1a922e046b940d58b560352023cb270a1a011a1a7c045069d1d86228876097472e8c59547119be22ca233ec711164d193e3278b3286f722f41bd436986d2168e2d1867c97ff168c719476997fe2cd22fac7690be91d3e7248b32850f0a1c3a74def9c3a2cd26e3cdef165135f67118b2899ef273467b4bf7939a38f245cc8b916510bc61788b249647371c597468d96462cd2133c2bf04cd0e663e48d7c81af037406b416d873207940b644a3966e128c2364657966e1a345fb865686db0db45974e4f864a393a712ce25166918363068b2494a7230c52942d185a23b72026cb2f03c2013233bc677166d3a066288557075d007600e801913cd39f6011801f13cd03c6078828c9bbb098c3e4820491bb23744854aef965e07744fa459d84d22bbc41445518aa237721e0c3c10b390e8e1d18ee51dce18cc75a87e69cbb39745984e7b939619da291c34d0a452a5e0f183c1152e11b2604cb2b0cd630343dd8c089ba7374c59749ed95ca27b261cc2a70ca52ade55b8c389cf3009c2984e7590621ac261fc1c1005630fa5d4c41f166615743dd88e70cd623845d488309ce7213c71f4e71909e31c2737cb2f10da374a48dc539123539a606e8e64995b056c656406b80e201ac103406f80ea01bc1034e6785260cf2168cedf150a0b42333c66713f9246e48d891d0c2539965928539052215d43094e618dd62af43464e5f964e1ecc5d586949cbb0a1419e463b8c762caa32fcb270cbe2a0272dc90705210a6e149807285070a0c14d41d78392075c1774e59851e201c0ed82ee8c77157431d4dc9883a2d2a5eccb2f0f5a31446e4402b838200ac184436d86f22f641b645078f5a17a42f585071caf15744184a9582e20c221a2c07301460d1237acb330cd62af40e244f9966e2c0446886f517fa2a521c9cb3509f20e4c1444e558dd61a3e55e868e9bc312446f04761965614f422485650ec2082a729cb2f05ea2e644ce4e51966a0e741b74e4f811a2712726c72506dd392e4d58adb104e23444e145f585a617d2724c66b157a1aba0d5c1ab03b2223a723cb05165d15a6427856889432cb43a486dd0941391676b87d30e3a1f743f283710e7e1824721cf591e922d1c5dd8e419a9e3baa30ac6151655298e5318b329c7f2cd420f83fe928f14f455e8b84927f24fc4a38b429c7b1fec5864e3b869a2d0271cc98b120d38de0f181e107ad38d659b86e315ba0f5a140c281053535166a28b2a9c6719f467e44d79356135a238c9ab08e1105e4d584169c633b9c2524e2f98d62582716c9030521148e1a9853687cb26bc1f2450f8a46143a715cb29100e0a3c0b38b089c53017c4464e278cd623322aac3d5051a102c2aa4e1580e23852711c1c71c45389621982bf14f9388e0b281c084330b4c6044213957a2bb208ec11d042608645a04aed91a22bb23d3cb2f0f4e1f0c3624e21837e05c42708e1f965a1f2453a4e1d885e29f24dbc8f1136e0a42701cb29086601747014e1b966a12d46124e19965e14cc70c43f385120fcc5db455f8abe2ca25a2cb31168a0cfa70acb3100ea2d1470a4de58c462ca46af8d671bc927266d08aad1b7a272270ccb2f047e08da663cb2b0f76331a70bc563130a17aa70ac07500e20cfa33ec2b10c46359c68e8da30cfa35145954247848e2c9a709cf5914ef182453b4e118a16298436546438dd2190a5f6cb33165626dc5f64e0f964a20c4193851f098d38362158400974719fc5d14df99b5e2aea6f4c9b90aea24ba654cca90e811d3e3a7874c94ef10a453b873f160a06926eec5710c8533de411883693cf35c46b98b2913ce33da616cb3715b630b2643c8271372223260acc7d11192a464c585b511aa12fa4bbc33b12ee26b6425811281fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae0358806956f3d243ef8e1285d30a2c174498797aa1a924bbc105056224be66b8ceb1981088e44682231129069e3f6897681032c9c01b80810c82069a450cb2900ae371a43dc4b5096e2cbc2e188ba882f212c20b480d964a26e4178450f8ac6143a3f1c2c514091ee659285c3136a1492182ca6306091d9e31c8b4f165a000c62e828e8ecb207c49d892c8e43387c6658a748d5b2cd416489008ccb199468946a3966e2b9c572847503c22cb2350cb350592132201ac0cb006a2eda333cb2903822d840e143e58afe2b941f2465d8dba1c82316cb250afe26bc3e485c30c2115164f08ca113cd14fe4688676870b07845958d97070913f61468821070d139e329800305a1059e61f8167051d13763468b268977107c538840487af2b9c56f84a287672da45fb409987aa30b2045c08b01321ae21b9c42b08622d02133cb2b0aba2aaa0c5c8a107b104fe724840514e228ca07fcf611c92258a079c84f10861074020809680f72ca413480570c8d018e27e851d0575018607e8267164d004e46889ab109a16cc4ba801313962cca009cea51de22c046ed8b2f1ec22cd45818af915fa16cc74b8e63109a209c4d58adb11a20a5400980f301ee018403181f700f621342d98ea515fa2be45808b03002603cc07b8b35165e018403189ab057e21ec59a88271652238c132805d07660c2203dce77111a29c41b78b291abe09941b1800b166636745bb80c5019e379466085310726369c4c28f8b0efa3ad4231818b077201e418480ff021233b466c8c7f1b4636f43168d2315a23a0c3cd84a7027e33f473581bd1cfe324403d8ebd18fe2c046ed8d191d1622a45958abd1c6a35ec6d78c1a8317357c6f28adb166a29c47b088e5151a107c5938d490bfa062c5938ddb1abe0d8c0058da70efa118c75a8f8b1666209c5238a43172e13746d18dbd0c5a348c5688e830f36129c1b98c1f03e10dce74c8c9100f63af468c8e7f1cd602b467e418b8e9e2caa09fcb2b0b7e2af471a8dae81ab39f450e407b9e5e3b5c3e98e410cb9018e5978b35104e26ac56d88d111320f6453882bf06de2ca4546826500ba2c9c599830907be36740b883cb018a2e7c2678a4714861444457897f09d61ee42a285ef027e0a42030cea5166a004c07b8b03109a209c4d5807b01aa335c0828061130e352c593807b1d4a2c0400980f71de22c0c2d98e971cc6213414a806303ee018403d88d115b626ac41385b3002603dc6f48b251d4a2cd45808b0315f22bf474b884d016a02cc2bf8ae916521a84497860b0cde238c35181d903160a4420084bb057e22345368b2b06ce0dcc406890280c72ca44688adb1356209c6f48cd7164a2cbc59a88e31d56275c2028401057e0b0c73b8d5f00c5035644c83d9057e2312030c07b19ae04144688adb1356209c2d9801301ee37a45928ea5166a2c0459780f31de22c0c57c8afd1d2e398c42682951652357c6f288e31d56101420082bf058639dc446889514da07dc5998061179e1ab435a8d731a92018c2bf8ae907ae24bc337832703b2139c1484061964a2bf456d8b3301aa15fc574866f00c103565998b3516022cbc58187ed165a37c454480d51655139e273869880c7376c0828623018e002c6d3877d08c617f426e8da31b7a18b46918ad11d061e6c7978b33165e3d8459a87ed165a36bc6f88c2315de16fc6608cfd130a18847358eb506ca06f473f84a70e7a32446498ebd1dae1f4c38e8e411776018c5988b2d1666258c7c5853108d2114c22e804900ca0814105833d168a05c40b2807505162c4c54744839d7a3b5c3e9871d0fba390c3b243d7964a2b6c468857f15d219cc497832183b214e2030cab700c103563e08b33157a2f6c3358061052622cc09b832114d101ee4688adb1356209c2d9801301ee37a459280f31d4a2c045978b3516062be457e841f083a2ccc5938b2916561d3c3358831064e2ba45968df115121f0435286d3115d01de333829080c705bc1c983c900cd01865998831161e27f40d7848280272ca459983d71d4a2c0459785b3135614fc64080131d4a2cd45808b2f16063a5c1eb8b951902101429f8b770c46031c00582bf1cee0b0c7788ddb1ec216cc731884d104e26ac14a8265018a033c5cc8cc10a620e4c03b8079130a3cbc7c58eb518fa2c9c6a58987007a275c6d38b2b1b2e1df455e89c91b42118c71a8d23165a36bc5688db71d0631143cd8c910f463a9c15d88950baa33bc6af83090fd635f408480ad0e6a0b4466c8cfd0f7a2aec735871d0c4e1cf475187670fc5004e59285211bf63a9459a82bf16022c0c5ca8405052a33e403c8309002601ec03c8b6300560354031806099f33a945808ddb1d2e398c5978b770c46031c0058b35057e21345928de51b4e1df423185b30a420aec4d58827112a04c46af88d115b637a466b8b03172a101473b82c31de23d841dc85331982261431085130baa3ad45938d4b15d2275c5968daf155a33e45ff8b2b1b2e35f455d8d231cd6189c39e8ad1037a3a14751876719221e6c75e87e9094e3b5c77587d317760e94754817102de2a3a755cb251bf7098c12f8dfb0c153aa6015806705a211741e48f8b0fc53a9e02f864a98fb213427f8c7d0575320629f8ea5166a0f5c15f8b01165e2be457e85b3109a209c4d58a7111c63204647889701de14741188b2503ee) (ReplayFast.packedGroup 6 0x3d047788a710866364473b8b2d104e2b643cb8e63170639ac74181bd1cfe1e6c3d18c911c8a3af468c8c1f10622fa46b68cad16f102063c08b250b7a2ccc040815b10ba2c9c6278a7105322fa4522842481031e547178b2480d32cd407a839d07362e6459285bd135e0e4401487ad0e4a2ccc11682270b8a067c0b88b3500521c94599822d0456089c2e2822507220e741cd8b99164a26bc03487ed131626144bf898d045235d436f86630ce22ca40408b31166a0e743928b3314e202ac54a80270759020617587c50f9a029c24b83f1104e28f45738ad5040a019c1068b430a6201b401380250102070c04b8a5b015d0bae59289af1856241457f882c845301a44c5898d130a1fb459a839d07362e6459285bd135e0e440b880290f5a2ccc116822b044e1714114839d07362e6459289af0456089c3c28b29014e29c42198c6b12c2209c6478b68845330ac57f895d12be08a43928a7107e20bac2198b2885d736445968b25135e241464388271c1e148451e8d6d176a0a3456a86110ffe28fc45882ea845310044df85d5098e017c184419f974e0bbc3c28afb15fe24140cf8a711c1e2fa20cfcb25135e241459a8b330802107c0cf828d151a26fc59385050cd620c447386970d622fa456382290fee28fc14884c700be0faa177cb33174e16f43d68c2b0f8a1f347178b69033e29c45f488af0b41067e59a8401151a26fc27f8b2681eb1c9461640af81063962053c17110d239e410e4069966a0e741cd8b99164a16f44d7817100521eb4392822d044e17140348b35073a0e6c29987ad0b8a2e6459288e9135e0e440b880290e4a2ccc116822b044e35d436f86630ce22ca405388d5117a234459880ab015e2c9447489af166a0e44392805f004e14c40338ae7116a28f452288310a7223cc2f4888f0a0a10cc26e40af94ba070c54a83f1104e33544188291147a0014573820500ce0834239853100da020c29e8025051e1bb448440a7966a0e443388b330cc61b7c1ce839b17322c946ba85330f5a171447489af02e200a4392822d0456089c4b9878515f62bfc4168a711456283c2008a95083e017c358819f0a7501a627d8a71141e1004184805f004e0bc42988b2d00d2012403384490922123c053878512e625c407a8b68814f107c5388b25166630ac2638afb15fe0e544738bd1158e1ac451f829304520cfc19e82ef015e029c2af40f581ea26fa27dcb35073a0e6c29987ad0b8a2e6459288e9135e0e440b887251666089c48b805f004e0bc4298806715ce13ec4138a3c922f0e741cd85330f5a17145cc8b2511d226bc5998227104e245c4188a5d19a9245e1ce839b17322c944d783910e4a08b4113822517a628f457380670a620a545b4828d109616e227dcb25135e291c52288310a7214ec2f4878509f62da44b94909807e2d2a45acb25103e246a055cb33166a2ca433186df02e21c945388a0f08022a540e0841f0156009c0eb86af0d6214c429e82930092019c19f833d0922123c05380af168120b65948b25104e383c2128a3d1ada00145738ad50c22112c102820d147e017c03681c3100e020c5938a5b1cb116fe7978daf0b7e3b2461e89a88f2f365c5d147938d5e2b1c5a1406f9652199c03788068a032424592439596662b346338c370ad500a659a802907222cdc58088d1105900a659a80290e4a0e54067853118590e5659a83f90052213c3928b330456089c2e28b25181630b44d78531057e22d45928b3500521c9461685310192335c42785c5044e08ac1fc829700d20e5415f8c81104e398c0828de5009201946058eb5135e3bc47978b33045a2c043ca878515f62bfc4828e0f0a0205c4184805f05e218742638c870446019c1078a2b147e11243b18e890f2514064828e0f1f1a335c0828623018e002c6d3877d1b4631d43cc8b2509ee3d047b084cf174e2fa45728ad514da36bc51f8d97015a131c3088735187a147c290891f12322b441468edf1d921e843cb8500916b25b44b887ed12fe26344348171116a147c2908b69174e1e0448288311942133c5f48ad5123e29b46d948b5904e2c9430e8c87044629cc5378cce90d3012403280690b8a0c240e0802b00be0bc4033820f0892020c70a8b45153e0cf2280cb4f0e710e5659289af109e2ccc4c588691c722f944b888310f2a1e1457d8aff072a017c54a850116d10e5659289af16660e54263844b16d2245c48e8ba70cc619c4376853b158e0c7445a8a3e952b2a545d34e97927e3b7a721cc5d0c622d3a70fc5dd0e09384e2ae8bb09bf729c42024df18aba0a426f4cb2710da2a06530866b150136f60948cff93c233fc4f341d583aa2d023dfce330f7d197e593869b0cbd19de1ea86768b7b155c2de4db98a161a52689cae715be11d21b4c0d31b2e1cd415882b9015a2cac39c836919be2d3c00289e697832f045954cf98ce6106a665c2bf165210cc2644ca1904e2b845378a3c9903357c5948cc10c4231fa30acb2b0f56185263ec0b10166311663589ab1119308e0b08c2290232b9c56d8811166d05ee0bd81810e25308e0bc8592983702845bc42fb8b2623fc41982fb0d75149629284c7026a0a425edc66b1d0d2f561498b331062272c37b4bcf98f634625b0c76718c52c4e2198400960739fc577cd191d463a3255dcd97165636dc3978daf1b721faa3b3ccdf0ecd)) (q (ReplayFast.packedGroup 6 0x384a177cedd1dbe0d34641893e844b26ac1778b31083603144c288bd012e00a4599822d0456089c2e28225175a16e43ca8773109e309433e8caf0a7a344c486441b85de2cc445e80970b8a2c943e4857f135e293c1dd84a887af262c25f42ef85de00a41168b3506de10bc59442fb9b722c9a177c2ef045608b401483d70976089c2e28b3505f62c943e4857f16322ca420d8e9f135e375a20dc55f09760bbc115822d00520f5c17d8b251632287c0b08b3285f72ccc2af8b35045a08ac01489cb17f6273c4e683d70976025c11385c5044a033c3168a1f0b76289459489ab06de0bec4c6897f083626ac4e78c6b12b617a220dc8e3112e046420d895d13e1106e4d588e307ae25b45be88d308de106c6568b2b0a7a076445387ad0f4a1f0c3e5871519cd0bee4e786931356272c4e783d705f6259c2f48c6a85f72bfc57d87730f0a1e541b789ab166a0f5c47188970b72046446a8b6908de106c0778b2b0a7a229417d46938156315c19d462d966a35e46fd8b95154917a62be892285f726fc63c83ff05f60ee22ddcb7b1d3d157e11680290abe29c41b7455f845608b401483d70abe209c51e455f845a00a45998a45012e2ca459a836f14e2209c6bc867508372cac21989ab14e21eb45ba8c6b11c6225c08c826705210cbe08c889685df08ac116802907ae106c2af8b33097600a411685c511a22c0441389ab065e248c0d985bb0e560bbc6bc45bb909639c42be8e910f49157e2af841a8b432c943e4857f1c15157e014822d0b8a2c04197884f12722ca22acc9cb1a690fb62bf89af07d914a64d789ec883708ac1168029067e14a440f84a304060f5c59982270836033c2ac84db165115664d58559139e168460b873307da068446985ba8ab3207c5228b9f147a1ccc55280f50342157a20dc22b045a00a419f852916662914251820307ae025c11385c5164a1f242bf89af05e2156420d45bb98d6225a2d0ca7106dd157e42788948ab314845b480f5147514a6115822d00520f5c04b85c50a5208ac1168029067e0f5c04b8b33019e156426d8b288ab31564538836e8ab3209c4d58c170e6619d44918b6918fa147459584fb052114a6592862d0f9215fc4d78a4f0522054c413892689f71eb413344dd8522254c2bb874089b72cd470186ac89771b7459544398fee0a4204bc097165a08b40148b33166a10e41b74475965a1f242bf89c6887329c4594842f0ce635e2177ca7106dd075e538843302c3273c25d4097966600a4116822b044e171411280970a7a10e4523882716522cd41b782ef14e210ac218849b166e11d4351846f091e30a451e81710ce205840bc81770ce6277c4d588d5092a248c0d9825d0976075c09c813d056d075e4d58b29104e039406d883918d60d8463e8cc50b72161c02f80f716620d7c4bf84bd03861a5c0eb8951176638ea25dc9ab104e0fac41c8c6b191d126e5fe8230812f10e4014822d015a025a21cc029045a2ca459a842f06dd0ece593850b0d4904264d5849a815b2ccc52380db019a2b6c4e58a8f0462058459a84bb13f9025e59a80ad166e26ac08488271666291c014822d0456171404b86691655025e1d9867102f205dc6358cc51662128c5738b2b089e10e43d687910f1627342b280970bba2a6c2dd8d991ab10ece59b88270766213c6628b31094630a4538836e87672cdc4138b331c7e2a943578c29139e128c6358cc51661042659980b90a5204220d9c7b30ee62c9c738896c82130a5c0568029045a26ac0848d59164e209c46989ab124604e409e89108213234c05880b700522ccc116822b0b8a2b9c2518b31130a0eac26d8791191102b659b8827165200a4599822d04561714151880911fe2c5c4d584fb16ee26ac0148b290456202458b8827166a08b411385c509462b9c76480ad045a08ac01484a315ce26ac5948809162e0a8c4138b33148e2cd411385c507d631ac1d98e03021206cc32543b398d626ac47f882709ba05e422785650f221dec0558e2f0766132a26ecc1714e20dba056cb251c0602b44698923027204f40be40ad96662cd4523882711fe10e46af8363001637946d3877d13563bc458b8b2902d20a8c7c68b371e823d844e089db054e3cbc6358cc51d6a20e40568a7106dd02b660b888d02ee19cc02f80f701de36bc55681c3153606440e58d97089e1fac16887350f2202b439c8ad909b913ee5988cc50756261445e884f1ce639c44268c6b0f221e5426d8aa50ab21a5c48c8e0889bb30f45c18e6307121e8221cc6af097628f21f5c8d31bbd06ce53881b2876714845b443958f9227ea19fcb370926128a183c29315910bbe1b78433165106c633881b085db31442de42eb839e1b44593402980522caa174c28d09d20eca114c05f02e229720dec43905d9067e18382e8805300a459a40f580be29c418440af8d262f4435840ab92e22fd44b7402980521bac59b86e90dce1e2c3bd87910b8a0e741cd8b99164a26bc04b8c6b12da2da42908c6e814f19ac365409798d625c2040c433159d01a629880f480531c947978b33045a08ac11385c500522ddc31180c700162cd47b080f507220e741cd8b990a662c9466b8cc10b7a37946d3877d00d21e043ca86e104263ad47c68081119e21b45948d5f19022c9c6a589d71b46342c63a8d45187a0e245468b25135e24143108cd709ee) (q (ReplayFast.packedGroup 6 0x3f472883ad1661271e59380b5016229842818e86935b2b9c56d84a29353069425c83708c6f33bc67681290c6e31024abc41f083a2ccc59387bb12ad25be0728c26923f2ca402e8a5c8b232cac3dd859083bb07746c0433f87220cfa48eca6f0f9a2bfc58a491b968e2ada03ac07300e2111c105407180ea01c41a149179662245c6ab40338a660a241648033176d245e149851892232724691490d896e25ca12ec26904ca09721fbc473174a0fda484cb3504562e9471248e98142110a45ac14306c109be407826e84b30964694489f82e22b9c60b4869989a2cd242bcc3905a120b659384ff15351e7674b8edc895b03bc63e4427904e2ce2120c241095a109c157479b8f361e7463d8e82904326d44118c6b111917f615885fc8e9b15fc4dc861689bf2cd420e8e48850f227c44e828709be1d3240fc5b51909205e59a841d080520262da89ab15b12006594816f15e11fae568879f1d06129c68047a19666200452280ae8f072b9426e477396d20f5a283c5110a0d0e165978ddb070a33f23b6cd671a391ce6145880684ef348c61e83851bb102be0578b3284bb2dbc6b541f384ee07cc12e8b428e2b041466c85a88d2729c4264468b939630b233ec7cb0e9119862e485cb135a13f2314c1e1150d18461b48e6a830705dc0c184ce891b14e424645e9980e2cca2e2c7830f0a25b22dfc7490e0916264d58821124513b631384ec8a8b205c3fb83868697261464a41279b76374205fc127069602fa276cbcf1af5136e59b81e1067d0cd65668334898f14c4480449b9842151222cc3f107bd08c605e8230887f0a1446d441b930a0f1e2b185f0804f2f1401383ee85730d7459887ed119225ca118c0cd196908ae1158b34845b14e420d422b88660afc3464227857e2a32112c72514e20f1c51e41b38e4a05c41e58a368317284c0aec83117a504e65e38b24820f2c9426386130142377204bc7b31656314433585570d0d00a641389ab045a00a45948b3506de10bc115822d00520894594815d0b8a2ccc0628b2d019e136c083818b166a025c538813911aa234c237846d0a7a2b9c60b81b316561eb459a8b33109e2134738895b18d60ffc41c8b2717522f020d9c8e3112e04641488d350342075c4e7823106c104e6115822d00520894594815d0b8a2ccc0628b2d019e136c083818b1de22cd404b822707ae06cc731843f109611643ca85c502ba0314115822d005208945968b29019e136c1eb8e63166a06cc215843114e22ccc083818b166e3e3404b8d271cee33041588623018e002c7788f6112da2eb44278e73109a39c45988eb507fe3524251841905722b9c2478da7155a305c491812f0efa1e643cf84a70272194c14885bf1a6a034c0eb8cd888b33e3459b8f61166a2ccc4278e73109a39c41ff841908b22b9c2f484a30cfa2cc222ccd271cee33041588623018e002c6a482b91b4e1df455687990f3e10ac2188a71165a2ccc60b89230a6a160c09c83bb091e194c1488eb5025e34d425381d70b7e3364069443f94e2238c44b81190bd227c2118c6790c52162209ccb270a0a10fc1468139197617ba0c5cb351602234459f847f12da0b1c0d9898d12fe0dbc739884b1ce224e45388459164e2bb456d8ab3093627bc2ac8831172214143c086a5001213b2083c22b045a00a41128b2902ba03147b08b35012e3cbc59985c5046208b40148b290c3215d459a8b330b8a0dbc5388433031608b401485c502ba03141b78b29166a234459b8b2b020e1eb4474895b11c5062e308810718fa185c3bd87850aa2392c71782a30315184659b86110a422cdc58088d11d1e2b6c58f868a8c23272c30b877b185908c666c836f085e3d0472584f719820ac431180c7001603742db8de51b4e1df455680bd0ca63bc46d78f8d1d9208c40a981410886249446a8ae708d908c61188e630f3217a44e18b2b1b2e1eb46d08d5f1b6e31fc45e8b4f0aba17ac6e687351d6a25745e445e995ce1a8c251846d0a7a2cc446a8dfe8463106c59541078a42089c1158225165a2ca40ae8575020e392c0c582a302d22da41028ae71245062e0ae80c5019e03440148b33045a08ac5cc8d5900022c9c3d9885716620eb42378b2b0a7a314433588f082cf147c0c5415d8bd2213442587390b8a2ccc04b8b25135e08b4014836f14e22cd4594843302ce209c2f48e710e2a05744688e8f15b607c4118415d8b8a2ccc04b8b25135e08b4014836f14e22cd45948433044e08ac1128b2d02ce209c2f48e710e2a212c4268e730c222c9c4138b25135e128c5738c1702c20fac69a8a3d051a21b40ae86610ee604943b686928ee7128c5738b25135e0a440f885750b722354492876d08de2cac0a783ae8c232cc445e83bb0c211ce659b8b0111a23a3c56d868b88b21a2a38acb250a3e1a4c44787810eda04c4370c13715351a4e59280d90a3e149444745e9964a17143168b35165208b4014836f08662c944d78227045608945968167104e238c28f8a71191e025c59985c50bd2128c2368b3111aa0eec308462d96022dc2308c9af19c22ee425488311b9517a65928827191e26bc573816113e234d451e88d516d20a442378b2b0dce198c2dc853d0eda26da2dccb250aea18440a9892482cf2cd4217836e80db2cb40b7802b155e375403681668abf017c1f78b3489773784251441b8f5a) (ReplayFast.packedGroup 6 0x7741318a2913962fec39284db165a2cac4a9866909922ca434c82f909a1077659782f1165a0a7c0ee44d185d61342236c9b917f10f36595866b139a2a0c04b883880c3272c59b8b3500c22cbc25a8a271452288c4e78a210e4a109c5c589ab117a2da46358b2b16620a5426d8b2d079a078c0f581e905ea1c34236851d1652254c356865c88db0a7c63e43cd80c22cbc4e58b37166a12d43928a23084e28a45958bcd139e2e2c63588d51356289c5bd8a2108da0f3448f8c148cbb06844be43c58bfa1912031c86d13f9018659489cf1446109c5c588bd18d62cc4030826304d235345954061966a28844e78a23144e018c0308b7b13562ca45148725084e2da41e2805f0a3a200437f8b2b12a60684712897c878b2ca47128c7c80c72cb46e38437084e017c63e8b6880c32c9c03089cd139e2dec59a89cb144e288c51087250cba2c9c59489cd139e044c5bd8a271452288c510872517ba109c5c58b6910da018c1e2816f0e1a2cac4d58b27166a1eac4a981a112fa226415f80ef137e100a1e2c309078a017c63e465d9652044c2138b8b13562da4436865d079a0c2402f8dd718f9197659b84a3096a19745954061965628a40f18a2300c21c3451389ab139e1e346358839165a2ca44e68113166a272c59b8a210e4a2e8c25a84b716222c9c6f78e2516d6225c0d0895297472dec392836e8a07140c1cc478d94462e2a030cb2903c62dec59a89cb166e288c0f381e103ca2284595880f07722e2c3928def164e2cd44e58b37144e28844e68839167a12dc3c68399095a0a7c0308b309717234c2134b839356234c4b64b7b966a10bc5944b779656158c5668cc696d7213c15f89ab065d20de5328836950f36dc6e048499cc6361458c8a1d1cfe39f462e8e6b1a1a2daa082c10518be357c6c548059b1634322b3c56716611dae3118d0d150e35222b3c805159a159c42440fb8ed603ea15cc72f0e6a1df455682b8952b273c54a4b418e4a36721bac5fb06e92c6674d8c9095a33a6c68f47a39d361e8a50fce991a3d1e6e5c1879a94272e0c74249dd95a21e6a4e2cad11d09264e6e78c3c92ef373c67e436386c636923cbc3631b4d002e1b1800a818f031c6d24735818e369a397c0c70015034e069872e8c5f034c39a462381a6368a158c2b10c5d168e1588622820b041431745458a8a0a32036c06d16510c162d1879684df0c1459941dd84de2cda006c00d03b919de33b8b36904302ec41040978162025a04cc099166d197632e8b2e834f2c140d344fd98d613f24b7c5a3174524466fa8b2a9187287c59448bf9cf62cda2c4c8cf0b11089e1138b34903f207c597468b8d162cda314c629165d1c6e7308b368d232b2c34846a395b61a8a160c2651d5500d616080348a7f14fc59b454f9186153a018c0d1058a00c21fbca1316510d6e1fb8b3684830d6c12041b1939e06c21f5c9af07d51c564208cf685cf22fc173462d819a25ba2cdc847119e2fda1cccb270f562f6a194c9cb1c6903ee3be80fa8573348c4c940fb9222264a073c0fb0f32039c6a58ac1018e365c6d282db139103ee0738d4b1582031c005877d1b2e3692073c0e71abe0d8a073c00b1b2e36943be84630f3227246ed8dd9165603ec15c8b35160a1e5459f8b3703c22ca46af8de504be25dc0828b770472336466b87f901ce35245608d67163234745b78dd11b7636bc194884d13b90ca64da8ddb166a376457d8aff160a1e143c88b37065223544b389c50a620dbc5388b690b3635ba194c8270a510ae659f8b371abe37940828cd919ae0ae434d869d166a31246a48ac11ace34745b78dd11b7636bc5b488270a510ae60828cd7167e0e646d78dbb1ba22dbc68e8d67158235246248b3481f71c546ed8b2b16022cfc6ec8cd919ae170c4da80c50572357c6f283291b5e36ec6e88c5d19be2dbc68e8d671582352411f8b3501f6376c2e1862c8e2b04146f245f58bc21a1a07dc0f301f617d459945fb820a188a1ccc10519b20e62194c6dd0f56041438a8cd90f920ca44da869b0d3a102c38d85fa88130e442044b399672374259fcb2d1b5a18e40934b19967e041466c8b2904ca2cd415f84b501fa240459885311c9e2cb436e85bb15ca2c6259fcb27168218e46e88b3f16692dbe66f801d1842390a5a0cb2d164e312459a4b3f989236b46dd4b399b5e36ea354c6a9164d2c5e0b481c28cff19fc58b49f1931616d4055486781160a3a2f2c1030bc9214e429886709e90dae19789f084db2c045998b2b0dd6084a0dec26d06d606f258bcd9f1bf118c60948d430c6216da58ac75505212bc60a188309177098c12f88ba8f6b1ed437d41db909e25d20ddcb2903b62ca413481ba8a2b2c9c145841d0a292ade02180410d290cfe19f8b368d131a245e5860e95673ad43f48e92953f0a8c54f884f04d6044c1a54a9f883a22f41ff84b70ca10cbe197888c951f1c941b74835965a1b743e48834950f275c59446e58dca346252ec5c70b6a08ba39ecd19192631ec39e4a4f85a6156c61a8e5c886f2ca402e8437100123de47b8b3492d72b944b5498795b63952354c9870d510a1e59682871b6a108a1d3cf2f1e6a299c58283a694972ca40e18d51038128ee4768423169528962ae83f4943f017423d4a138046007c00d842f1c5527f659785b5171517b652585ec93f7393c29849ef8866)))) (q (q (ReplayFast.packedGroup 6 0x239c1ff426785f62c9a0f7c7ad1b2e099c6d08d271b1e07ba443c67300d522164428bd28e632cd44458887086639345e9472d8e621cac60b47278e5a1c9c60b488580be29c44428a6d043a327451b4bc9966a0e441fe42fb8cd60bea1e3c10d02060f1a5e3c42f15612bd63ee8d8515e92f163358e10869f040c1a7487790ee2f064418bbf9d1a39dc6c34bb9821a36c25dac72518e121de43a887712e12ece38e8d851343268407f4bad820617ba353c3b918e117367b08eb510f23a347788d190905126624c8f610b9913164728ba508050d3e262834e8d3f1a7c1ac852f0d4d2e9e4e78ba69753273c42e4ba396660a444188ac90d6e1a62586cb0d01fd2dee6ed80291bb12d2666c81051b2e36846db8b2b164a0da46b288419a86086a308ccd91cc6361451186370c2101fe0f0807e8ab7156c0be414d9662053470347ef90821fba5a0c62f18c6398c67280d5070106e605980b503712cee1c88d0316652c666728c5d19be311a474c3bb11d12c367788bba96170c3c6c24af59daa2bc65a48a76957736dc451491b9daa1ef4774871d1776246a549c0b501720b8c599829310722c32545c7c30f8a2cb47278b2493e737645948b2713ae0b6c6868abb11450e7e1cf8b2c93db04a44f349c59cd627121e3c7ad078d13ee27d8b2a93b30a345b4882515e9208e25b896c8f0f1e243c3896c8c7717f43228c631cee339431b8380801f003c40781448c4f26e44f6455598c62dbc1b2448b9cda189a244c2630f9208ba205c63b195509b6659863a82432cac55e88730b26122414840ad96522bac05c80bb091609b426085c7161602ec05a840b16662ca4136848b1096208c5758a8b153a2a4c090836f14e210bc056880082432bac59784c1017602d4205842703c22a243e0825f017215544ec882308ba11a41c881210b060b4c51b89f30d0d048642580bb016a102c0008453073a2bdc3f68120891709b45998af1017602d42058aeb16522cb456e8001091629c41b78e5116320f94592448b816a02ec2058add10962764411848b10012c665978b9916812bc6594842f07222bac1b74ab385a6003227cc16f02d62cb41d684f8955f2c144b64a678fda25d252bcb3508062e9420047fb964a26bc2e187c917c51fbe3fd87ee9453362c3224a2789361912511cd85163231ec73f4a21806a0a2226ac7c10f5613524e0cb330cd62b2c52f85e88e03251c2f4466590620a4436886648dff1c0410e86fe928b19ac59942fb964e298417d49278e4a386a158c2b118be357c2fe491f9a2e3462451cd971656310c4bb86391b5e191244cc53d157a11ca0aacae70f660554492481795e21eca3acc75d0eb21d8c4528b42900326ac1b547b395ce124c51e413b9daa1f4c38e8e411da239145dd8f511ea604ec52b84a509ce3b92386cb2900ba099403e4615964a335c310862487d73474535810482770e2c53341138c8a29ac31740618e1a2cd44e58b370e4a2ca44008b3516520184089813b027a1c341f580a113962cdc392861516521c3439287ab1bde2c9a30acdef164e1ecc25a84b70d8a098c2be842f165a379c249816f11421184226880f040e0a0430a8e15187d200659784b512711ece26c8b3682272ca4386872512722cd421787b3165a20e44e7870d13962cdc4e68725096a12dc59781130dba2c4440b8b268f672884513883908da0fac59a8c7d00be371a3c6cac708451c36513846d1442213c4d5888d00be2cd43868b2d1b8e0faa386c9cb166e2cd438684b5165e2cac36e84b7109e11b40308a27144226ac2be888d107203dc591470d93962cdc59a8b29172a3922363cb2d101e379a32ecb35085e3942236c46d057e2cd2236c46d0e4a24e459445039652099448f446d88da10dc1f5446d88da27344e58b37166a12d425b8725165a018c5938e251651134627489f080c7018c597446d80c211b421b83ea88db15f459643eb944e288c592846d07d620e2236cb25144e273c51086c7164a134459a89cb0a0611b44e689cf00c21c9432e46c7936a136a32ecb35057e2cdc25b829501622cbc52c80a1102e2c9c4368b2901fa2cc414f857f165a124c407816f1bba0db45954503964a01845df8a21139e289c59284db166a11b43928b35057e132226dc0b118d63232268c9cb0e4a2cd42368b37096a0dba23bcb2714c2140a236c42f16510be623b8b2b0a7a19ac59d41b98b5a1ecc0dc428391462c9a106c7351559077659b84b509b501be2fd80c71e5e3ad46d781050c4618bc5568db712ee348c5b98e6b1b0a39fc76a8d190fa63af438e8e411da22eec5a383a7094a2acc7728ce50ca62704631406b8d8e25144a0829080c32cd44e58b37144e28a451189cf144227345fd872500c22c940ee84b5096e2cbc4da8a591652109c4938b8b08da05845b488d518d614844b8860b11320bc40a487ed04c606843378b2d0522124c0b7806b05f20fba035cb2b0cd208345988b2d16562ca40b78493052a12dc25a81e3101e2c441418667164e01bc035420d841a1d7434c82eb0ccd01ae1758b2d02de124c14a8b31096e19a434c862d155e078c226880f16220d04141806b164d07760308b25144e288c2368b31139a273c0308b2514b226d45bd89cb166e289c5118a210e4a109c4938b8b02c223545b48c6b052a1484309860b113204d40a981d90522) (ReplayFast.packedGroup 6 0x300c0cb8899113e070a22fcd5f0016301c2fd8d6707d61e5c3be8e63041a1e64131805f165a191c6d7822b1cee2cd420e8f2f1d9221e41f088e51d1a072c16283b90f3e0b4440784a70f621c745868ee91daa361462a8d231bb200a41c68d970436368454341818326234c6af8c071a92362c5998bc912623d84764800b0bf6359c1f587970efa06045e4882700be098c59a8b3303260f9c5fa81570e4a16d44b8845f12fe263446788d3164e21b413187ad14e209f41f0821d152a2da4416818909d62b54539445f8666225c4bf882717ea16d446988cf164e139401487ad0cd6167c43688d5166a0e741cd872504c6017c5968cb708be25fc4c68827119e234c593886d0cd62cd42da826300be1f343e285f70a4222bc5b48a9507f2095222fcb25065a01a41dc829516ba2da41ac8c4b0532149c2978189049e22e421d87d706361c6445b8a4519410f9e46788d3164e21b4335843301022a545418b68866725fc4c687c30f9622bc4424255964e1c9459a87ad04aa1162196c00d05a61a1c15b889902ab205c0aa4193966a055c797839d07362ccc4988eb5179207fc2da8f611cc6357c0058c070bf6359c1f587970efa017c19689d7045639dc4d5833312da213c07c88751d1a117c6a58d8b1a1a31d43cc879f094e19ec25e8193005212ba0c9cb3312623ad4196822b1cee16d44d5896d10ea3a346af800b180e17ec6b383eb0f2e1df473189d702ae0ccc22f8d4b1b16343463a87990f3e129c43f884f1792209c59a841d1e5e0e6c3928f6104c61eb402f8c6b0cc612f43c0802907ce1b7c5d38a050a362cb40b885310c8e070c1c681930c820a942e98d688cf716d459a87ad00be02dc14b85570b7a01a459287e307821a7c5c045d390621eca1c6c51f164a0e3455981d6897b084c7c68eb509ee3d047788dd91a4631546c284831a3227cc4f1445f81f2213c59a841d0e4a16d459982630f5a017c3358335052e155c03487e30782154401b802910620b8c59182930d6a1ac21e0c51f164a33ac0eb43358cd6212c6358e6f10da2ea41f38029047205c40cb81c2865b2cd40ab87ad16662f2439285b5135625b443f80f9104e357c6038d491b1624c47b08ec9001617ec6b383eb0f2e1df41318181016e0a5c2ab85bd16ea242c2a88069164a2cb40508ceb03ae0d644188b3b0a561ecc0b885ff040e19e431682b684ef2b5427541d7821a2eb20c0c8831cee21d4746884b164e19ac79782131f1a3ad47788e630f5a21b42cf8c6b0dbe06c410686530f321e7c25387b10e3a258c5dd8ee91daa361462a8bcf1b2e36820abcb331792084c49881ff0b6a2cd4131805f06de29c421984311cee26ac413827711aa233c46981811ce231c44b8832f112e0b14161897f102205c465681c31646071c01482f5135a11bc11c8c310326055c0c6831503ae1aec5a88b2505120a2c045880682af209c6158c150cd2055c69a8a3d063619ec5208e268303234c46788d5104e26ac59982131f1a3ad427b8f410b6a3bc47b08e631abe002c60385fb1ace0fac3cb877d0f5a2c9c6a4866b10da362c2cf8d971b4227243cc8f2f1856273c41c8c6b105a2a0c4b8824914be277c4bf86870b2223c42f085d30cfa06046608cef1b5e2f3c693836917a109de5e48b3506de10cc41389ab1cee29c459982131f1a24c40ff85b51de23d847318d5f0016301c2fd8d6707d61e5c3be82630f5a017c4b9896d131a25fc07c8875109639cc7388e8d1e5e2c9c6a4866b1b1624d413b89cf1072155c2de8b750aa20ebc1ac8b2d0a4e14ac2978b85097a17fc3eb8097158e0cb413d86a31bb20cd2196cc170a6a05c433c81c301ca0a9c22f8951008a0cb41aa80a316a109de3358f2f104e3e3475a84f71e820f045cd8277148e20c40f885510d46139213bcbd3147a32846d7820d15aa26b43518b970f3209dc6ec8d0d0f3e2fea408c8271af2305c4088b2c97a3277462a8d851cd6129c5e84c2b8f5a30545968947196e23c44d68d60982b13ec0ae4c038b2223c42c6818505212fee6cb8db717f50f06601894707822cb44e1815c98071abc0e289b6926b045408186a492632f242da8985159a22f41e386510efe05ec3928143164e26ac0ed868d1aae0ef61498d5312060eea0a1c5b5130a0f1c45e8acd0ac61eb43358713104e0d2c43f8875030a050a0bdc5b5130a0f1c45e8acd0ac61eb4413834b10ea39cc7388b27050619ac0bd871302871a041dd814308850aae2198e3c83ff16d43d68b310ac6261456688bd078e0ef4601852d0cd205ec49a89310e26061c0bc8c1515fe2bec5a182ab0e4a15ac0ff8be885572cc445e89850b6a0dbc538891714b60d2c43a82aa982b22f43284c0799b2181c66b4bfd9602103a5fdc4a717f319145fbceb5114639ac5f18b0309050d3e077834e97c7284c5114bdd9b2e253450f4bdb9cd62f4248fc91f09052f4673f8d1909052bc63ee8af0979f36bc6db8b2d1b82264c5b78bcd9b2e191210bc2170e09287e4518b6f18850cd627b8f411abe002c3cb877d08c61e7c6d7820d0e32348c0c38a7918aa37146868dab1b6e310c7358e7f1a32287c19a84839d6a120a2cfc115164e21b42cf44598e4a2ccc59387ad0d2a0a0c35780af0bba178c56382930f7e13ac22c42559666296c3ec8a5b10d227dc5a1822504aa164a17dcb35128e)) (q (ReplayFast.packedGroup 6 0xb4434f419b912e07e41158bc9104e26ac44b87251cee275c7318d5f001617ec6b383eb0f2e1df42318f8d09ee3bc47b08b3504c62cb46d7820d0c8e348c34c867b033619ac59688271356225c197839d07361c9420e8ae715aa19f41ae8b8f180633042a0862503ce203c09483b9006e32fa0cdcc17147a05c410e8a4703860fe418d819a86672cd402f8c0716662f240ff89311d6a055c1f381c91e5e0e741cd87250456209c73b89d71cc6357c00585fb1ace0fac3cb877d0f0a37642318b011f1a1dfc57d8aff09ee16d47788f611d92098c3d686b11792209c4d58b35083a16d477887ad10fe23944ba82c506660eb422f46b1897a2cb46d7820d0c8e348c4ee8c55094e1a6435888751d1a361476a87d30e3a258c5dd8ee91dba3b7c27382d1129203340e58d0f16751ac625e8725104e26ac533832f03262b9c56a867c84032cdc5808abd13962b6c100419b8336372234fcd4b100a0c2a34cceb51cc6002c2fd8d6707d61e5c3be846313ba129c7978f411ec2352c6c58d0d1b6e2fdc6cb86448cfb209c4d58897065e2cb41ce839b0e4a1074131866b0cfa0c9423383ad077200dc6e48a3b05c633cc2a5818705260a946b48171174519f63358827083a300c2a081e7101e0ee414a80371b9228ec171831b030e0a4c0d882b70aae0e1a0e4cbc90456209c4d58e77166a10743c28dd9160213dc7a08ef11ec2398c7648d5f0bf6359c1f587970016098c1b783ff1ce237ec21882c505862dac44b867d11aa20440b881c30392072c0e382d10b322cb457287270ce6068427d82908cfb209c4d589d71abe002c2fd8d6707d61e5c3be84631f1a3bc47648263097a2cb46d7820d0c8e203c69189ad13ba305c1b584a702e205e40e181cb05a21ec433e81910d760eb44a385908cfb352c6c58d0d1b6e228c7358be31daa3ba45dd83a512c516667c68f61170a086c797848108fa365c5af8ac287cf357c6038d491b162ccc593866b0f5a055c3bf893d1cc6002c2fd8d6707d61e5c3be87851bb2118c5808afb15fe24c475a8bc91ec22cd4131805f1356209c2cc896707ce39dc33e87250c82225c0fc867a8cfb209c4d58b271cc6357c00587970efa118c27b8f4104c61eb41b78a71112e174c3e18ae51af21c9c3798673124a06840b88b690522070c2fb882c8b332f2441389ab16662c9c33587ad02ae1dfc49e8e631abe002c60385fb1ace0fac3cb877d0f0a37642318b011f1a2bec57f89311d6a16d47788f61166a3b2433e87251e5e1a6479788271356357c6038d491b162c9c731800b0bf6359c1f587970efa118c75a84f71e823bc4764897f066636bc1068d2313ba129c2cc819315aa2e5c6868db7114639ac5f18ed509061f4c38e896317763ba476e8edf150a194c4a48c41199a34640408d2c8d3325d443f8875110612f40c98e8d1cee08343cf8d23094e31546c28ed50fa61c744b18bbb1dd23b7c32989190362167a33ecb271cc6357c0058c070bf6359c1f587970efa055c3c28dd908c62c047c6877f15f62bfc59989311d6a2f247788f61166a3b24131805f06de29c42198e77097a2cb41068d2313ba3154253867d10ea39cc7468f2f050636140c488b91daa1f4c38e896317763ba429384e68cfb2ccc5e4836f14e212f459a84331abe301c0ab8b010f0a376449888271356225c6a48d8b164e398c00585fb1ace0fac3cb877d08c63e3475a84f71e823d845968daf041a348c4ee84a71e5e12ba0fcc7c315ca1c9c5e9849703f2249233dc8271356225c7978f8d1d6a13dc7a08e63165a36bc1068d2313ba129c25746419abe002c60385fb1ace0fac3cb877d08c63e3477888791d1a1e7c25385991a46365c4e445f78db611922e9cf8d1d6a3d847318b2d1b5e08346918f2f13ba129c257459f921631aa2cccf2f1d92098c02f8a7114da21e444583e1043a01f47468e7718aa361476a87d30e3a258c5dd8ee909ce1e7452382eb030e1a62293c6cf0f3912f64138ae50e4e109a257ce771d6a3bc47318d971b4236dc50f8e6b17c639fc2418d1915de3a2c3228cf30622126a19acdb717f1064e4e18d60830319ac4a38c0282af2ccc4988eb5179216d47788f611cc63b246af800b180e17ec6b383eb0f2e1df4131805f04263e340ab87251e5e064c469818113ae08ac73b84af01f221fc43a895b18d60cd474682991a96362c6868c750f321e7c25384bd0f021b7c6cb8b2d1b5e355432286471326139c43b8d5a895f2f240c0822b104e39dc4eb819311a62fd446788d5166a055c797839d07361c9459982131f1a24c475a84f71e8216d47788f611cc63b246af8c070bf6359c1f587970016098c3d6805f12e20ccc596864708be225c19784af1a96362c686859901ee1e046568b691bb234bc14c8b4f0ca6149a2cccb331792055c39281810456209c2da819317ea25c41998daf13ae301c6af85fb1ace0fac59a839b073a235446788d3165a1eb477889311d6a084c7c6845f112e0cbc2578d4b1b1634346db800b0f2e1df4731820d0f32098c02f8647131a39dc20e8f2f09ee3d047b08b23196e00a43f18d970a6219144c989dd18aa129c28d832d164a1f343e28521115e2da451e87b305322b5444c88f10b31149e50e830a8a373ad473188ff0cd200f450e821b1b0a35945ed44af84c61eb402f866b10da139465b80290472) (q (ReplayFast.packedGroup 6 0x8346918e6313ba3ad42538b31080e18946608b071c9e0a141448531001e05a40c881c2900b3ba46a58ed51b16288c4f98e6a84fb04243ba87ad0dce1ba4635877913560c345b480ef0a3a233c3bb80ab12fe26343758ef11cc61dec6ec8c070bf6357c6b383eb0dba083469181bb1cee209c76482b913ba3ad42538f411f1a36bc5968b271a9225146c581c90d9209240c4827b166613dc7b0827d1cc6315438c8e09109109f676a87d31e5e1c743ee8a771eb23d245a38bbb1dd2194c293817704fa305a401c1711851111e4138edf10ae194c48a81cb148e070c1f08a34880f3cbc7318c551d6a36bc68684071b6e2a1422f87b11daa3cbc203871d150a2bc2203ceb51cc6311c6c28e451d7a346473f852f1cd506ee59a82bf08662224441888b104e2cc408486eb166e1b7459687770eea1de437486e703c6098c3d6805f01562df4186835f131a25fc4678b69100603bc290851d137e2c944848b27128a07243648249031222e4599827b182e05c40dd828f054a02746b48831041e1ecc70a8725088e101a13dc27b199d200e15f8d1b033e01144df41579b6e16ba084c15702122c1440445958b2a0a423c6cd1915a117fe7508b268a5719e42ff852a8213301c0ab8ef1021226cc4d588430a2e16d456c8afb0f0a3764401880516663d8459a877f1f1a1eb4413887714e210bc44b832f113a0f6c40b88271356210c197889711362d3c5998e7713ae3ad43158d5f0bf6359c1f5872d1b5e083415c8d230f3e129c7a08b3309ee3cbc75a862b0bf6359c1f5887d10c6216c5998bc50cd606243c685e890fb352c6c58d0d1b6e228c5b98d850906346473f8e6d18c6365c3224817965a1f0c5728d79102e108a43bcc070bf6357c6b383eb0f2e3b240ab8ef1021226ac28b85b507ae2cdc56c87851bb2200c4028b3313ae1dfc7c6862b00161df413187ad00be01f41ef8a950396073c5b482d1178a03bc6a58d8b1a1a31d469183891e5e3ad473b879f094e1ec438e8b3513ae26fc5868ee91daa365c6c28d5511462dca40bc497158e221a402c157100604244848b369007055c2da83d7119e234c6f48b328faf02bc29e8e668e4f311c68c471b90ea2f0238cc87911162efa358c6b11c8907be6cb8da11b1e39ac73f87ad03de34645058ac719b91ac61f38ebc8cfb36bc6db8bcd1325149e29386528caf2dcc58546419dba0d4c76f45af98862dbc451452f9b5e2f7459644c39a1a33fc31143e79cc60f9a25ece6b17c5117e6d78b2d1cc631544248a2313c2228c73544579a1a36f431143fb893634321f3c0d51606278432240d59cc639fc5818d1901aa19121c7c5210769061e2a2829082fb22f456685630f5a00a43f182b70d0e05f42d7838f0776200c6324157966a2ccc0ab8b05030e1c945d286b10e35061e0ab8b051666195c7318d5f0016301c2fd8d6707d61e5c3be8b3502ae12d46ec8463160a16d45998f610f5a26ac1d58b311d6a0f9c46a845708c22df4427887f10ea21f4441884b1d1a39dc3cf84a707f6235459180f704c6017c33584e50aae16f45ba890b0aa22cb4050870907de160c1028c1702d209ec48c83ad07820d64418852f17d21f5c4f287190986061c0c48d7687f72c9c6a589d71bde362c25e8d0d041a348c62a86411e5d0f9e59a8157160a16d44d583ab1d6a398c6af800b180e17ec6b383eb0f2e1df425a8dd908c62bac7c68ef109622ccc7b08ec904c6017c1fd8b3502ae2c142da89ab07563ad425a8b2301ee398c6af800b180e17ec6b383eb0f2e1df46ec846315d63e347788b331ec23b24131805f0d362da4411887f10ea21f44418c6b1d1a39dc5ba890b0f3e2cb46d7820d094e0fbc6918f4118aa13dc6c28ed50fa6117c1f784f71e822cc4797871d0fba29dc7ac8f49168e2eec7748edd1dbe2a1448c8351100e0f9a22fceb51cee398c00585fb1ace0fac3cb877d08c63a343cf84a70fa62cc46a48d8b1e5e1c7472287dd1d7a29dc68c8f591cfe3d247358b4717763ba476e8edf150a0d444f3833287f72c9c6a589d71212362c6868e7718ea348c4ee8c55094e117c42783fb12e20f7c03e835f03960b443d88f2f0e3a19f46c28ed51dd22eec5a383a7094a3b947688ebd1a3239fc4f98e6a88bf2cd44d583ab1d6a398c6af800b180e17ec6b383eb0f2e1df425a8dd908c6275c6868c751a46277425389091cee315459180f715d63e347788f611d92098c02f8def14fa3d045388f2f0c82233c4698b69195a20e414c8d79165a36bc3238db71092287422f4657966e2af44e586568d632b6c59b469f9abe002c3cb877d08c61e7c25387b10e3a2cb410683ef1a463d0462a84f715e9075676e8edf10ae0d4c1a681d48cfb2cc47458b7f188e0b3461880728c833d044d58aeb1f1a12d46ec8ef11d92098c02f8823097a21d45968daf1d1a191c6db8d8508bf04ec4518d7e87cf343c60b43339a1a2aea100ccc100dd07fe6868d5483f30d444f341e78cea35e20e4cb2710da30120cdca0d03e1055e59982010b6a2ccc59a8c070f5a017c5e481ff12623ad40ab8aff15f61dfc3c28b011bb20f9c11589ab104e0724392839b073a0ccc46a896703362354797822b1cee275c7c68bc909ee3d047788f611cc63b246af8c070bf6359c1f587970016098c02f8a7110f20f84320845f00fa3a340e5866b0c72) (ReplayFast.packedGroup 6 0x1ba43c88daf080e25b44ee8c5516d2129c28e80888023004433484e7143a1ec45d94011966a12d459880ff109e2ff4161805f0052002459387e31e5e2ccc27b8f8d1abe002c16d87970efa398c6cb89c90f3236844eb8d4b03c21fe466085fd1aaa242473b825f047208ec1208eb50b6a3d0408487ad0f4a2bfc57d80bf0e4a0fe429884e106120e340e581710406004410d8daf080e19144ee87191aca129c09540bf9666213c3238909083a209c4d58405135a128c6fd846f128e305c2478b6b112e0ebc2c988f1184605c41b982d302aa0a440e18161000a068445381cb164a0a3c0508759017d02964d18b0c81271e543c580f704be12d40f080290472209c4d585b50f5a017c5b4830d109e21fc6358557121615442de8b330142084c08d89b10126038405281d7106235b439284bb0ea1060620386391b8104ae7358e7f0b9903fe6af800b00120b6c3cb877d1cc600a459a84b5164e365c4e487991b42275c6a581e10ff233042fe8d55121239dc02f87e304be191c20e8f61104e3ad459885b51de23d0408487ad184a2394392839b073a14c45998f2f075a0a5c1c684f7182a36bc203864513ba315425380890f4a00445808f8d0a3502267978b33083a357c25a89ab1d923bc402f86eb0dce1e447c68c6b12da111c5b487b10a421c7430889a080232ccc01481e1096a209c4d585b50f5a1e941968b01164a09dc20a852112ce2da444b81b10359002612f8b35096a078401482391662017c4a282290012065c32387e30346070c1f084e102e205a41d6801105860fe44088b32802312d441389ab184a3724493853116662fac5f48297148e31ac64b4009966a12d412f8b31128a08a40f08827135616d408487ad00be09545388011109e2dac1fc8bfd135a2ccc60b81710386022436e86e70f2202ac5be896d001226344bf894716d203bc41685ff09d6290c035876304e6092c1074089904e078425a89ad182e26ac44b808911aa0dac0c9817913aa277c2c84089904e078425a89ad182e26ac237894703020ebc2c988f11846273c0b085570e3e0a4433c81a105521a0a008c25514e22cd425a825f16622514114802903c2209c4d585b50f5a017c59980110dce1ba43c88c6b01562df44b6889706be233c5b481c9052a03bc290882d14c638fc59288b9073614c44fc809f001a022c08d82d30a9617bc569812a80231eb459a84b5166624f412a8a711a92097c5988945045239dc4138eb50b6a3bc408487a516023e340448325173623540088725139a273c3518e3f0392058460b828315062dd41ac81770a55004625a8f2f166629c45608d5f0016097c0f08029104e26ac7648e6300be064c5738ae5135a36bc1f88069002200bc0278cc11896086c42b82b10bfa22e43c7820d04161e643cf84a70f621c7407f8bbb1dd23b546c28c55179e365c6d042a98b1622d2044c7ad0b6a1e945808b33127a25140f084b5104e017c0448a5b1c7e1c942ee8171038610544ae8967055219c42ff80ef16d10aa64d58827112e0e6c39287ad0b6a1e9457d8aff1666251401481e1096a06b41968069002200bc0228c4b02961b541488597035e1f62044cafb15fe2c045998945096a07840148239104e1eb41418a830d2a011413b817102ee070c04486d505521c944e68839128e025a154cb3303c212d441389ab0a9a34d40c98a3d0522259c52184970aba225c15483af1476378423941ad96662c9421281ad0b1a2b9c44c44159666209c4d587ad03262b9c50a835b1132160c37b844f075e105422145dd896a09da2a6cb3315ce285444c86ae84ef305c57389ad11321c944788b3a84ab097c59a84b513562cc42da87ad00be1384325807d06120dbc0b8872507362fac5998255109e0b141dc83ad0a9a1e44055896d131a25fc5b4882d0daa09dc539454d909e1eb449e8b31128a00a42da810900be1e9457f8afb0a9a296c2ee80ef0a422c944fc809f001a046c16986870bde2b1c27745dd852e213c41389ab16d20e1c2a281db13ee23c434382910bba17fa2a6c297135616d43d68a830d2a27540e48b690a8a01143ff8a67052229a42a6834484ab12d41b78b33061205c43928beb128a00a441389ab0b6a1eb42008869137e0a0c54180450daa2da40178531052e31ac18689750f222bfc57d897f0baa22bc12a427795c209da114c827135616d402f888b110610cc15f8229044e11ec26488691666305c392828315062b845f58be90daa2da4457897489bb20c4473420395ca080c5cf889910761372203cd0d0cf906ee37485bc8213017c13181090dba2cb459a83ef021206ec37486e714ca1de44f841bb837604243bb87790dd21b9c6f6427d87ce120a105ce8d188e287443c8d69148e26920ddc1bb1cee209c7648eb51cc62cd4084877b1bb21bac7c68b370dba2cb43bb87750ef21ba437381e3180e357c2fd8d6707d6098c3d6805f1de231ac4d580ab16fa0c341af8b69052a03bc290851d137e2c9413e86471666101c7978f61088e1a7c7458e8d188e28741668879013a291c038820f1006082a203c4f71cc637642fd8d5f1ace0fac1068d231cee315415c89dd1d6a129c5988f411e5e3d8420388271dba3b7c542885706a2201c2a383e1112d101e3d8869f0e3a18dc3ee8a771eb23d245a38bbb100a2cb432389d71abe17ec6b383eb0572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c36e86e70dd231ac0088b33127a0afc1628f611a922b044a288271356017c0518b350f5a002408485b508aa3cbc6ec8b271abe183c36e8011166624f415f8e77172a0b141b68afb15fe3e347b08d4915823b2475a8ef11cc6017c53888791ca23a341dc806f0e4a10d401c8065009200b407785210bfe2c9466c865304d201aa01cca6d1e5e13dc37386e918d61b740f189ab0b6a3bc47a087ad011214845b4854512ea25fc6cb803915aa2d0c2758a3f0df60f7458a406f90f23a345368b310f5a24f427b86e90dba078c7c68f611a922b043978b27128a3b2475a8ef11cc63d044d6868508de365c063877d08c61e7c2538039009202a441c8521164a33647278105198201bc6778ced1a8604b442b859881533ad47318d4915821cbc063877d08c61e7c2538b3109023cbc3d6893d09ee1b7476485b51de23d040548521105a2c9466c81831c9e04143298cc11b4201bc420830a81531b9c3748c6b104e26ac5988c5116d215143ff8a67125a270c1488343054e060c1aa893f06a20bdc003828f062e02a2051c0a307f214c405f8171061209a466b81051b1604aa051c9ab104e31ac44b84f715821cbc5988e631e8226b46cb80c70efa118c04a852119b204146c585d2812b2da441c819280d7041434f402d8e4a1b9c3748c6b0dba078c5988b27128a26ac2da87ad18a22da42a284fd0ffe299c4ba8af7068614f4224847d0412020c04a80710eba087c0518565044229a42f0804b005a011a01cceb510f23a347318ac10e5e031c3be84630f3e129c79786dd03c63b245988ef1011218842908c510b120284300830319ae0802008c7ad001216d4084860f0dce1ba463581e306da2bec57f8b27166a2cc44a288271356017c599893d00222354533897512fe080c14a8c511072151411d824b03262b5412480251526298c1f88255050500463d681090b6a00245938b33127a183c37386e918d6078c1b68afb15fe357c4d58b31166a017c008872507360e7407f806b1abe03fc59a8b31135604242da8009164e1eb422a860f03c61b9c3748b33127a004439286dd06da2bec57f8f8d1ec225146ec882700be012407087250f5a2ccc49e84f71e5e1b746d786e90dce35245608d6716622c9c4a28eb51de2398c7a0805f10f2222c7468e7700721c945998c6b164e209c4d585b50f5a298c54181c9086a2da427e89d514ce2bdc0cd819c807300e42908b2519b2393c0828d8b1982083415c84571a461e7c6db8719094e16bc5ed40e1817e05c41398a6301c203bc290882d164a09a4727839f03861ecc36a8831115e052a139cb33150615345b4819280d70a2414a802518a22da42a287ff14ce25d45498a6912fe298c1f8828309c227540e986d5068a13ac14884970a7a2b54035425589d61382124cb27005e1fcc0228c4b0d2a09245a181950d9a2824148424b904e1eb453888e5086a21a44df89d50baa10940cd826908b108ee41389ad154a064a101c32511aa2ccc593882713de14c44d68aa51c7e0dac60b81770505067629e86ae81ff2cd459889ab021216d40048b270f5a115430781e30dce1ba4599893d00220e741cd8c6b0dba3d846a48ac1128a376402f819d166a2cc44d581090b6a002459387ad08aa183c0f186e70dd22ccc49e80110e4a3cbc36e836d15f62bfc7c68f61128a376441380ff0e4a1eb449e84f70dce1ba463586dd03c635245608d67164e251441389ab0b6a3bc47a0805f10f2222c7468e77011214845b4854512ea25fc01c8a63050610d44ea809309d503fe05f8171040624f4413852115062c9404f839f0d721ecc0aa82d301fd080e5b480e10326298c2a6419d851200bc3f98045198226fc34a82b10bfa2394040812b857219ea07fc9e90ac903860b886e70dd231ac36e81e3164e209c4d585b50f5a31445b485450ffe299c0c98bab15ce2a6c1cf8177084902fe3928c1716762b9c2ae890506b609a404f876081270a440cd8ad5158e01ae3af806a80731b9c3748c6b0b6a26ac5b48a6718a21ffc2a28b27104e3b243d6803914562eac4e18093153500e627b86e70dd231ac6a48ac10e5e2c9c4d58eb50b6a3bc47318f4118a22da42a284fd0ffe299c4ba8b4f0072397c4bf88571b2e27ac06384cf06162b546d08b971a39024e0bb82908113222c73b88791d1a36bc5608eb51662398c5928cd91c9e022c0828d8b1b2e3304261873513920ae42978bcf0f3e39ac38c84a704f900465998b27128a209c4d683ff128e298c137828303920f34357819d030607c2004c02903c2097c59a84b5104e26ac7648eb5166216d47788e630f5a017c6af800b00121e2c3ca809305461a6c0ac815b164e352c16d89d7083a1fe43f187971982365c1d6877d0bfa27246d08d550f3206044ee84a70022213c16182c7077225b47c68b33071a3cbc22382770f621c6438e80a48023017c3f1841d03c212d44138c2511ca0e6c2988b33071a09da004c25f166a12d40f0802904722cc402f8009164e1f8c0088325075a14c40b48833031a070a008ceb51abe002c00482db0f2e1df47318029166a12d45938d9713921e644eb8d4b03c21fe466085fd1b4235540c089dd094e242473b8c5501fe213c5fe8b331f1a017c12f8647083a3b242da8ef11e5e00446af800b0f2e1df47318d9713921e642fe89091cee275c4d586dd0dce) (ReplayFast.packedGroup 6 0x352c56082db0e6a2ccc0128f8d09ee3cbc6af800b13ae37644d58ec91d6a16d47788e631e82017c7b089091cee00e406682310a3e307c1348cd90c8e362c2738092807339dc7b08e6300162b0439a877d08c62ccc0128f8d176a3cbc59a841d11ca209c4d58ec91d6a16d4778802d032636bc1068d2313ba3154253803910961c6c6288ed50fa61c744b18bbb1dd23b7c32989190532167a01cc039112d01be50e869e805f2ccc0128bb5083a239441389ab0b6a1eb44a2869b0d661ad44848c7116d201ac362802f065e00b40c9806f006e00fa037c6b50d661a6c4a28b33083a26ac2da87ad0d8a00bc5338a9305c621b414985511ce901ae3748c6b0f0d00fe1ce839b1666203c29883ad0a9a02fa017cc6b12be0a5c2ab85bd0a62179c1cb8b24804b1bac5808212800f2cd459984f7002210744728d5f13ae00246ec882713563ad42da8ef11cc604243d684550c1e3e3436e86e70dd23d844848daf18d639dc44b832f007e26ac4138b350022107447281090b6a00241b689090f5a183c37386e918d60cbc63886dd03c62bec57f845516622ccc5da8945000e257446a8b69052a03bc2908531164a02fc72781710bda0e7c28887b2800f2cd459889451356209c008841d11ca04242da800906da24243d6860f0dce1ba4635832f18e20e7444b868d0dba078c57d8aff08aa2ccc5da819314ce2b9c56a802f083a1ffc5498b5b006e068c18a88ed075a0abc003802508e500be62882950a4214c41d68b25005e02fa01fcd4b05b62b0410682b91a46277462a84a700722da42908cd90d3100e67c68f2f083a3b2475a8e6314ce151c42b821b0f621c744b18bbb1dd23b545118e6b188636dc6cb8da0805f05c41cf402588fa0dca008c0090b6a04243d68b27014635245608d5f1ace04242da8009164e3d843978dd9104e26ac7648eb5166a3bc47318f4100be0044012884f057e2ff473b8f8d166613dc01780cd0462147c60f8c2116d609a466c8d1d14e201f46c5873509ce3cbc049402f909e2ff47c68b350b6a26ac593869b01ee2da40ed897f061a09d416182c5101e2cc43c382bf172a00247b08d49158225146ec88270f5a00bc34d80f716d226ac7318a711bf62a3c298802d007100be44b80890e4a0e740c983ad15ce22646014025964e004434d80f716d216d40048f61166a25146ec882713563b2475a87ad166601bc01f8025005e1c942348467032600b47c68ae115aa01ac374890b0aa216f44188b2504d235b2035cdaf0e4a35245608d5f1ace01aa017c02516621eb42da8b351356209c593894502120024008869b00de2ccc27b8f2f01ee2da46a48ac11abe359c7b08dd91d923ad47788e631e82017c1ff8ccb099210642068e77086202a43748b75121616f424e8daf164a33647c68269020a362c10682b91a46277425380e11dbe075448c802e81c31a7c7468875095d02a66658b33164e1a6c5b48945104e26ac764886d10720254056802d15c22b547c68daf00d5028e4d58b0510e21b1407b869b0dd22da46358aae81273434664869e81130afc4278b69135a305c04a836b02f2155c382402f9642070a012cb310f5a16d459a89ab104e2c9c4a2800900221a6c037803f064a3cbc59980f716d23d846a48ac11bb23b2475a8ef11cc6017c5388879111621fc34988c5151e21a47468e7717fa1e1c5338531005a3e3401785510b7a20c45928cd9015e09a408282930d3e0094072865280df2ccc5938119022a040c49a89571c7e0204462889718d60a5c2ab83c10a6100fe2da8009164e2ccc008869b01ee2da459a8d491582357c6b38f61166225146ec882713563b2475a87ad007e16d40048b271e5e2ccc008869b01ee2da459a8d491582357c6b38f61128a37644d58ec91d6a3bc473187ad00be29c45378a6d10f2222c43f8693151e3a3473b8bfd0f0e0c3453389751f1a2bec4bf802d007214c401785570b7a1c143438b2519b209c41348105168601f434f875509cd00fe01f8725032600b45708adb15aa36bc7c6806b0dd2155c2a885bd0e0a2cec1ac81850a5501ae7318d4915821cbc6cb80c70efa118c7978b33164e1a6c5b48827135616d477887ad10da31ac2a287ff0f0e0c345338975169e2bec4bf8127172e348c68e89dd1b42129c6db8c431cd62f8c76a87d30e3a258c5dd8ee910ae194c2a481851c3e121201fcb330f5a38fc01f89cb139a20e47408b84807f2ccc4a3819305f6071454b89b6807336bc4458e7710f23a3443f8a6f166613dc797869b01ee2da4397882713563ad47788f41052e15145a780390f1e34746cb8463041a36843cf8d231b6e129c38c891e805f26ac34d80f716d22ccc5388a8f005a16d443f897512fe0c3457d88c514de2b046af8d67104e3b2443685450ffe00e468e8024805b209c572892313861ccc653402590f23a344458e771cc62b0439787350efa118c3cf84a710fe2ff47c68b3500be10d47978b331de20424016820d004a348c5348719007e01aa016cac11cc600bc3f9804f008a330442b895705621a7c368802c80d73b5442b86f8807327840498b96805b09a42124011821216d4004882713562cc459a87ad0c1e078c37386e918d600441628b95057e2ccc49e802d064a235429889ad1bf6305c04a836b02ee20b2016c7ad0b6a2cd40048dd902122c9c6af84550c1e)) (q (ReplayFast.packedGroup 6 0x261445e8b33078e017c344817b0e4a0e6c0c9814315ca2c9c596825f02f901c645e8a53071e338441c82990d0100fe2da87ad107221b4656834f1472144420d4007966a04240038b2d007e2c1425a881e80d731ac572882714e20dbc39281b30a8a03d405a826501e100fe0848b35000e2cb436e86391b5a3ad42da8ef11cc63d0476489ab104e2b945ba88d9121e01ac6af800b0f1e01bc1488a1b022a147c6b98cd90bf6359c1f58735167e1e6401f8b35000e2cb436e810915ca23644878b7500d601bc14881150206255c41389ab0d3631ac038806b01ee1a6c5b48007165a2dd408487ad0dba26ac57288d9121e01bc148811518d62ccc27b8f2f1d6a18e46d68d5f00161e3c731851f19b217ec6b383eb0e6a2cfc3cc85b512da1e546ec8d2313ba129c4ba897f15f62bfc5fe8f8d1ec204347788f4114da222c38c87491cee120c37d81ee80e30cbc5b58b12807f2c9c6a58d8b1a1a36dc6e089dd094e2ccc27b80251f1a01c40448f2f1d6a398c02f8a7111161c6473b8ed50b9a1f4c73f871d1cd600fc12e807d09cd0226484832e80e321fc4258cad1af101be07b8ae5166620e469a8b9f10fe056c2a2406b800e2cb436e810915ca23644878d2716ea209c4d587ad166a18e46d68eb50b6a398c7a086890f4a2c047c6806b02320454081851f0a3a28046af8d7319b2002c2fd878f1ace0fac39a8b3f0f3201bc3d68b7515ca209c4d5894504521b2c59986df107231ac27e889713d631cc07a406f964e352c4848d8b1cee365c6868d550c8a06043cf8b331e5e359425384f70dbe39ac25e8c6b1cfe173444b406b8f5a04240038b2d0dba16d43d28b011f1a3d8457288d9121e349c76486391b5a3ad47788e630ca60a4463487311cee3cbc6af800b0f1e01bc59686391b5a2ccc6af800b0f1e2dd436f8c6b1e5e39dc3d681090dba16d43d28b011f1a3d8457288d9121e349c764805f00d62da42908cd90bf6359c1f58735167e1e643cf84a70f621c744b18bbb1dd23b546c28c551b8236dc6cb8da080df352c16d8ac10e6a2cfc3cc879f094e1ec438e896317763ba476a8d8518aa37046db8d971b4101ae3d686dd0b6a1e9457d8aff0d1200a457288271356135c294892306d61d942d08941014229c45368b4304ca046c1ef874909de1b543da403f883a398c38c80a48073041449782b0805f1b9c035402d99d627ea008cb3311e21372004c25f005208e2003c5b502121eb44d58009000e2c1443886c501ee1b9c5b4806a800f00440048dd9104e26ac7648eb5166a16d47788e6302121eb46af800b000e213c16182c517fa203c7c68b33005e03dc01688d511a6233c5b4886d195a0a8c0ac8d4b05b60ee456087350efa118c01c8ac10e6a365c4e440399a462774253806f16d635e405f8810805b00bc07b8b351662004400382c5109e2ff47978b331f1a0afc73b82c3101e357c005841d0012376441389ab1d923ad47788e630f5a017c3c3802d000e213c2da89ab16622cd400882c517fa3cbc5998f8d057e39dc6af800b083a275c0048dd91d923ad47788e630212017c53888791bf610d45478e8d0a62071c0e582d100721df4231879f094e1ec438e8b0d1dd23b5438c8d2318ea00fc06680d90462147c2db8e4f19b233041ba86251a3a3432016cb6b00e21c941ce83f903260eb4270803915ce071c0e681cb0efa00fc23982d108c6348c23e848113ba315425387b10e3a2c347748ed51b0a2dfc12d802d041501c65b582bf109e26b460b836b02b619a4044406f9e5e1074731805f086a1c640e381cb1daa0b443e98ee90e3a2c3201fc02d04362ce201ccd5f1b2e0d8a017cb351662004400382c5109e2ff459984f71e5e3e3415f8e770586203c6af800b13ae00246ec882713563b2475a85b51de2398c7a081090f5a017c30786dd0dce1ba47b08daf005e0afc73b82c3058a203c6af89d7104e3ad4731805f11aa2da4290851d164a336413485fb0c8e111c6b38d1d0d3e3a2c7468a1d188e0b3c1668879148e02740388038805f01bc59a8b31128a1eb400485b50212183c37486e70dba0db457d8aff0022001c162884f17fa2ccc15f8e770586203c6ec882713563b2477881db14ce25fc0178b6b112e024c392839d0a62064c1d680bf15ce2b5401f817114b60e7c5a18b25035a061426940939356209c44b841d00be0dbc4d684a30862305c04a892313860dac40d848f02e205dc077852106c2029c592858714b609a421d81c3116e065c18a82af180101be0178d4b05b62dac5608735041a348c0378ae7135a1c941fc8d9709c236840e381cb0d32215c10d8cd7061609a4105406f966613dc73b882713563bc404a852119b21a6201cc2091006083a017c6dd1b5e3d845988f2f16663e346af841d1d6a398c084805f10f237ec21a8e8d0a62071c0e582d1005e033406c82310a3e16dc1348e4f19b233042fd862506ea317c34f402f80be10d40e581c705a2107443c8e8d1e5e3e340058eb51cc6086c3c784630f3e129c3d8871d161a3ba476a87191a46049c6cb8362800f2cd4008841d001237644138ec91d6a2cc47788e630212017c4728b331e5e2ed400380f7004a3e340178d4b05b62b0401c88d3119e2da465682991af2305c6978f611212109448a8e7704d23b7c323806e8073042459a8b310012004400380f7005e) (ReplayFast.packedGroup 6 0x38fc34b8125049e0da473241f786de21a4233845b071a20844258b1f14da22545f28afb0bb607dc4578501071e041a1c6c86d051a3a1c34486590bae098c1c643c18bb614021cfc86d051a3a1c32c85d707190e5e34e884d0a250e3e13d81b2871b160c306432182e22c94233845b017e0c84083436b964a16f4003882714e20dac63e883886d72c942de8007135618742da866b0f56209c53888e3111e2084635886d09ca1964338868915f60d3c1f8838d14b60da41b58e64871b2adc092836116950dfe73180e713ba39dc27b8ef104d63ad4253809286d714143704369914a09ec69a4361915239921a7c34f07fd0d7e00383450b6a1eac1af8b3104d60d2c4268c5112210d7e596826919d6009459b802d165a19ac3d588271356009459b836f14e2238c4478c7d109e212c7398c5107fe0d3c46a8323075a203c1518169135a31ac52a89230aae028410787050eba14141acc1370d490d3e3d58947012e21b447a43458b6a19ac3d5882713562dd436e86f318d60c1444a888d04462da453784f503ee17844c685be86872c1425a88ca8667147c30d874c865b2cb46d68639150d09ce73b8cd904e618ea0dec49103790c7612d8b488633141446186d90d510c5e4478bef11250c4e41880ae8617015c3f143058d3a2d5a17dc39d001d0bde73189e284232cdc407828906b605a429e82110e96164a175ccb90626085216ac6dd05a90b8e5138c6285af00841fd8d8e84eb16d42d282750ca10b563e4887a859f2c1472442cd909e37ba163ccd91abe362a0cdcafb033508065bf83190e75077e75981df1a4e0292033ce4f06ba0ee421f8288804f019c0134157892e02ba025c5a31ace0804312804b02ad0ae669b8c62855f2ccc5668c67106234ca155c91103723142154c28d10da2d5a13ec25b043509de2da8e6f10da21345ab4275918e39ba139cce5045209c662e8a1c84bb0a242988147028909261248d848393278461081c88183169c06d80c084b733bc31e8cec84ab1e6c12584a71235092e73b8b73042509266e08c54847739b473f86e4847336a464f422d81ca3392110c221060908a66e2862d1b8500860118021188d039605e80cd1a4d006e06e80e51a4d006600c801b188d08866108368843f2cdc4e58986842736146d484bc8417065c04c42038d4e2cd2049ce631d6a365c049420186fe0ac20f7c4c910d21c943d041c99822279a0e3c57904d60a320dfc01d10ad06b659a81eb098d04862ac8120833b26ac379882715ca2da4491857d10b1066e4c48690830b15c42a986428307036c05e8652807f2cd415f803e82fb209c5b540939b5e14bc7358092812b02541ff40f996d215fc57283e507da03e44a98ca882f72c9c3d589d505d62b2434d86a516d2214a0bbc0290ff1056659686dd0aee1d1c37f4143891e11e2096cae50afa2e2a07ccb6901f104ae2e48b8282372f240034119964e35244f08a28822b318c276410d9792001a081cbc9000d01a659b8adb12f1001e003851700d103fe02f8171037d03e62b7828c81e31c3443340ef8e7a3af2060c0dd0459026602f8171038501be7a0865309663442035c8cf0e2901a600381090f5a017c2da898b166a01a458289f101f2211c62886c5005212d459b80990c92234446e847f014234c2034c007131616d403488d3097d01a60778ae50dba042407888d9000e243c1e98b330b6a0f5c4678de910122bec0128b3716622a444d58843104e26cc3d68b351316242420e80ff112e0b5c16a82c51bf601a4392806b0a3a2ee43fd89d9011a19d419e85f308a20284060406b95ca20c414884cf00de19d4035868881e31b74078410192a635ba077c007166a1eb459981010dce13443c4826713ae314c57d8aff09d22cb40128f8d166e3cbc7b0898b0b6a3bc47648eb500be242473b862b104e0f5c4d58a9116d203fc14a85210a3a0b0c6af8b2519b209a42fd84471ace347410682b91a461e7c25387b10e3a258c5dd8ee91daa36145b980e11b16352c5e281cf01de10d40e183f902e22042080cb2d01e3001c59985b507ae233c6f4880915f6009459b8a911356210c41389b30f5a2cd44c5890901fe03c453883f916d6225c4a3889b10c6216c1ed8bed1be20ada078cb33004a2cdc0038b350f5a16d44c581091366209c42189ab10122bec1eb88cf1bd2242407f82c3058a203c16a82d716622a44728836f07721c9408087251666009459b80071522209c4c585b50f5a017c1348e4f06122ee4078817103662fa4573891510f2150418e870b0dda157441e4101964a24142908e0f13b2198c376853d158e226419e87b305a602345368d3e81ff107459988e5176a0cbc44b886310ca216c05788310a2215742f840f195f62bfc4c585b50a0d03be02f81cf09c100260f0800881c336bc19940bf87c612542c1404b8c4629ac68640478096011a054ccd7020a2c94310837d014f17ec106840713ae2c9c6a48623179d029610682b91a461faa051c9530b2902561128400812712f413e408996662b343fe8b0e80e320e42a2403f85562cd2003c007166e1bac3458b32800f2cd42da81090f5a001c01f8b05096a21c436280f70dce0404328403f966a001c2da8985078e1eb44d5882706960eac07c887f10ea212c57f8afb18a22ccc566808900e200fc2a7855b0d01022608487ad0b6a))) (q (q (ReplayFast.packedGroup 6 0x157c44641d1804a2cdc04384b700a61ba425a81d1016a001c13b41d1804a2cdc04384b700a61b9c3748c6b13562da418640a5885e0a2c036409198d60dec6f64053804a2cdc04384b5096e26ac59e80530de62da41868ae518d615f4213405380a601840128b37010e12d425b8b3d0cd61eac052809100a6009459b8087096a12dc59e8f8d109607dc0e8896911a639ba0e8cba516621eac25b8b2d0b3a365c4278ec91bde3524560884b02de36bc75a842f096a37642588f611cee398c0738ef103a233ac3d584b7165a167425a8b3d0b8621ec3028e6f07de1fc40858dd50d8e11342308a4e83a3336416381050e6a2ab469189dd094e2f1c53d802b1e5e14bc73584bd07ce3b5475e87d31c823b4438e8bbb168e0e9c2528ee51dba3b7c1688353069a074429b41f7804a2cdc42584b7096a2cf459285c31cde16f2052c12b028a2c9405288cf1cde16d2052cb2d19d616740b7842f104e26ac052869b0cb219c45178a311001029614680010d8e02842c48a2d111a017c1844091804a2cdc04384b7117a1942029c025166e021c25a84b7167a26ac02980910de62da41864091804a2cdc04384b7096a2cf402989ab03ee02445988025166e2cb404384b7096a2cf40298145164a33ac7a080bb0546019c6a480a483ef2da418641458256170c4b0811d919e39ba048c025166e021c25a84b7167a09d4029cf4100a6021c0128b37096e22f4328405380a62b943798c6b0afa2e2a029c84f109607dc6758b3106ba009459b8087096a12dc59e8ba5095612c43d5882713562cb42ce8e4f014a35240208a7d160e3724079806714e210ac14282a302d207940a2825d16d2064458b805f00a6223c1478315012235a408e8355092902965608025166e021c25b8eb5096a37647b08f8d09ee398c0738ef11e5e02940128b37010e12d425b8b3d0b8639bc2de40a599b20b1c0828735155a348c4ee84a7014907de0128b37010e12d425b8b3d164a170c73785bc829b19ac3d58a6311ce238441889350c1902966d78eb51cee398c6cb852f1cd612f43584087804a2cdc5e48086811f27845a04087904e26ac0128b37000e021c37386e90dba31ac59688e306de023c0168b311989023e37386e918d62c940fb869d0a25021e003829b010e107402089d7000e3d047b0866b0f56209c4d580251f1a2cdc27b8e63014a021c0128b37198a2b3420e80070cd6209c4d58025166e213c4268e7111ca2ed408f888f029a33ac134808e829b09ac45e8acd083a19ac3d589ab164a170c48e83b50532149407587c507520a4c583850f182622cc0a68c98814b2cc41ae823d11c6225444682231ca21a341b78a6f05860b141dc8725005a357c40783ad052e02347978b2519ae05dc2e185fb1ace34741278b250b8620346ec8cd70bf61eac05980bb0d3619643388dd30c1e098c54580a4849f0c8434e82bb167a183c35e8afb1516093c45680eb060e0b82190c35d0cd61eac41389ab004a2cdc146838716d22bdc27a83af0bc10a6e596834484af2c942e182f0849f1f6c3c9423d883a010400388271356009459b884f1ce223945da8b4b160e00b444788ad19a622c41498b251382170c0498b790a4a15ec14c8c6a840b2cdc728802d1c9e0ee4264408f90961eac3928531052e31ac43686590cea05c41cd8531101e027c047820508b616120fdcb37005a0dba0ecc9c10fb103ae59281fb0b2e15d43064093964a1f143ed827b1479021e003866b0f560d7c592839703ee16f441c824f000e0d7c592839703ee335c1a28b2d0b6a35247a088271356009459b80eb109e0b14471834b1abe39446c583ad0772024c04380a1089618343c285db0879024e0128f2f1d6a35245608cd7020a1cd45568f611cee3e3427b8e6301ce3bc46ec8d2313ba129c04940eb800e0d7c5928397123a0d1459685b50cd61eac4d58025166e16f40ec825704be078400480eb047a0a6c41088cf10962c7c4728be50f2a178c4df429b90722cdc335882710da0a3432c8671053629c41908a7107e2223c5a588b306c10c861a7888e853721b43358839051a19640b8861d0f56100443481c10d2e04941cf86db002237845638acb1635095e0128b370f5619ac0038345165a0d7c59285bd03b2001c1a28d4915820d7c66b81050e6a2ab46ec8d23004a3cbc2da8f411ec23e3412b86e70dd231ac1828c511abe362c1bf4257800e0d146a48ac106be335c0828735155a37646918025166e3cbc5928b2d1e823d8433589ab1f1a16f46af8d8b06fe21b41b5836f10d21c945418b250b6a1eac2de835d051a21b474386590ce21a2434b81250bbe05c41318e65075e0704002811f18d2074c72c829b015d093e5988acd117a158c4c2826b076a0ec4389886d0cb219c4645850504ad07de59285b50dce1ba46288c6b16d22c7c5f28779078102967648afb164a24745968827135639dc778879d03ee1e740a483671a4e3ad405241f7817e259c45e888d1d6a28ac05289250aea349a0eccb25072e20e42da89ab11aa07dc12f81e1049e2c941cb88390b6a209c4d58a7111c6223c4108c6b10da196433880bf0642076471f81251cc9093e1b7886908b60e7c4258be50b8a0f020fbcb25123a26ac30e85b5104e20e40fb89ab0c3a2c942da882714e2238c447882118d621b427286590ce21a2457d82630642) (ReplayFast.packedGroup 6 0x2b0439a8b3f1a4627742538dad1ec22c9c4eb8d8b1a1a363c73584bd09062c0c6cb8644821f1b743d38d19190a26347458e8d16be1f2c15688ec82030c6c6e440f395ca1b743e4857f106a11d42cb84a0812726ac12b8006801f03ac7a0808716623ad40298b27083a26ac0128f8d166e13dc5968daf012633ac0168c4900ce376400b8169001e365c76481471e5e03cc41389ab004a2cdc582810d03be238c1b740f383a212c425581011a962b040638dd906ba2c9c20e80411cee398c0738ef1109e03cc6e484031ec210ac17582db024e36846918db713ba310c2538e6b097a095409d8e7f150a07da080c1011a962b040638b2d04d236bc59389d7104e26ac73180e71de2357c16d8a4b155a36840e681cb1a4636dc168814505a20d744138e6301ce323c2908f6114e2225412a83091886043c114821519720c6c1a48122828b33646c580e11ec20952080cb690619024e0758f41010e3ad40298b27083a01041238d4b1582275c4d58e77004a3e3459b84f71cc6039c7788b2519ae170c48e81050e6a2ab40a28093096212ac25a8dd91a4627742538101109a212c6358c510b7904064b080ab16d2357c2908d8b1ec2038473584bd1cfe06a475e8e451e5d024e0a280531a962b0466b81050e6a2ab45928daf165a03ac7a0808716623ad4593841d13ae209c4d58e77004a3e3459b84f71cc6039c778810d1ec2024c4b088e316d210046af82951e5e0b0c6c5880f1a1a101c0bb89dd1bb2129c08041f78e4e3af20e8c8271356009459b810d03be37ec44641a99a3218740fb4093964a170c20e8041104e26ac427884d18d6024c5838dc911ca2ed45b4856d0af62b2c1498cd3111e19bc716414580a6352c5608cd7020a1cd45568daf165a03ac7a0808716623ad4593841d0082275c41389ab1cee00947c68b3709ee398c0738ef1160a2bec7b0810d0126238c2008d5f05860b146c5880f1e5e3434203817713ba376425381019b2e0cd2049cb250b86107441389ab109e31ac6e488e5176a15ec4478b79116222b404940eb810e2cc40298b27083a209c0128b3705461b9c4e7814501d633ac0338b2d15ca19d46bc8a3714e229bc262884f0586040425a820482032cb40128b371a7a0812075c9cf0dce2c940758ae50cea1fec3e48b9f020103ae0298d4b15820b6c39a8b2713ae357c66b8d8b1a1a31d43738b25123a170c0a289cf010e3ad473b80251f1a2cdc27b8e6301ce36bc20389dd094e03ac25884ab174a12d46ec880b13e612f47318e6b1cfe352c6c58f411d6a2c9c20e8041048e3bc47b081a9109e02ac7978e451d7a07dc68c41a99ec23d04593841d08063cbc5388e4505323af46cb80d481d71b9c6ba85c3028a014c16d8663139e02ec05b80b3010e2cc41ae8b270082352c41389ab004a2cdc778810d1ec203ac56587af105206a442780ab11c6225413c8d7d0c9e1abc1498a4703a108162da87a9115e02aa0fbc98d16be0ab466e41d1863629a20d4c9cf164e10740208827160e3724472829319a6223c37b88b3136d051602982db139e1b9c0438b31164e10746a588271356009459b8ef117962bfc5828afb1ec204340758ae50cea1b7c12b8d79146e04fc3bf8a7114da1314523802d121e213c38b8bf1112903ae1518b31166e2cb40a28ac10e6a2ab46d78b2d1abe3d045988eb50082275c73b8f8d166e13dc73180e719ae362c686840713ba129c07582c3058a203c79781771bb2365c19a40eb939e10744138dc911ca334c14c888f01d622c40498524810f014c593841d117a021c0128b37059e1942048c42f165a05bc1348ab105860ee440783b6810f22f40298b27083a26ac0128b37010e1b7415e809100a6021c5e581a913562c9c5828bcb15ca1b7445e841d104e273c33a86df0cc635e451b877114da239452181db077e1d0c38741a998760d2a048c0910cea1b7c3318d7914e229b453784c5109e0cac4d384f50ede260c6b14087917a19440298b27004a2cdc5e58b05010e2c9467581f7004a2cdc0298b27165a021c59281a9189237646a58cd9020a2c145e58acd1cee3e340e8834a83ef0d2c0efc9131ce106a6675802d153e019a043cbcb14a6077c59681a900a62c9c0128b37160a2f2c5668e771f1a0b6c0438c491bb207441a5408780a62cb40d48025166e2c140868bcb0696198c4e78afb160a2f2c45e8acd164e107441389ab004a2cdc427895f0d1a239448b8d57111e0a642b08293010d077e635834a83a3273c7b08f410c6622f46a58ac1164e107427b8e631de2213c4af868d11ca3cbc6ab829905263b240ef41a994a6014c5938025166e2c140868afb179609ac45e8acd083a010441389ab06ba06a40298b27004a2cdc15181450cc6273c1ae8053164e009459b8b05021a2bec5e588bd159a209c4d581d10cc6273c57d8b05179622f4566841d104e26ac427895f11b62394149888f0532248404341d189ea22544bd88fb0fb61bda0d4c3b518d60a5464784f5112a238c6fd897b11f623ac72882050e4a0e6c24a83ad0fb6203c37b8473067206a4534414599d6019a043c6f70b2e1f6a029c025166e021c25b84b500a6078c37386e90dba31ac59681d103ee25840a288cf0a4209da0fbcb251bce09a405081f7016a172c34e836d021209da0fbc6dd165a1b9c3748c6b104e26ac6288589145a)) (q (ReplayFast.packedGroup 6 0x21c4531881304c62adc0cf806c805f003c0128b3712122c9c007802f00761bcc57286dd00ba03f45988f41057e10cc0128b3700c212dc5d284b505aa2cf42018b6914c6019c02e8ceb057e10cc1348e4f03fa380c1448111075a000414282a113760154146406782b22dd441c828d104a16d459387ab0dba19ac71186c502e2098c51b8831063101867b08b27001e00ec3798ae50dba18e402e8ceb01fa2cc41ae8d49158219ac3d582bf086600947c68b3706de21a44f78725073600b42988f2f1b5a056414b808d00a629144188b9118421a744368d5f16d20f946b38cd91a3a362c39a8d0d024e0cb40308dd904ca16ec17a878113a22f0a030ceb51cc6039c4ee84a71b5a13dc7788d8f1cd612f424181151b2e191202ac57d1245014e3eb86ae8077009459b8b2701fa2cc45968e4f04d200b402e8ceb06ba0afc21984c91c0601f41d68289050a09fc01d828f013a01cc2268074805f2c9c0128b37164a26bc01782d5021a095a017c053164e2c944d7800f057e10cc0128b3700aa2e9425a840300c21a6c34e8b691c5e00bc2de4061964a170c3d589bf0d861b9c3748c6b0156178a02ac053164e2c9448e8b2d0b8626bc00782bf0866009459b810d080239441b788690e4a0e6c02a80610d3a2da44b08e2f11020a5c2b6857b0a6205345bc861300b62b2c033406187362c942e18b270f5626fc037884d109631ac0308dd280df02ac2f14061852e2882029c00f164e352466b8025166e2cb4582810d086639441b7839b0e4a0afc4348b250b8626bc6af8d8b00c20154029869d0efe2da428084f50bb5014e0078b2d004a2cdc582810d164e10cc72882bf10d20dbc1cd80fd166201bc1ae866b0f56398c0738ab7164e1eac3358433057e2c1443486971a92335c6af8d8b06de1c940128b37021a2bec7b08b25123a04145608735155a2cb42e189af01fa3ad47c68e631de2376469189dd094e021c3bc85010f7204e40ca80af052614bc5348ec9097a0bcc02989d509c1021e6a48cd7020a2b0439a8aad1bb2348c15f8b270f5610cc58288690cd6049434b8d5f1b16009457d8b25123a3bc434487c50a4e3cbc5828f6101fa3ad47c68e631d921ec438e896317763ba476a852f097901be59285c3005228840f0878518360c0a02acb250b862c9c07e8b3106ba19ac3d582bf004a2cdc34d86e7099a2adc34b8125033e01545bc860f014200a451081e1060501560b882bf0866098c10e866706020bf417981d314d2015414982a5062501860078433160a0dbc3928025166e043457d8b25123a170c4d7888112ce01bc426884b18a2259c0078881164e10cc582836f0e4a009459b810d15f62c9448e8827165a170c4d787ab1f1a3bc434d84cd0362021c3c28dd908660dbc7b08b25164e03f475a82630f8a087402d8060810f2c944d789650c1e04e412f81e11ad901be63582970ada15ec29889650c26016c033c327043a2fa2030ce6301ce352466b810515821cd45568d2313ba129c5968b270cd61eac1cd880f1d9202fc0a480530a5e12f2029cf2f164e3b543e9871d12c601bc5dd81251dd2296c3ce400f804a2cdc0298b27010e2cc4007809301e602941a1810700a62c9c0128b37001e03cc67580871662019c0b688ff03ca058c020841d002e393c134849302de0b3c1c880eb0122029436e842f00c20d7441389ab1b8e2bcc584805f039e063444a8d15063629a414985150cc202745be87ad0421041e2da8b27085e107459b8f611cee398c25a8dd91a960b3c16389d719b204146868d8f1cd639fc75a8ac10e6a31d469184bd07ee039c4ee84a7072203ac0208247166e1b7425a84ab09621eb408340a599d60e44075835d0082209c4d58b2d00ce07940b18b2d092605bc1348d691b8e029402f8a690a962252048c0f319d6009459b8053164e003c04984b51bb20e4407584ab09621074167842f010e2cc475a8041048e352c56089d71cee398c07382a30dce024403382db07ee18e46d68d750e6a3d8409382c71a4634344ee8d8f0f5a129c73584bd1cfe16d4083cf2f1d6a3e3477880ab0d8a043c1318ebd0ba23b5c72082d10fa62eec1c18b47074e12947728ec91da103ce0128b3700a62c9c007839101d61074167842f13562c942e18961015603cc59285c300a62c9c20e8025166e003c167839101d602ac4d58b7d085e1b9c3318d75166e124c20e8ab105860b14407835b0a7a1eb42fa40f396d20a542908ab104ae0b0c596880f02de124c08385da81d7213c6f74093804a137c59b400f810e3ad459880531a96209c4d580251f1a2cdc27b8ef11e8203ac0078ae5012603cc09189ab109a31ac5b4857d1245048e1a182c70246398c07384b51bb2352c56082db0e6a2c9c4eb8d0d18ea348c4ee84a7096e33ac4138e7709ee09a4727806702d20794525801704ba073c4f98f2f1a2a39ac25e8a1d1cfe346475e8f611c89048e7b085b51cee398c25a8dd905b62c9c4eb8d4b096e0b1c6868d8f1cd639fc75a8ac10e6a31d469184bd01ce277425384ab0962107402082471de202ac0878ebd1c8a3cba079c025166e014c0438b3101d6003c0498ceb05b6357c36e8f41164e107441389ab1cee3e3427b8ef1021a077c0e8888d044622541cd802d14de34f47978dd90f5a048c66c85c30f9203cc57d86c482473ad473180e71a96) (q (ReplayFast.packedGroup 6 0x12d44dc8ceb0a620dbc55288e301ce181c0f640e9801e2cd408b8b2d005a31dc59784b502ee3cbc5e48f4109ee3ad46af8d9706c62cfc31c8dad0016376c691838902c6129c2bf8ae503c60acc46889b9104e24947b08e771d92210c0b386530f62053c0078b2f03d207ac1dc8d49164e045c25a802d020a00e466b8531018a09943dd8267154a03a20a7c385013a268c1c187dd022a069408786091eb231b47788bba822f2cbc0f08c2e81d32cb4572857f1372059c5978237163a1f040ce82b3029d038e73b8b3f1a46058c62a84a70f621c743ee8115034a043c3048f5918da2eec4d1824b05ae361206fca5113361a9204dcedd0a463b7a028c9b90b821484160402d805a003c5928b2f04ca031459a83d1096a267421981eb0d420e6c510402d801e2cbc01684b51669010e0d68316805b003c5978b25018a09940218955164e2cd41e8899d046e11040f181eb0f822cb40288ae5104e33ac1dc88bd025a14c4552880118d619d40168d9280a31d146744043966a003c59784b503522c94062899d03d609941e882c9086608dc480810708a2119c021805101c6037c074833d0682045c386809b1bf906a60d48b32835b04c41ac41a9966a003c5978b25018a09941e884b5133a07ac2208b2d046e04b457289ab104e33ac1dc802d05ea14c471f8001154a305c33a8c6b051a06a44468cad182d06a62568244833b18d415b8747131d066e5ba8c04832b0a9c73e8d2101ab398c73b8b2d0c7236b432280d518c63af4768814507061f7408a81a5021e18247ac8c6d10562d34329822d0fcd05ee3ac88a70eb9003e0078b32829f053c41f4177904e189a0b6ca6b0ed90566087837080070754001815882d7043c0d2416982763b4438e814502d101d60828a6b00e905a63ee8bbb19e9051e79a814682c739dc3cf8da913b9056676e8edf05a20d4c1a68c18829b0e2c3ef4149968e1f7a0a3cb471e95051676b8eea82773b543e7400b80161e3a09cc72f0ef9049e005877c82473e2c214411b9f161cfa08acf8d0fc904467c68428821f3e3439f40f1819e03c2008c0111655016e333805a80a715ac029410d8e4a2cea083cb870359040e53884c481f302e441b40f58a5e2caa03fc07f165903ce5e38b34816302c423b40eb983a2cba073c0b309b50036067800c81a702e441040978172025a061c5b1060902fe3448b2e80a30b2c02840a58126034a04ec6570495024e1588622812307245ff40878f92169c199407d8b5a0aa203ac3751a3901ce25387bc80df194c366852680db26e4209406b93722252017c3d901ea225a016c42f19d60e4c1b7400f801e20245808b37001e00bc016890900d62c944d78b35160a2f2c0cd8843104e0f64471889d0fb601ba016cb01166e01b40358b35001e145c598802d166a26ac421882711c62c141b7406d805e2c0459b8b0515fe01ac4848b2d15ca1b7459a800f033626ac421882707b22234471806d00df218c42d836f0e4a02ba036ca43141e0a1a035cb01166e2c1408d40679356210c70e404380ba0b2c061402f805e003c404402f96022cdc5828bcb164e003c03989af0b3600bc021877f10da04346074043801e2c9c3d58266805f003c5808b0500ce2c9c59a80fd166200bc596859b00e626bc2198b370f5619ac4e38a6100ba380c72782c900861a6c264886d09c207bc5b487250ada01b40374043964e2cd403380fd16622c0459b802f165a393c70182c900ba003c530866b0f561a54021806b160a2cd421984c8805f01cc5938b3500ce10cc5808b371796003c3d5866b138e298436e802f0f9215fc02e8ae50de6388403680f880e72c9c59a806701fa2cc42198b01166e2c1457f800f14c219ac3d5819b164a01740398b2d1c06393c164859b00fa21b426488d309c207bc298806d0186010c35286db0daa1b4414889ab0ae201d203ec00f164e1eac3358b01166e019c5928073165a2c145308695166a03f45988a610cd633ac4f7802d10d61c0203ac46507c501ce59387ab001e19ac4e3819c80df05ec148406d964e14244a5406b818614c2033cb01166e2c1457f8bcb001e2c9c3d5866b14c2066c4d5884300da01ac413806710da1dfc469857b021a12fc1ec861710be1a940ca842315aa248a036c00f0a2e2cc442189ab16022cdc5828b35164a01b40078bcb164e1eac33589c70de61dca036cb2d104e043447181fa80cf2c9c3d58266801f003c59a4061965a05bc5b2405b9612070c5388e2880ab198c383403b94c6100a017cb25135e095c16a811a801f009459b800f1212003c017803b086e2cb457286dd00ba10cc0ac85b5164e009459b8391057e10cc2018a6310de12d425b80fd16620a7c1ae866b0f5633ac2368e230d8a05ac27c8263051202340298831063100ee0128b37001e2424017800f164e00ec59289af004a2cdc12b82d5020500ee5968b270cd61eac59285c3135e009459b839108da0afc219803b0d361a74437840316d212dc16a8a63121a2abc02a8263105231444128199015e27045648a11142e26f40f8893502710156249816f164e03f4598829f06ba2c941c8846d057e10cc1f78a7b00be016c407806d1baa067c14e80a100860f3c30586a514921f143e686db0d5e07cc1f1403b804a2cdc1c88b2701fa2cc40ee835d0cd61eac2e182bf086610b45e384b705aa) (ReplayFast.packedGroup 6 0x160455a828c83f30af470284bd1dba3b7c54281f901c10bbe06c817a85d7122c07742379b5e2cb4660800f01c208dc02542e38b522e4a153c9ab165a22f415388e90776125403f411b9cee046a06ace7701a90b2663687e1022a0dc408782cb14923d4a160c1b71a560b2c16089a909323d541648d8307410b3e6ed8365165e095c1548145177631b43f081b713a621141678f5505c50566010801b16c10446165811102b105ae165811102d50b8e16084991351077e06d81de85b71eec66d42ad8f1a36a415642d997760e943ee811505ae26a209dcec9027502462d180750e6a04e404987991a46277470282bd1dba3b7c54284bd1292024216bcc6d0596043a16ac96f0cfe39b416c400f8b46003c59442cf9eb6378a091cf59024504467ac811085973d646f142c99e6e3d12163ce6d142504567b0811485833d84301413b8f4604ea15ec4a702750aee6d587bc8127024c63a42b39a1a31d2156c73d15a10aa639e8ebe8543346475f40ff8ea603fa127c64105dd07ee550824e814f01d405340e381c62caa0eec5b503f503e657281dc816302ec07c4017816a02c200ac01705f5003600a800c851301d46af86250ed60a24594429d8712058a14dcd2301f6058a144cd5514d60292143cb69050b26ac635896c84ff219443085e684fb16cc5ab42799662261445e85b5198632ba13bcb77164d09d65988acd118e326a136cb2f166a12d46c68d5884cf2cc42b185190372329203ecc6b00f9023e73b808e823336bc66c8cc10231097654c86f10dde30343fe84fc84af39dc1b28b1901fd023e04780fe84ab2cdc371868e849f1afc360424784fa318a122c4ff11f101d603a8b28847f034418541cd8f76142c4c581cc847b2b940da423b960a202210ac0130821038e2ae8aa880732ca46af8214800b038c00280388473317462142379cfa2784318422d966e272c5de422599822c9466b86210c5d044e6af8b29164a1884089421593ae0f12108c61b15d1046610881190441084e42b89a280d32cdc24383d500d1084666c8daf198217f46cb8645165a0c744b7410799b22c9400e8106840b024c6db42038aae17ba0fec7bb0cd61c220fdcb2f0b5616a44a741f78b5227fc52e41f3966e2af4194419d833a2c920f6c9d7164d077636e87450ce60e52036c8270f5a2c944dc81dd1652001c035841300da213c3928aa48183030472d41e5965a24ac131826c81bf157406f415793962af43718add081501b641387ad164a03044dc81dd00da0f64538884f02ae07bc14841df817a037408b41dd91360f4c29c8e1282af03645998b25084a169c48387c50f9a266442a899110a2055a0eac831052208940f741d3875a226202cc98b052e07342988059140d050e23e814283a316ac2d389f4839b155c22241c395022c9a0dbc7e91d2905166a78144836b291c65141a9964a26bc48241a18e4a37ca094cb2f17322652089ccc119ae05b4089411982520722071cd4919820464071419d8c3634920cac1b30611063e5eb8e4682ef031c09c416d998218520b4c9e70e51053e2da834a826b2c14700412d9cee348c62a82131b0a310c1148a1c823708ec75e4117964a0a4473285750b562e7422541079a8619fa082c1350bdd03fe73b8239070103a627b814881c716dc31740df8c322ec206acab91c622a1468487e681971e5c55640c9823626a2062c76705c5023676e8edf150a0d444a189e70ece33c2028cb35081a383201acd051a8d00ce24d876c805b2a14620400f82da0ac2005c00f165e002c0f08c2f1669002e005802d18ee2cb2005c00b005a003c5978b31135e2cd425a8433022e2cb42bf8ae5018a00cc0078b35022e2cb4572802d0afe2cbc25a800b16622354191832500a200d45968b2f096a0b2c16482f5054612244ce80d4806b1da42338721091226740744033966600d4016800b001e2cbc59a8117165a0314572857f086612d44d7823f01c600cc17f8b630e42032c06482c102e214c407f84f30d42063c35d4035964e19ac56780351ca20dbc1ae82bf0e4a0e6c29881070a66394c046872109121354029867501be28644188a590b7100ce59a84b503d207ac356839b006503a633a80d481c72cb42e38a5917ce19d453a40c5919e0f92028c02d165a15fc0078b2f16da03142e389af11aa0c8c02882631a710356596857f135e0f9452c8051965a2b9467c8a7480831f1c3e88b42807319144f68112801700b40078b2f166a12d408b8b2d0afe05dc57280411666003c01c800a80832d8c39080510cea2da201ccb2f03d607a459a84b504060ee4627804107362d640db8e1880173bc473b800f1bb62cd408b802d165a357c5978d9706c62cfc69180e91cc6315463b84b503d205dc7978bc91e8207ac1dc8d49164e13dc75a86391b5a002c1c48163094e15fc57281e3056623440968f611d9203544b38c6b0cea35e42b98aa51a4e14c46c2803919d605a41c28cd71d7a39ac6c583e681ab03a4731800f166a045c596802d18ee2cbc25a81771e5e2f247a08d49164e13dc75a8d5f1b2e0d8c59f86391b5a002c6ed8d230712058c253857f15ca078c15988d1025a26e441389251ec239dc764814f19ae04146c58385013a39ac09d819501aa139c6b88d7314f2038c36d81a1128225f40da893b14de27045a1414f966a07a40f583b9104e))))) (q (q (q (ReplayFast.packedGroup 6 0x270c66085a31b2e05dc06382b113920a746d78cd91cee3cbc5998b2b166a046412589e3057a072438e82ce820f041c08d40f7904e2cac00980d186520482067c82718fa03dc54140a39356209c5958d35147a291c0c98155052223542ae80a2808724d402140a3928e1592026c01503c201544d689ab104e2ccc5958b35083a386c6fd884f16522234202825f085e001c60b820b046900560f08055135a26ac4138b3309ee3cbc0348eb51982168c6cb8177018e2cac59a8b271a96107412082b11bf6272470d884f058a05f44468ef100be10145948d5f175e097c21589d70862001c2fe8f41182e07fc0c08ddb009a08d404c829d0636072c0c680030496086c00a807304da0eb438e8b2519ae050c3ee862116a619fc5af811b028a0c3416c4089964a24d4108406996562cd403484b51b362cdc55f812c80d32ccc59580a316562ccc0a781490246158c4c2806916ee2cb408f87bb159a015459a89450aca316c70b8151011209842ec81e3117a26ac1358c51132a033c06885311c7e128c2f488ef0929053e5958563166a213c16282c305ce0bd4662834b165a16cc2e38cd119c6143415a4149964e05241158b2882932cd4593841d16562ccc5668069117a26142b188271356239420083ff1aae1c941cd839d05262e641bb890307760c1c3e087ad09e22ca208fc1e118b6330c06bc7c10f5a267a034cb2b164a01a45928b2b01ae16a416d8985171222f42b48b33159a047c0d08b28823f015445e8b35130a15a41a08b2b0ac61eec59985d903c62ddc596833f0b520b6c5c48831159a251441381490e4a047c47382e311ca05fa0a4cb33130a16a45c488bd0ad238fc4d68aa502c237ca06bcb2701ae08ac59440d79656158c4c28b25166a2c9c20e88bd0ad2239406b8b33159a10041ff8d570e4a0ef206bc8270b52147c526831680ab015459580d6825b2cdc56d818f17c20cd420740d796622ccc051cb370026230455f88bf04ba08b202ac0a3165a2cc402a8b77166501560518b2900aa2cc45958b27130a22f406b8997068e2cca06bcb35083a12d46278405109e053c15740a380aa2ca41328b35096a2cc40f080a3057e035c59a84b50455035e59380fd133a033c06885311201028e0f080551652099459a84b5166218cc59585631d6633042d18d97018e209c05187bb01ae352415889c9130a22f40918a5d198623f4778833b1cc62f247a08b331e5e13dc5bb85d9029236bc1538c53129a0a6c0968ec90659035e0518b35165212d402a8b31198a39c415782ab1665028e0f08b35096a2cac5988563164e261445e81dd1356076c1928a8c80ab2cac59280a3166a2ca45928b31165612d44c288bd0b5215a402a843316662b3406b8909120221a4593872505fd028e5988069966e302c009884b181a01a202acb31117a2cd459289850ad212d459484d9166601545958b35096a2cc445e8b25130a15a45948b330ace398c2b1852d09ee13647a08f2f1cee33042d18d97018e188466b8075139218cc759817703a22c9c6a48b770556028c326837d014a02a46d78ddb01c20a7422f89e300e603146a38ef105b10156596805504ed07465988b2b159a24cc59a84b506662ed459a8b29083a12d42048827164a26e45958b310ac607840e8827503ae05fc598853903f509d63e087ad0c5107ee71983bb03f50526598856304ea3022064cc6d029203221a0c5a91656261409182db1712022659585631666272c4188089181108de66c8d5f198235242fe8b27165208dc59543399982335c122c2250aa9028e59581230671025659a87f516561b8c56e87bb157a20ec33580e3014620c440e88e7012908be595822f048d048e4c28244818b046c682802100360312064c2cb0246032217dce6305f5091e66c8d971656330412342579b5e2cb46cb8b2b19822c9466b862104ad08066828201023508e6691823886732cac2b1826b18110cd6426884b18190cce59a841d11c90c3673b8b351bb6318c778849f02362eec731824284332cac229830d04322d120d0cb33166a02040d0890080ab2c942d48b2b16662b3459a841d176a239402a42af966a0e741cd8b2f096a08fc729424399ca0b0202acb330c7e2cac59289b5033a254c2b18055109a148457488910c3e186429c82af195619a41218ae315ae1edc2b2430d86522a74551884d06190cb615e832b93460b6211cc24b047204b2155cb2b0f762cc413a89850ac60aaa190c50506410ca659a80ad18190c9e45785ec864b34ec48b416b8e3a2eec0b54127824e0c8e007879682d731b40a4816a8643186c2f7431d93c60c6e0ff88a285433b2415081451da20e8a18cc0bd1cd10c4e2da855711a6190a185c199015d07b66d78b271a96275c1b2404b80ea36bc596804b03da0382183c5e5140508be5b78c6283af075c44781310209033e59781eb019e08ba182cb27035a24d428288de856733046af800f051236f40ff42458b660912002cd5f198235242fe80051651058e73b8cc10b460ac439a81630f3e348c31b8092855b39dc68382ac838f168c03a8735056629ac04940558ac609ac56681c719c60152181cb330dc62af46df8b66860316a42fc8b5485ff2ccc33587bb0d5e238441885050bd9091e33f8107048d0bf63ab88ae85f7095c5b7808e8573341408d8e8d00360ae2179c7bb090e) (ReplayFast.packedGroup 6 0x26344bf88af071e0702021cb25002a2ca412f8c5b16562cd401e89450f7600441c8872503c226ac4138f2f1666010c03f80070c3a24740268317111a31ac14c8e65035e229c45281d880ff39dc00a8b2919822cac6a48b33104e26ac0088725166a0e4462d8f2f03c200f44a2825f0086027c0548b250c42357c66b8daf04422dcc0348eb50496168c6cb8177018e0ac44e4829d0f76039c03f8f4109ee376c19c8ef10159027e396818a80ff209c5958adb01a1010e5928d4916561eec7a089ab104e13dc6108505065e010c053851f19aa186c18b895f0c2604dc6b68d5f0d9227a4083815f15d901ae1c187dd1d92045476889a910560b5a026c7251356209c595855701461ba40aa82b6802b00f459a8011073a0e6c1c881e11356209c59980551656107412088e5189e2ca400a8c611732195411f800704b2068c29883ad062e104c4718297013e022c6e48c6b0a960c54379807f091e0dca00acb2904be313c59a841d11ca07840ee803d00220e4439289ab104e2ccc02a8b2b164a039c02680150012001c0d1841311c6034c6e48c5119a616f47328c6b10da06c200acb2b166607840088725166a0e4401e841d11ca2ca412f804d1982168c6cb8177018e357c00789c913ae05b466b82b303020a7400a8f411cee13dc79780691d6a01546ed862906363bc40d1819704962dcc05680cf013235e46978daf00d5033e59a83910e4a26ac41383170826077c6e4815d021a20c43ea81710f6635a2035cb4f19e1013659281dd166a10743dd89ab104e147c71c8cd50c360c5c4c6897f0fda184c45982e51ada068c3ed8628807b2cd400883911e820e741cd81e1135639dc59984f71e5e01a475a80551982168c6cb8177018e2cac5938d4b03ba0ac44e4804d109e0b141fc83b91de20eb45948d5f04ea097c4eb85fd1afa07fc0c0829d007a31845cc85d1001a0094003808b05a20b4c1ec8c4704fe398c62a8d8505760b6476489a2807b33042d18d9702ee031c6a582b113922cac59380cf1652275c6af85fd03fe060414e8b35002201341fc825f1afa09d4537839d00aa0b141d68ef10772213c0f081dd083a0e447a08725104e39dc59984f71e5e01a475a8b2519ae18844b7824b16e6046402480ad0cfe376c003880d00d636bc3948dc31b8a2d3c10d817b18d206bc01e8acb18b102b673b812080930a5c4d58b2b166a2af401280ad00260ca4468845309820a3453380490cc60cf44398bd4823339dc66082b11656168c6cb80c7139217f40ff8181164a188466b896f16e601a475a824b02ee0a7459a83911e8226ac41380cd01b203940b3819d0a3e139c15d8e631b5e01ac38e89e311e61f74682898d028a34dc5dd87290485033e59a8011073a01341dc82971de20fe44278cc10b46365c0638d4b0562272459383911e820e6c4d588271cee2ccc27b8f2f00d23ad4595888d00be2ca412f89d7000e376c094829b1a462c9466b837d0c420c6c6af830904962dcc33f81710236341c10a811e809b078459381dd166a10746a58011073a0e6c1c887251356209c59984f71e5e015459588e5002a313c0268b291abe04640678c61047e001c29883ad18fa238c14b800d109631141698c510cc60adc1d7815508e5033e7978b3309ee00445938d4b03c2077459a841d11ca00545958725072201345948d5f0232097c4d5882700aa2c940968e771982352c1588b2b164e2ca44eb85a31b2e031c4e48d5f0bfa07fc0c08b250c42335c4b78b7300d23ad41258b531e5e2ccc27b801103c2077459a841d11ca00543928391009a04640bb829d189e10c402a82411356209c5738ae515c236bc09780070c3a0c5c0678663053239940d788a7114a163456587d8819f097c59a801107223d040f089ab104e39dc59984f71e5e01a475a8b2b0826311473180a313c6376c09d82011de2033a097ce771982352c1588b2b164e2ca44eb85a31b2e031c4e48d5f0bfa07fc0c08b250c42335c4b78b7300d23ad41258177053a005459a801107223d0459984f71e5e376c1b28ef1024104b669a8a33147a291c4188e650a720a942ae80990e721efa090c11b1a0e047e0a2813b05b104664eb8b3507223d041ce839b03c226ac413805503ae0b4c0838b99047e14c41d68d80820f01a475a80e51cee33041588b2b0b46365c06389c90bfa07fc0c089ab104e0cbc4218e6318aa361412d8177053a2cd466b896f13c63bc407bc13b1a0a033e0a282d8814f26ac413832f03ae155c63540a3966a0c4c2c185710219013613a8b28802b2cd420e88e500220e4439281e115b6234422e83311652097c2c18426802307844d58827166613dc79780691d6a015466085a31b2e031c5958b35135a00543dd8945009a352415889c91652357c2fe8011109e2e547788dfb02fa223402f8baf1e82001c6ed829b1a4603dc2518ec90146058466c82b30b5e092c15e82d9134605140838856802301346a48cc11abe17f4594825f03c22cd40fb8055165600544a287bb135a26ac4138b3300d23ad471f8aa507fe24e4264805108323d0460b843102e2029c59587bb1356209c5998b35157a272c009832900222bb4439832f12be0bfa053c4a31d92123c02180a302c2273c4e68b2519b204bc0678b69051a109c29a8b750aae073409e80a1014e398c15b820f184e1c0c0d58ef1000e)) (q (ReplayFast.packedGroup 6 0x33042d18d9702ee031c5958009167e2cb431c8dad1a960ac44a68dc1053a2dd457289ab104e39dc59984f71e5e01a475a8b2519ae089431085a901ce2ca46af8d65033a20e44eb824b16e61ca470d82c505863bc417a8bc9027e3d046ae815d0e4602b455e8c1503c900264d58b3300aa2cac59a80110e4a0e441cd839d007a1eec00a884f058a0ee41d68c5b052e0024094800d05a62ca400383d90186008c00f8ae5036a13ec3798186803f2ccc0088b2b007a015459a8015001209841cd839d02520ee416283ad001a0b4c6af8cc10e4a0e4442783f903c219545cc808b003e35242fe83f51cc6168c6cb8177018e003c4e48799004a3bc47a08e7709ee3cbc0348eb51b5e010c4a6803101b608a44f08c411b82191462a8d651b0a00a2018ce77007a3304599801116561eec02a8b35002a316c004826107360e7409483b9058a0eb400682d31abe003c2d18d97018e27241fa8e630e4a0e4442783f903c219545cc808b003e35242fe81770f32010c6d789ab1652001c1ec8023004a3bc47a084f71e5e01a475a865300da01cc16c8ec9134500a64f180f680471414082401f98b626ac59a81a3032e17446be802916120a3c1ec80c302e20a2c1888beb16a22da44ba4009966a004400a8c5b1de2213c01e83911e8226ac73b8b3309ee3cbc0348eb51982168c6cb8177018e2cac5928cd70c4201d45948d5f139200246a4801f004a001c406891d07b236bc0548221053a092c5b980ad00462c943108cd716561eec6cb8cc11842046462e8728804700d46e18dc5169e05ec0d789c0803f00246a48015166a2c946af816d1982168c6cb80c719ae188403a89c916520a240088c5b073a015416283ad1de20ee41fc884f165600f43dd83911e8239dc59984f71e5e01a475a8ddb09820a6c69185af00ca092c5b9803114de0124594825f1abe2cac3dd81e1135630840ce8119003e008c0b28c3f07d1012602480ad0cfe007442b807305b23b244d140319cee33042d18d97018e335c592862100ea272469180151356209c59a82891656357c0b6803d0b5e2dcc0348eb504960a6c0048d491652004462d839d00aa0b141d68ef10772213c3dd83911e821c9459984f71e5e05f404f80491b5e09140564009802a26ac4138b351652097c008839d07720a5c62d83f9109e2cac01e87bb07221c945998029111a088c5378031001218740618197038205c45f58b690a8a0a1c0ed85c50f222bec4bf84cb084a1d6c15b4031802a213c4d58b2b166a00441c8803d07f2209c01483d91652097c1ce8055058a0eb41dc89450e4a078459984c10c52077c0328197038205c40188e771982335c592862100ea2cac00a89ab104e2cd46af816d0b46365c06389c905122ca44eb8181007a376c2d78b7300d23ad4125884f00220e441fc8029111a29bc11183d902ee0a7412f8d7d18b63bc43dd8f41166613dc79780cd01ca067445588f302ce139c15d8daf131a398c38e864501a2150c3ee8145061a0b62018c83103662b9c572889904121abc2c68c270d6e206408b40299652017c00384e1032e18a200ac01516562cd401e894500220e741cd83910e4a2ccc62d8b29005204a4003804d14e221a4051803115ca2dd40da84fb0de6033a018cb2b00aa07840088725166a0e7401e8945002a2ca412f8c5b00520e6c094804d14e22ccc4348b99004a0e4400380a3009e23945368a6f00a233042d18d97018e352415889c900d23ad40bb8daf129a370414e80311982168c0638d49056227244a68dc11abe17f41258d650c8a00144f08cd900da398c4c5831f018100c67788b3508320154595894507223d041ce872503c22ccc27b8f2f00d23ad40528a470d5e2b2c76482bd05b2268c42b824f006212440e940d19cee16bc4f180c480d72ccc27b8f2f166a051403540cf852231ac0618544814b2cd41c88f41166613dc79780691d6a194c03982d91d92268a051c7bb1356209c2828125035a1a9434d88950266080c635404d96562cd40088391000e00f4599802504be33042d18d97018e352415889c9128a1eec7a0872503c226ac4138e7709ee3cbc0348eb502ee0c5c2098e630f3201343dd8505014e04dc34d86c8809b30540268daf188a0a643298d5f0bfa3b240218e0500da268c77882d880db253473b806d1cfa2dbc50e824880db253473b8645030231541258d8504e23592021c79f13ba008400d849b080d00a600a8b2904be316c66085a31b2e031c6a482b1139201545958b35007a25143dd8011073a0e4439281e11cee2ccc0348eb502ee2c9466b8621008629c45378a6d10d2357c03f80a300da00a4003880d1b5e02a4110829d04962dcc0278ef1006901b6595803d0f762cd44a2804314e221a45998011002a316c594825f14de29b403f80a31abe330466b8d491b2e2c9431080a506fa168c06382b113920e447a088271cee13dc79780691d6a376c14d8d230b5e3bc41258b73015a19fc19c801d1cfa27846d78857143a2b9415d82d91a8e34144f180cf1cc500d6592862119ae3d0473b8b3309ee3cbc0348eb51b2e2cac59a8cc1015a1ca400e8e7d13c2215c50e806d0576398c16c89e30069013e6e18b4f04360714015804f0a7a07d41d68472819f037c0ea40a396662cac0098329186501fe59287bb1356209c28282310c361a942f683050da6) (q (ReplayFast.packedGroup 6 0xe6c1ce800d15ca00745cc8031006a2c9c3dd8945165210cc132805d010216ec5cf85030e1a230c0b9801502ea254c1288401083200f4042824c807b350411981e303d6119c27d82b707e620c416982dd00a500d659a8009057e2ca4219868c80632cd4008839b073a00745cc800d15ca0e44392800916662cac0f082610b762e7c594899d11ae13ec0188b351652002421982bf0d1900c659389450102230c00fc0150cc900765958b3500220e440068b25135e16a459987251652008c00484330afe2b9415f801d164e1eec4a280810112100400f8ac7159600c4731898b03de0ecc2858b550842254c246861f0dfa19cc36780410e8100c6595800d0c7233042d18d97018e2c943108cd700ea27245998011166a0e441448dc102ee0e244ee801d164e25143dd8b29001202044d785a901120c0c7648d491abe3d0427b8f2f00d23ad46ed8c4301223bc425e89c505b200d44d181bf0cfd008e00382f0803f2cac59a8cc71cae239a00ecb35165200242198226801b2cd400883911e820e741cd872500120afc59984f71e5e01545958b2d1b5e078400f8b270f7625140188b9904c23bc459485030866020402e81bd1a8227d40118171118610040428beb002a026c027800d166a0e6c1ce8b99164e1eec15f801700b20ba2006ce63007a365c6d78cc1003e3524158894d0b46031c4e48b2b00aa2cb40f080110e4a2cd45998b27165200240408945057e00c4130839b073a2e6421980230f76230c00a804f1b8205dc1c489dd1a82017404284010832093412989f50a0605c45f58d5f0bfa07dc0348eb5009212f46b28645003a003459387bb008a011c34a8295163a1e542de8286801b2edc1f9800d075a03c46f08357033d012659a8031165a0784008839d07362ca46a080090866017404282bf080201540de809b16662cac5cc80231de20e447a084f71e5e01a475a807305b23b244d1403d9b2e33046a482b1129a168c06389c91b8205dc1c489dd00d23ad459a8cd9000a3b246b28e05097a0caa006cb35165210cc5cc81e1057e2edc1f983ad001a03c41ad8337033d00c66cb8daf1982007c6a482b1129a168c06389c900aa2cac59a8b27128a2cb40f0801107223d041ce872500120afc1878b3309ee3cbc5928cd7044a18842d4899300622ca46af843304be02041108ef1007a2cac3dd8b3316ce21cc466855d0c322a7437782f303322dc201ec03d1bb62dec0278ec90092398c00b81cd0cbe0ba2024ccc10b46365c06382b1139205dc1c4879b00d23ad459a84bd138a00d415e872905b20074109403d9982168c6cb80c7056227240bb894d13260e2431082210f362cac3dd80691d6a2cd42aa82c71b0a00d473181ef01be2d3c56282d501ed00d6175848b023d00c600f8b250b522cac59a8b27128a1eec596801107221c940048b33019a0364282861b091a26344bf8b2904be020400a89350d4a199c28086d30dae05c413d8a72803f00244848b28802b2c9c282894a80232cd400482bf12022ca2004cb3316562cd44138009165a2b945ba80110f76251400a872507220e6c1ce81b51652007c5cc826500622cd400a839d0736007c5cc8009165a2ccc1c88b2915ca1c940da801116562dd44d58055083a0abc11f85b509f61bcc0038531075a0bd40338c6b01860f6403e808b1a822da43ea81a30ffe299c1704031806200d427d86f3000e033a01acb29166a0e741cd83910e4a2b94729899d00ae078c071815d106229c40ca403196522b940da8b2b0f762dd44d580bd005229bc53680311ca616d437986dd000e31ac06183d9014613f42cb8a5f13ee2602018c505166a0b1402b88e507c21b644ab40299356209c6bc8d95065d008e012846b1339007e0048b2d002201545958b35002a33042d18d9702ee031c59f86391b5a2ccc1c88d5f001e25346e0829d16523d0473b84f71e5e01a475a8b25022616a46b2824b16e6008c6ed8c63005226ac59285a9033a2cac4a287bb003e0252014cef10159008e003880c803f2cd41ce82c5075a26ac59285a9033a0e445728725036a209c468821909c625aa00ac36f002a2cac00887bb00122cb45ba86391982168c6cb80c7167e36b44d588271cee2ccc0348eb502ee29c400f8bc91651007e7a08d791652357c0b886750ce609940078c4518d602644a68007065e37046ed81570ca60a74621824b00e601ac08d8c63003e0994136819103d21aea00fcd49000a17f466c80c506020bda00acb2b00221eec0048b2d16ea26ac4138b33164a16a4594819d17920dbc53880e71af220e45f9815d0e46038a008cb2b00122cb431c8ae51982168c6cb80c7167e36b473b8b3309ee3cbc0348eb502ee2cd45938d4b056225346e0829d00221c941c881b51e822ca401c8d6504962dcc00a82af004a13ec00380671a4e398c4f1813b1a0a051477882d8802b2cac5998009165a2c9c0088e770c7233042d18d97018e2cfc6d68d4b056225346e08b35072200e46b28b7300d23ad41258b2913ae357c7a08ae50e4a06d40bb829d135613dc7978b2519ae18842d48729033a341c08d8653027605141c187dd1de202b45dd80251bb603fc1604011966a2c9c20e8009165a26ac4138b33165637ec0088b291ce2099411f888d1c362f241618d79000e0bd40b880991ca6267c0c686ba80232cd4593841d1bf6) (ReplayFast.packedGroup 6 0x107c5998b27128a00045978bcb150626ac413806500fe37dc572857716d2248a03fc001165e063c00c8b29166600d45938b3500b6107c1418b0117923d0466085a31a920ac439a81391bb228947318463017a036c329855d01ba008c27b803f1d6a3cbc6af85fd15fe2bec5568d2313ba3b247788e050e3a1f7408a8045021e0b2c6368bbb134612f411b80e105c615d46b88a7912ba17dc254407989f62cb203bcb31007e2ca203ac97f029501b606e80db0a723622032c9cd139e20e46288b690aa100d60118b3500b6107c0c78b29166610cc15f8b27128a00045978aff17961eec01a8023166a016c20f8b29164e25143dd826900ca00544614065831e2ca4599883100022cbc580802304d2017459a803f08660afc5938dd900ca1a6c26483091de2005c731806d00d501960c7801916522ccc4188001165e2f2459a805b083e2c9c4a287bb150601940008dd9198235241588d97164e357c2fe80f50002376466085a31a920ac439a89c91a4603ec0c7801916522ccc0e18e6313ba2cbc5808bc91e8213dc7978d5f0bfa00fc7788ec9002500d65968ae516ea01dc2828035002a0e6426481330da62c2441280750bd901de5978b2d0dba2dd45728b35083e2ccc57f8afb17962c9c0c7883100ee1dfc547886d11b210e40574077966620c459786dd164e1bcc5ba8b35083e25143dd82831506066c05f883916d21f0c47380af158e1fdc0cc82910d9e0f0c5a1897f12e901d645781b280df33042d18d4905621cd409c846309ee357c2fe8b27155a348c4ee8e050e3a1f7408a8045021e0b2c6368bbb134612f411b80e10b7a2b14635854480db2b945ba81b3104a21b2035cd97198235246af85fd05622c9c07a8cc10b461cd407d89c91a461e6c00c8b2917923d0459984f71e5e3b240094017964e073400b406595ca2dd437986dd033620e405f88250e5628da02cc9cd05da20e2011cb2900022cbc5e5818f00322c944d78bc90046001c02c4023998235246af85fd16522c943108cd7038e168c1588735027200046ec8d23071226bc59a805b083e063c00c8b3309ee2cbc01f8eb51e5e10cc593894515fe2bec5e58b010f760c3c5e48f41000e008c6d78065009620c43cd806b0efe1e2434d8a8f0a0216f400b88e70c3e398c5638b9706ca3bc402a406b966a00045978b01164e1eec5e58019128a016c20f8b29031e2f2400380651d9233046a48d5f0bfa2c943108cd7038e168c1588735027237646918389135e008c025879b16663d0427b803f1d6a3cbc57f8afb03860a0c731806f097a07e44d183830fba0454022810f059631b47788bba80d32c944d78bc90045019606680d9024a1dfc29d405b831e2ca459a8433057e100200cc01900022cba00ccb370dd60064599405981b60c62024cb331e5e276c02440279e5e2ccc73b824b13462eec4f18d051da22ae40a380e9022a009c0224055858e361424582eb009b04ec0a2804c808f0e0c0234051966a0dbc20082c50a61013e1b18daf165a398c065894d053608e403989a30099011e3ee882b008d00c673180ef028a3b445dd83a50fba04540188044809b1c745dd80498fba011e63681150596043c022c1a5031e0dc201ec9a3177600f2020cd851a0a04ec0a2816a80273ad425e8daf166207e438e87dd022a069408782cb002631b201ec2c918da3d440748110806b14144ab403385de163a005c00b165100c608782cb1a562ae40c180d4804f043c27b82ca80433414077802102d100763dd8dbe802f005c17440139776268c0a2808d05d50036682815905d5002659b88c9003a004c004400b801a2ccc0058b37157a234459a801917be22fa00cc019166d00360058b2d001a2cca00ecb37119219b200dcd4915822c9c1258d851886008400d80331299006655e822c801b2cdc56f88d113960952004c6f10ced000659a8b2b000212d425c8b370a7e272c59940019656002400081f3166500065968b3500020afc0048b3715b62cac5998abd139600341308e370a7e2bf457c8b29086608ac02e81f710d2035c593874f0dea19ac288801900ee0c1423d4019965615742f582fd0ac900460048b371656376c468821e801b2c945958009166e2b6c59989cb157a2cb459a8001057e209c4dc88d10a7e16a457e8b290866097c115890110d22c9c658874f0cd6290403f81f08003002459b8adb16562ccc4e5800111a20952000c009166e2ccc4e58b2b157a13dc79788271cee2b6c0348eb51982168c6cb80c7166a2cb46d7800d00223d0446889ab002608b4012853f1c6e30346ed8afd15f22ca46af80010fde212c40a825f13ea003c73189c9129a08e414d8d2318aa00742388b9917423bc403c805b005e020c69b8c4313c604ec38e80c917760514682801905a23b244d1401d9666002459b8b2b157a08b40098c0d0fde398c73b80251bb633042d18d97018e2cb40088d5f001e27246918c55053636bc4a680691d6a08e459a89cb0a7e2be457e8f4109ee3cbc089897713c604ec15c8145070603247788bba802300345968009166e2ccc4e58b2b157a2b6c59a83c90796009471b8b2904be009c4fa400d965a2cac0048b3715b62ccc55e89cb104e003446889ab045a009471b86ef165207dc544836f0f8229c40538192801b2cd41fe8b2880132cac59a8b3300120afc00887250722)))) (q (q (ReplayFast.packedGroup 6 0x12e4f1801080372cbc59980171cc6009427b8f2f00463ad46608d491abe17f45948dd90b460ac439a8b270f76000c73b8b351b2e272414d8d2318aa012c02a80db017a03742ae8aab0ca62d3c6d7894d0036034403981451d923b4402380531e8101565998b2f164e1eec02a8b751bd61bcc07c80870d3a31ac038829080ab008c59a8b2900322cbc59980171cc6009427b8f2f198235246af85fd1bb23d0401f4053867e124c32e88a103c60eb417c40198cba018400c404b800639dc5978b33002e398c6ec8cc10b46352415887351b2e27246918c550536009427b8f2f164e2cd475a8d5f0bfa1eec1c88f410096036c05e80dd0aba2aac3298b4f1b5e253400d80d100e605140238ec91da1012e59a83911e821c945978b33002e398c01284f71e5e376459387bb007e2dd46f586f301f2021c635869d030d00fe0018e771982168c6a482b10e6a365c4e48d2318aa0a6c75a8b271b5e03d44a6809d13c6034409d81451d923b4400a8047150a023468440239982168c6a482b10e6a04e466b8b250c42024c0018dd91a460a745978b2900763ad46af85fd1cee2ccc012801700d2398c5968daf0096271425e89e30276007e6608d49040a398c59984f71e5e2c9c75a8d5f0bfa2ca46ec80031b2e034417d81450fd200545e48f4080330ee443740158706011c3ee8a85022a310402282a105ad000e0018001165d000e00a80030aba2cc449b8985117a14b45994015803200544848b28802b000c59a8b29086600ec02e805300062ca401d8b3508661eb42da8019003e12d40118015053e05bc70182691c461c4436e8060802b008c59a8019003e16d40018015096a2c9c0268b29000e00fa029cb2d15ca1b743a385770dfd00ee06e80bd01b616d40d481090075013605980bb1cdd007e00c801f12122ca200fc001003d00ee59289af1cc9007e00c8b2916662c9c4a280030b6a15743d680231792001c00f898d12fe00ec34e8a83105a13fc13e837914b606242f7895b12b209ec0a98141125100ee0018b270b6a005459480191792001c0118e6f017600fa00fc003164e16d400a855d004606e4055884b1cdd005646981848007000c00c8909165100466c28d050099000e59a8b2700062cc407e8b288007004409a8019164e2cd400884b50b6a008c0298eb5166633042d18d4905621cd409c8019166a004425a8dd9002e398c23184f7165210cc59389451de22e9425884ab15d61eb415f8f2f003e017413480550d3a100c1f7803b118610347a08015000620c402c869b0d3a2da42da89af104600d44e6830a80b3016441c8b75155a08dc691879b097a01cc38e87dd022a011408782cb18da2eec76489a280b33d04593869b0d3a2cd400c80111e5e005c7318ef1096a376457585b50046016405c828680b331444368b751d9201ba02ac019166a004425a87ad0b6a008c59186e90dce2ca44388109164e015405a807c80ab008c1434053965a2dd436e89fd16221a6c143403f8b6a014a01ac69d18a216f4436401f80322cd40088b2908662c9c4a28ba5057e2c9400f869d080600ec02c8b350b6a2c944d7869b0d3a2da441187ad007e2c943ba81090b7a00d4185886c807f21ec628819904de00fc057401f80322cd400884b500462c944d78b270b6a1eb44388b2302121f343e286e70dd200d400f89cd00f900fe37e83211061007e0118019166a12d459186e90dce1eb42da887102122c9c4a2801f14be296c01f80b500f900fe00c8b35096a008c5b48dd3121a208c4bf81990fb1007e00c8b35096a2c9c0118a83015e2da46e98199104500465938b35003e004401188bd0ca1007e59880fd165100460088b27128a2ca401f8b3300aa2cd400c83910e4a2ca402e8b270b6a1eb457286dd0102016c13285bb08f62e7c00f405b96522cd40118b7515ca00641c8872500ba10cc5938c8500c6388c131821d104a11ec5cf81b3002a20ba02acb2d002e398c0008054802f2c9c0e1869b002d015600c8b35057e2ca42198a57165200441348b33007e017459a8433164e25143d68023083e11ec1848015106201545728b7500c620940d9405596663764778802500d5014e14288cf00f900460118b2514fe015400c8b3516660e441ce8725164a2c9c2da80231652001c01a8011075a2e3414a8081015e066462885bd00021392008cb2700322cd459983911652001c01a85b500d210cc6af80251de20afc02d82d308022cd43928b27128a107c008805305be398a02dcb2700322ccc59485b500d2357c0128ef107ea398c0084055807e2ca2008c019166a2ccc27b83911e823cbc02a80111bb1015659286211a9233042d182b10e6a335c049813901520e244ee8daf165a3ad41be8b27061e012c02a8d97067100fe59a82bf11ed00d659289af0c3a16d45238a45106214ec29c85050f9a0c9a011c023003224245944023831e0004597807700022cbc599803500f22c9c0008b2f006a289473180dd017a036c594802300ba063c01f8eb5166a10cc57f8afb17962c046ec801904d22f24003805b0efe1e2434d869d06122da40b889ab00da1e0c66085a31a920ac439a813908c6357c2fe8b2901b603742db8cd9038e348c4ee8019164e1eec778882713562f247a08b3309ee3cbc1878daf046e01544e1836515aa35cc5cb86ab00e9016e01a8b3500b6) (ReplayFast.packedGroup 6 0x2cd44eb841d135639dc7248021002e2ca40068b2f000a01a41348b35083a39247a08021166613ec5ba8dd91982357c191800f1b2e27246918003053613dc79789d71356209c73b8b7700361bcc75a8cd918d6015403e88e30e4a02c440a8d7d047a398c2db8ef1143a3154312831d0021005e6a585fd06362dcc0098015909e31ac08181e680273d0459984f71e5e2cd420e88271cee22346fd87251de20f5c1a5823d1cc63ad4693804a801b365c5978b29166613dc79787ad1bb2001459a841d000626ac413800d016e0a5c4698557030a0c4c374857b056e008459280510032238c18b8413014e213c738810d0a6205e401b807b020100366ec8cc11abe0c8c0078d971392348c0018e77000a2ca44eb80171a9617f418d8b730536003445e8eb5049600ac0018dd91982357c191800f1392348c0028b2913ae0c6c45e8eb504960a6c5978b3309ee3cbc59a841d1356209c72480211e82004c5948269117a3ad4797800514e217446be8ef105a201cc38e801f1d92268a009c4131cc63bc47648012801b37646608d5f0646003c6cb89c91a46000c73b80051652275c00b8d4b0bfa0c6c5b98daf00720a6c5978b3309ee3cbc59a841d1356209c7248021002a3d0400c8c7d0826311441c8e63197a0a644f18eb5109204ec006814507061f7408a8045021e0b2c6368ef1177500566ec8cc11abe0c8c0078d971392348c0018e77000a2ca44eb80171a9617f418d8b73164a188466b81ed055a0a6c683813b165e247401d8b3309ee3cbc59a841d1356209c72480211e8200b46608d5f0646003c6cb89c91a46000c73b80051652275c2fe831b16e60a6c09d8daf00722ccc27b8f2f13560ccc42781db07ae0d2c4c68e631d6a0ae412b8014805b104c6228e63197a095c75a82a9002900ae45e8eb516523cbc6ec8d5f000639dc6608b2519ae18840f68d07023604ec0a28383003f2ccc27b8f2f166a001420e8e491e821f7408a8045021e0b2c6368ef1177500560a287e90029005e5978b2916661eb40028b35083a000c4d58827128a39240108017016e0a5c4698557030a0c4c374857b012e014438280a1164a2b2c53888e304d20c5c053884f1ce204344188bb502e232843d98033040d005e0028b29166a10747248f41165e00844a28d97166613dc79787ad1bb233046af800f000626ac4138017117a233c75a807d10da1b9c4e7885d009a196c05f817112ba259c131802f14963bc447981cf0ca63844764804e802f00145948b35083a39247a08b2f0042365c6608d5f001e37640018b3309ee3cbc3d689ab104e005c00c888d062e31f420b8413188a20e47378c5110da32f432d895f1d6a3bc447986531d92013a00bcb291bb233046af8323001e365c4e48d2300060a6c59984f7165e00144d58827007605b400f8cc11abe0c8c0078d971392348c001829b166613dc199884f1de20f5c1a58e631d6a005a00fc413188a398c65e8eb51de2005a00ccb2904d2001459a841d1c923d046608d5f001e000c53883330ba235f44278ef107ae0b441a58eb51d92013a002c0050b6a0004597400580022cbc0028135165e007c75a8005031e2c9c5948b2f128a0074425884d1cde31444698b750aa22cb400c8b29166a10bc0b78493174a063c59787bb109e212c4268c511cde22ec2ab83130b7a0fbc01580a1164a015c6f386c7040e118414082168033000c73b8005165e2cd411d8e631bb233042d18d49056208346918c55164e1cd409c84631abe17f40218b3309ee3cbc7788aeb031e2ca47a080071d9207e438e8019109621346288e6f0b7a2c9411b89e3013a0044016803c803f2cdc0128b32803b063c59789ab104604ac00c88cf10da04240754019831e2cbc4d588230256030c08e40179cee31546d78f2f1b2e03d44a680d113c602740a2813b00220e0c5dd80491a4d00165938b2f004600142b1812316662b341358c5103f9001659389451d6a2ca46ec8b2f1982168c6a482b10e6a04e400189ab104e2ccc7978005165a36b459f8ae516ea1b743798d2318d60a7400b801d121e2b2c3e581090f8601f411188cf1d39005e6cb80031cee2cbc00b8e6318aa18e46608d4916523764158894d1886278c00c8bc9003d008e59b8025166500865e48006803f2dd459386f318d626ac4138b35000e238c1b7401b96ea2cbc3798c6b0f7637ac07c80870d3a00d41488b691072205200cc02509ee2cd43928391047a3d046938ef1008100160118d490006376466085a305621cd409c8b2f1666005c7318463003633640b1802509ee3cbc75a8d5f0bfa2ca459387bb1cee2cd46cb89c90566348c2d7823918aa278c09d800501b602f415280dd0aba2aac2db8653169e36bc010808f028a1fa40238f410722014a002c01b1652008c1348b2f1666005c0128b27166a00140018e77165e2ccc00b8e631bb233046a48d5f0bfa2c9c00d8cd91b2e0acc2d789e30b460ac439a89c91a46315409c846302c6009427b8f2f166a3ad439283911e8200fc11e8d271de20042002c0050de6015402f83ef000d00160018e771cc6376466085a31a920ac439a8d971392348c62a8eb51abe17f45938cd9056608e409c846302c616bc4f1813b166613dc7978b35165236bc00280d1003e08bc0a2863719ca1fa400a80191e8101565ba8c6b1356209c59a88e306dd)) (q (ReplayFast.packedGroup 5 0xeac75a8ef1096212ac575841d1b5e253411c8007109e212c42680f31cde3d046a585fd007203844f1813b040205145dd83a50fba0454022810f059631b47974007801a063c00189ab166a0eac75a8ad91cc633046af8323001e365c4e484b51bb236bc4a68239000e39dc6918c55053613dc0028b2913ae3bc425884ab15d600746a585fd007203844f1813b040205145dd83a50026003459a84b51bb2000c0c789ab07563ad46608d5f001e001459489d7003a352c2fe80e11cee2b6473189e31de202ac4bf898d1046233c27b8b2f0f5a2bac20e8827123a00540028b351652107400189ab104e0a540738a6d0206150c1618c63002e3d046e3810b0d8d005e7648030802b0a1c5ec883918a20a8c0ad86c51016181c4468223020609ec1dc806114e5004e1238273036e053408a8045021e0b2c0a38f2e8023003459a84b5165e1b74594818f103e04243e584fb0f4e000c73b89ab15b2398c6ec8cc11abe0c8c0078d971392348c62a829b000a275c1d58eb51de22bac413801d0156088c6a5898d12fe1e742fe8b4306363cbc56389e3049620ec09d8d271d921c740134007801a2cd425a8b2f164a06ec001800d166a12d45978b25123a2ca401d84f7000a1eb40c7841d104e0044427884b109a31ac08180f317b220e46288299000e056c405831717d234bc55388af02621232008c0031cee26ac006818f166a2b6473184b51bb233046af8323001e365c4e48d2318aa2c9446580051652275c0b680e113c60a6c1d58eb50c42335c1448239027612c42558daf022608040a28ef117760e94575801d1a96095c0db814d022a011408782cb028e3cba006c01b001a00045978025166500360008b2900222ccc27b8013117a3ad44678cc11abe049c191800d167e000c6ec8d23053a2cb45ba86391b5a2cbc3d6800f000a2cd459489d7083a26ac73b80171c92352c7a085fd19f6310c5b9824b0032005459a401987b2006406d80bd01ba157441a8ef10ca616dc13f8cd900e61cdc6838ec90061004e00189ab000a2cbc6ec800d165a36b431c8b751982357c1918b3f1a46049c14e8b2900422ccc6608d5f001e2ca473b8d97129a310c5b98b35083a392427d8015166a107472480128037008c0008b2e80230084597400d802222f475a88cf165e2ca4599800d09f62dd46ec8cc11abe0c8c0078d971392348c001829b000a2cd44eb841d1cee392401080171a9617f418d8b73002a00667a08b3309ee3cbc59a841d1356209c73b888d1bf61c94778823d00ce349c731804a802f1bcc03e4011965e2ca4599800d09f62dd46ec8cc11abe0c8c0078d971392348c001829b000a) (q (ReplayFast.packedGroup 3 0x140018b32800b2cdc29f89cb1665000e594800d166a12d4597818f000e2cb440f810900062dd45d280051356209c0078b35000e2cb4002841d0206213c008400f911a0b344138c7d005220e460a400789ee33046af800f000a2cd4594800d031e000c4d583ab1d6a2b6425a8b2f0f5a3bc46ec8ba515d610744138d97000e02dc4698b750dd22e0c0d385cf0d8a213c538842f0212029c18b854710ae3cbc7a08ec9009d001e0028b351652003425a818f083a209c003881f0022213c08180f30e59001e0018e77135600340c78b3515b2398c25a8dd91982357c191800f1b2e27246918c55053613dc0028b2913ae) (ReplayFast.packedGroup 2 0x1656002c00185b500022cba001c0031662001459b8009160200045974005966600140008b2e800b000c59888bd130a26ac48681db00062cc42b187ad159a09e43348985117a0d1c00282670e11001659380ed0d19000e00185b500022cba001c00d031e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008808000000040002000000000000010044020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008808000000040002000000000000010044020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008808000000040002000000000000010044020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 86, 90, 100, 157, 174, 207, 215, 219, 231, 234] 0x48008808000000040002000000000000010044020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
