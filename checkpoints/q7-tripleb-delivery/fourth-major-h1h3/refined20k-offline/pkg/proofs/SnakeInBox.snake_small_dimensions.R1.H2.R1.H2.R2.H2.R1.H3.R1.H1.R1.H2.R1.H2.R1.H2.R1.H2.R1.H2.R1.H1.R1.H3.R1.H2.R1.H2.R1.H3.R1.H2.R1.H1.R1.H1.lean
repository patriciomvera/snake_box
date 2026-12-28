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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcd61628334870b248c0ac892887072afc55341ed83d607840f481ed165a06b45728735000219d40d74381904a248a11bc237170e08ca1bec92b17d224a21bbc3770fcd0dee5388379837a2ca21bbc75706eb1d541b7437391222f9c44a4371966e2ab45fc8aa886df228444d81c486db2cbc25a81e9045d0dae249846c86b712545758b2c86af2bfc1a5433792660cda1a5c98312f62d0a19bc93703890cd616181ac811f023c3844333965a124c04f8204865f0e7c5998acd06510cae08e811f03690ca64018a4514010c8645f88c3035d0c7e598890902ba243218ec4870e110c5e1928323035909ee45e827a85ff0c1c18681b485f73f247ec425384a6389a17ac2531c490bbe1298e2285db094c71042dd84a6387a082c1051a750b660828d3885af041469b42d5820a34d2169c1051a6508a61148d2c858f08a469542b9845234a215bc2291a4d0ad61148d24847708ec68742b384763432158c23b1a150abe11d8d08855b08ec68342ab84e2329a154c27119490a9e1388ca2854b09c465042a384a2321212bc25718e90a5e12b8c7284b30964633427584b23192126cc5704ea0934624429584ea3112148cb1d0ad10a3e5908524851b2c74289428990122cca143c96f17de25ca13ec8d104f726ac4b642798c5218ac5a14277966620045228a0284e72004522883e84b707742ad88cb0a9d095608a8b2484a7386c0008e1c849f06e45944241811a021a11dcd0303de3412114cd211a4605c659481710cee2cb2112cd1116f6344a082cd2f03e634c2080ccd702023362005c00b19d2335c66c8225001609b41388ce9020a325c6538cb9001633ac6678cc2844b32ac5b98cac820b336466b8c8d16d2323a005c277020a09c4654826d1936096c645825718f608ec1148241049e094c112800b1fae3f54605400b80163062112c225184d094e1298c30849f093c61f42418482313a114c22918bd08ee12a8c6c820b09c4136825104ae096465e8cbf195632b46538c97193232346478c8718ea319c082824d0476311c6248c43186e02b461a410598ae3144629810504e509de6698cc284eb09d461981d7186909d611d8c3684e717ec5924271993a07c464f426d84a2096c644425184da09c4128824d0476316462d8c53188e31246218c37015630d2138c25918d109b612b8c7684b7096c12c825518d5096e12b8c7884b331840018c6284af31bc0ee8c7084ab08a41288c5c845309041148c4c8483093c1208c3c849f094c1278c2e84a7094c12a8fd51fa6302212ac00b182d094e1128c2484a308a41268c4a845309041148c3a8483093c1208c2c849f093c1288fd31fa2301a128c00b1829093e1128c22849b08a411d8c38845309041148c2a848309041268fd11f9e3012126c00b182509061128c20847708a4614823b04823f347e58c008483002c607423b844a3072114c22904763f3c7e68c028477002c6084229983e089658f8c1a80172c6c606400980122eb4005422180122eac005421f80122ea4005420f80122e9c00541f580122e74005400780122e340054005800a2d4c00341f3800a2d4400341f1800a2d3c0034003800a2d34003400180022d2c00141ef80022d2400141dd80022d1c00141d780022d1400141c596422c7459f41b5963e2c6c59e41af963a2c8459d41ad96362c7c59c41ab80162c6400441a39626002a0cecb0f0015064e586800a83172c2c005418995ea002a0c3caf100150616541800a83072a04005418194f6002a0bfca77001505f64e4800a82f7271400541799386002a0bbc9c1001505d641e800682e720ec00341619072001a0afc837000d057641a800682b720cc0034159905e001a0abc82d000d0556415800682a71fa400141518fca002a0a7c7e3001505363ef800a82971a5c00341498d2a001a0a1c693000d05063488006827f1a3c003413d8d12001a09dc687000d04e63428006825f194c001412d8ca2000a095c59f000d04a62ce8006824f166c00341098b32001a083c597000d03fe2ca800681f7164c00340ed8b22001a075c58f000d039e2c6800681cb153400140e18a96000a06ec5470005036e2a1800681af150400340d58a7e001a069c53d000d033629d8006817b14e400340bb8a6e001a05cc535000d02de2998006816b14c400340b389e6000a058c4f1000502be2778002815b13ac00140ab89d2000a054c00709ce0012053c00709ca0012052c00709c60012051c00709c2001204cc00709be001204bc00709ba001204ac00309b60002045c00309ae0002042c00309aa0002041c00309a60002040c00309a2000203fc009099e002a03ec009099a002a03dc0090996002a03cc0090992002a03bc4c5001101d625f800880e31284004406f893e0022036c43f001101ae1be800880d30ad4002406785660012032c2b10009018e0c3800480c30604002404f82f60012026c13b0001012e09c8000809302f40024047816e0012022c0b5000900fe0588004807302bc002403781560012016c071000900ae0378004805301ac002402780ce0012012c0650009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3dc591402f83ae00ba0dfc1bf16510aee00282ba837706ec59441a7834e2c9a039c00300e506a60d48b26880b101459a43ff87fe2cd2201c403166910062008b348a6307bc32c420984122cb2105c20b1659081e1038b2c841b08345964407880e2cd2296ca031665149e5028b328a4b1b1459345238d7e2c9a289c6c7164d14463608b268a1f281c599450d84422c42285caa9166d141e5568b368013002458b4505954a2cda280c7a1165d13fe3848b2a89f727f459944f9955e2cda27bcaab166d13d65538b368227044c592411182222c92237c46f166d08d611a8b2e846f08dc59744f38c222c92278c1dd0a9d13be30a8b2489db182c59244eb8c262c92274c60d164913663d18b2e87bb183c59243db8f3a2cba158c799165d0a9e1ed83dd1681096615882a719ee33e46778ced19862c8c0928b2519ae337466382591956171c65642a7854e335c26c8b231986331c12c8cab018e32b2273c2610471139676e841b1dbd06960d28b2685930b2416581ac89c72ca40b4824e89c325b45f6897289832cd42028403160a130226fcb2902ca071c0e144dd936a210c44a4117822e2c9225ec4bd18a90a9e1538ce0894f129c7ce44db894e3e6a26cc2a719c5128e2518c80837b06f464844d7807a00b417244d59656158459587470e190c3e745830f1d19134e6e1874b1b89134676e89391dbd0196171806505c9133e00281b4899b38041318dfe899737446e98dc31b8a36dc5c48dae89933a2c4518e8c898f1cd459644c5964603c45b580ee8983213c4b642eb85d62d5c173405f80be148c59244bf966a0e54204c42f06d507060e08b2887fb098c3e48b29164a10dc02e824e86d710145ca83fc855324d44988b4285470dac59b426f964603e45ab80f484cf10cc204426384c6099c1378b2884cf1f3c5924263965e098c1338b2d0fa62c92138cb2f047e0f9a118cb2f047e08c4136c1eb03d206b2128c57f0c1508ee1a88939166108a60eb84f8844b2cac3888bd10e190416331870882032cb433987450e7103f646588c7035d03664b88bf312d9002e11284bf020a08a412b8d1f04760aa4151800b04a209b41388cff19da34046558cc301fa32ac6768c7d01b22c8a07ecc85193204046568cab19de33b46468c8f01fa17cc5924101994e32546528cbb199e040467242a3854632d46618cca8553330c1548ccf19ce002c68044bf9a7a351a112cd5b1ab212fc6a482251a9512fe12b8d1b058e0b64159cd3d1a89095e15984bf054e339c12b82a919a112fe67e82a719c2335c66c8cfb19de2ddc67642a784ae332c6614259849a32c212bc24d054632da126c2a7097e130412b8259097a0932260c4a3190512fe0de8c92897b12f45928c510a46314a25ecc5100be314a25dce0d000e383a259ce47000a3922257ce55109e395a256cf0d13623c2a254c4a916663db45318f6e89532c9c7b684291edd129e5998f9908b23e5a252cfb904423eea155cfc100123f0a154c2a319760aac0de826d192d0a8e15484a509460a8a252c1bd1929128e63e8b2b18fe0e2459144a19c7220a471d4205840a2cb224fc39f035e212c4b6449d96562af424dc66b0e11126659481cb00a60de20decc8d0142323a0dcce851d323a6c7458e8d1cfe2e6473b404f965206e402781bc892f07140f881b4891b1d1c3a2836e8917229424344898e1e2caa243c8ab03891216599817302b62802241c17101421ccc102447f965604f409c870a88f72ccc5018be5140911e62388757074911ce3838b2a88e31d6c3af836e88d30c6c18881b488cb370c6e287631655118e22c8b3288bf11cc59b445d8d862c9a22ccacf1655115e206841916811156413892c88a70104593405f80be2ca2227c0c9019606b2225c39d073606b2222cb31121a2f9448740eb964a183c075860a88872424598444193fe2cca0bac92d02ea248a21fcf5114923d4a21ec975179625da21dcb35080a2e5c1ff4439965e099411b4435934e26cc5a14425960223742e4896c843b370c10e8dc488473acc4758eb488431b5436d8b42873f23741cf441b9292250c0e2441796520dec21a841596fa06fa209c753168510466bb8d8c881726d44bc43f7925a2efc493411982322c921f7cb35072210b41ef43ed92222cc21f5cb35072210bc1ef43e9925a2f0449543e784622cba1f2cb2903862dfc1bc43e3946e2f9c51d413f827e2c9a1f0c6610cb10f7e1fe8b3481cf039c07f8610841f3e041078f8287b32e0c118417581f605d2193c32707af210c4ba43d59ea23d4c52a8a570389046e592826902350f4e08d8b2487a326bc1be4115964a2d9c08a40a18142160459243c99d5e3b121e2cf1703ea3c621dfcfa3077d0f0e5cd847487831cfc59643b387663eb21dfc3b31f550ef65218a4116850eee1dd8b26827f050c09f86be87630ec459343bb8292050435f43b98cce07121dbcb2908660de21dac94516850ece7d3821f1f510ec609c813b0d7d0ebe37d86f9035d0eb63ce8bdf0f450eae4d5892a87532cbc0f0822e8387070c59443a7936a25c21d2c89d113e2d0a1d1c129038905d60ba81c4842b370c10a8dc48743223c5f5888c846708cc597422f845e2cba1cfc8db035d0e3e10f84a8814302842c18b2c871b11c459b438b838a0dbc40d88948713024c2b38b30870f2ca40b7842f049d) (ReplayFast.packedGroup 6 0x1d8432744878eb21d843b1875d090e2d0a327c8af0389193653884331119158e3ff85628c972ccc2938613017a03542914649883a0104171464784122df410546458ce61562320c1c7092d17c659380650c02069a081c0a1020613b209bc36f0ea217c209ac137026a2d0231fc2b117aa150231ecb3316860ef452d852c8c771f143e683bc8c7303ac1ee80d70c2518de1f58b288c6b1a7434d81ae8c67140c114462b82d60dfa314c0ed024e13ca310c69b07c1187e0e2836f103a225a0afc52702be110230ec97d13120ef2148c6690aa1024e59880930521186e4e689cf035d18663fd85448c2b15cc3a383c187822f4c2a6460f939a183a015c029005603da309ca45148e0712049c09316451846131825f0a811056594841506f1183e3fe85628c1b14fc3d281e10f922cb2305c1e703ca06b2304c7c50f4e1502301c23f04961502300c1c7039606d22fec25f047e08e222cc459166517ee01a802e8bf316ec278436386c6265459845f393a627540d745f1874a1d341b745ef93a617b6410854486bf261c1af8b308bd73ccc7a342ed9e4e3c0c17645e99dc23bca2f3c4a11da5179675c8ed28bc73ae476645e19d223a9a14bc2971cf5177e7338e7a8977399c74044af897612ba2eecdc91bbd165e6e48de48b2b12f46d945939b3a36ca2c8cd9d1b710b4e1698d8c83bf077c6b4458f9a9e35a22c6c1df1ac5162e6a78d62899b12cc2cb8ee2896712842ca8ece894312842c98eba89430b742c88ea885bb0adc2668e92856f0a5c2598e7c852f128414b82b705ba38c2250c4a11cd10a5e2c482970b1e37da2c4c5870b1a37822c3c5850b16372a2c2c4bd0b1236d225ec4bd0b0e367a25ec2d30b0a363a169c2ad097a35e2156c1df05a63592120c1dd00260c5c12041df856a0ab46a8408783ba032404681df010d125e18d88a911660c4424b45198fb21462297c9bf0a5d145e53985168bb729cc409456b95da19fa294caed0ad512a65848954894f2c2432344a5961214a213acb09117509361268cdd04ea12a467a42b5849a0ad42528cde841f083c25345998b32129a2eccf4f1ebd175e7a78f5c8bab3d347ae45d39e5a3cfa2e8cf2d1e79173e77d82f48b8b3b6c77745b99db23bba2dbcedb1dd916d676c8eec8b673abc76345b19d623b122d7ce871d3916b67448e9c8b573a2474f45a985ae39ca129cdeb04a5169e6f682528b4b37046ea45a39b7e37522d0cdc11bad167e6ca8da88017002c6c2459d8016360a126c59d049a32ca2ceccaf19910aae7d882aa85b33ebc15542c79f623ed2159cfaf1f69095e12b8d6c852b095c6b5400b84ae002c6b74259852a354a12bc59d05660b64163825904ae34722cec2951aad166e14a8d5485573ecc15543b39f4a0eca253cf93094d136e7c784da841f3dac10745999ed2083a251cf67094512b67b284a285eb3c2417a42ef9e0e0bba1e2cf05078a12b478843c5878a3c722cbcecb0b2b3adc2c9cea50b233a3c266ce790967128473242d79c6e0b5a16ace3505a90ae671982b8895f38bc15b44a185ba12bc2598e2d094238f2259c4b31c9512be2578e5884a737f412942af9bf60aba152cdf9054912ee6fa829685bb163c16e84bb1be6133470144bb897638422c7cddd0b1b371c2c5cdb10b13366c2c3cd8b0b0b35d425ecd6105a70ab46a642b599e609d2156c4a9097a0b4c15a8d1519e20ab225ecd3d1a7d12a666d84a5995e33120decc4303790bee62081bc85570bec15584a51f7d0aae1558fc685f70bec25484a51f7912a61558fc4841f083c7bf84a91ee9083e1078f888947128c7be84a91ee5128e1078f8685eb0bd42568f1485eb0f1479042ef85de12b478942ef878a3c7a176c2ed095a3c3a176c3c51e350b5e16b82ed09423912176c4b31ca50b5e2578e6085ab0b5416b84a11c850b5e2598e5085ab12bc72f42b985720b542508e4085ab12cc72742b9895e397215bc2b70572128471f42b98966393215bc4af1cb5094e12982b7099a382a15bc4bb1c310abe17a82af099a3822157c4bb1c2d0a9617782a5099a381a152c4bb1c290a5e1768297099a381214bc4bb1c250a5614a82d704b2346415c42959a7a350a13ac27505aa0adc1578d1684eb34f46a041bd854a06f4251829704ea0a5425e45838cde2caa2c0c043164515a64e88b328acf3ddc5388f788acb3c0477f85651dfe0d7c7804565930e2cc21bbc0070f4e0dda24ac49508a905160f781690289158e000884b10461fca1b3c35d16620d9c45e890c8abf0774060809f010d0f860f783e08abb098c3ea4273800a09ca1b5c36b1669096e2e486e904b50466595871117761c3a08ac1150231039e0738b24875b0eb459740bf83e202fa23ac475166d11b62368b3688ef11dc59b45598e7a2cb22abc739165915563868b2a8aa31c2c595454f8e222caa2a6c73b1659152e39b8b2c8a93001c3f345478d922c9a19ec33d1661151600087f28a872804599421f843e2bda261c005107d088611084c281eb03d459145418f3e2cba29fc79b165d14f64878b308a77242c598453982e22c8433c427f800209fa29bc90d16610dfe0f7814486770cec598433f867e2cc21a0c34116610d161a28b3083eb07d41bf434386862cc229ac1f30d3114ce0ee808681df03bc59140f981f22c8a078c0f1164503ce0798b2281ef))) (q (q (ReplayFast.packedGroup 6 0x13b2092c125164503d607a8b2290172f5c2394809965a36b426987eb9b6e373215acb2319860ad2344c78f0d1108764da8b24842b087410a8b40817f0cac05f430986121faa403c8cf11a606ba15ec8d30afa13c214fc323050a0af414f47ff801a0b1401a87f48ff3170c3fc44cb9ba6132c6d68db6846b08d45b6822e8ff323444d784e08feb06b4227802e8fe7370c3b08dc485cf2c9c11f81a685cb0b9c5c782e48183030406181ac89af019426b81b48fe33ba47ac8ef71e920bbc3f7c78f1e711fb6219824e8a1b1ebc52e850c8fd7103422b87a906b20da40fa47e9971e0d02089c5cb0b9206ba088c11116d6044a3f3c0a112451f9659785cb0fa91f8e3d584fe8fc326ac49147df95be2ac23eec84b0f391f6e598834516c60cfa3ecc8f90a851f5604280810faa2cba263c7c9098d1f4e3e98b3287130e2459147d58f5618d429f47b98f722ca23e9c543179e143a3e8c6f515ba2ac2034c06700d20baa3e7c8250a89127e13e89ab109a127a104cb2d041a2d9c10446ad965206fc5ae81c08b9b173435680f48f971b9432b47c786ba19223e0c2890ffa0cf23dfc8470c3100ee591803b06ba03da3ddc9ab08a9127624e8b2a8f73014c3dbc269049d1ed62e18b248f67272c56d8ab08d5b170c3568b228f63171c0d446e58f561ec40d3449d8dd612720b1c16306fd171e2c18b32818f031c2e38b248cdb39dc74a8e970992398c2ef45bd8b7a19b20f1c6e503c62cb23d6c1a500c2069a3d4c12102462d023d1cb27166619ac53185108f43298c15f8400856b093415a870319ad18ce2df869d0a4218ca3cfc2e1172a0ba23cec9b50b8625b2341c1f30389173e2808bcb09b1159e59985671e96176439e868284b30bec6af8b29164e352c35f82591ace35ea2c0c5670d0515962b285ce85db16042b282ec878b15941e2459b85f6166a257c693095d0ae634982b88b0f0bec0de85871bc90b5634982d48b531a4c2d4429585f60a523cdc2fb04b1077e0de82fb03bd095e17d8256894306f434982fb09423b3215bc2fb0d2606f415b4297837a0bec34982968b2b0bec0de85948b0b0bec0de8584896706f434982fb09650b760de82fb0d260b74753458d837a0bec2c6458985f606f42c44799837a0bec2c38dde85a70bec0de82d2855b0bec0de82ac856b0bec0de82b4849b0bec0de824c897b0bec0de84bd1b71167e005859e8bcf0bec34981bd0bcd16662b38598841f159c10744a38ace128a256c5670959174e2c085d28ba316042e842ef8aca0bba17ac5651dfa0bd23c9c5811e511e3e2c08f2a82db05b41bf478b82de08323bbc4cb1b2e36823b0c7610eba07123bac1c50c26207451c476b94e20f7a07ac0f716aa03d23b4c42f02d6093a22ecb270a8e2f3c22e47679d16125c7464765966a10cc1ef430d861a00ec174438987122caa3afcb370dea2b7c2824753965615843af84728ea3184c4e583e28e9b272c30985268b3b17cc2ce81ae8e7f2cbc12f82348e7b10fc7ac473b837a0bec6af82d286170d7c4ba430986120c2c5a04739935625e228dc51b09fa08a239bcb35083a100a39ac16f03811ca66b886bf0daa2c9a391c3b30e3b136c1df87068e23152c5eb84c68e1f0f8c41383bd14de28ca372c6e5165515ce3a385730aad1c363d58b2a8b3b2ccc55d80518ffa1102005c2fb0b3a1c346ae870b00a2002a386c29500151c2e35f8d488b033c8c2b48f2485f7344459985831a2506f60de858105f51c1e7db82aa80a3096412b403180a200c4017415582ba05544954439965e031421c470399de0494676470180ae26d459246ff8b7a17040d7415782c2055c49246778cee2cb202cc0590dfb00cc01740d58172035427446fb86be25d2056c0ad015613b237cc4f3016e13b237bc16102b614ea148cb2b0e8a0a42377cb2b0e8a19a424446259666147c29081c5035e198c242429f853e09fa311c6250c462d0a36bc57f0e811a5604f80868137026c34a46d3965e097c117468d92461a3449680fb03891b362bf89228d9335c40ed8d728d8f357c2c546c596561ed43a181188aab2cac2a88bcd0aa90936661824c8d87024430046a3847e1a8c59546c19ae21b446b946bf9ae2073c6b946b7964e199436885128d67028426346b185660b62357cd991b411ab608f8b248a6f04ac08385368d57153409e84c6817f027405f41bb80a606ea354c92d01f6248a353cdc30eba3712121c243047a2d02079c32b01e5196e32d85308d3f1d0c34f46a58cd2291c27d4645965a1d1432246a38cd62c9a350ccef19da04c409981b482830504244469f8e922d0a34ccec10d2f3b547744695811214ca349ce29051238aa348cb2f04ca08ba150c2a104fd1a3e05e80b509d11a3640d892d02c2225a345c81b112d033628880cd0a251a2679c86879e923d62342c23b03691a0e2cc84ad0766136c15983bf05b110e6597823f08711a063a381c48cff36846db467d8db2148a33dcb35085e0f7a1d1cb250afe24a41c283a309e50d461a8892a8cf3158448946778e8e15dc2a6466f89de2efc1ee46598cb22cd2336c57b09e1196621983de82e707140b9815b09f5195e27f81070911195645888ad1685194e599841d164e19ac53185268c2b1854596465183f207ec127464f8f5618d43d2429394e21002144c28905262cc2243c4870eba) (ReplayFast.packedGroup 6 0x17864ac85e08b0f23b44a985868b6725642d943c992b20f220efc8ed03bd12864ac88ed12a6232c250429791da254c14b459591da254c2ca458591da254c2c244b392b2254c47688cb09651636476858c8b1323b44a985888f3323b44a9879885a723b44a982d2855b23b4156424d91da0932208c953082112f64a988ed0979167e4a9859e8017254c0058d951b55179e4ac895311da232c2f343b392b60eca1dfc95b077d264e4ac8eaa9323254c6c9498f92a636424c6c9591d59262e4dc89858a42223223cc82714790dd623c837507491a0659b8477170a11ba16ec7450d01052e09e814b14710ade4a9895911da0adc2f0895d05b91c8e4ad820f0e4525fe4ad8f2f0bca3bac41e87ef11061c1a4bcc04101dd001e0038b4092d7164c2cbc5970549259602f824e92c715e44a1495d902a39da4adcf9f15ce3e824accea111aa3a8a4abcdbd099505060a5814092ab1d2c10d8b2c92a7361c0f18d88929f2cd420e83fe8eef2cb46d78dbb0eed25363f78f489287212c42681ae927b2ccc522850e927317742574933966629143e949319b86085c6e246d3964602441ae80f484c3098411f80c5096a08e225cc1e317be2cbc25c86d2925323b45928cd90e060ab2493c92717ea2492490c41f0801247e0d788070a890ad615a88ed995632b406345bf9b4636dc47641e383c616fc597491d8f463a0a48dcddb0f22376248cc6e70dd206ba489cb35096a24321f6cb3113020fb2488c57f125d243e4b2896b09d9243620e8400921728e45f48a3a92133a2c2348e8c920f0a946e68de292073a2c3418e8c868b018c0da4047867a011c1a242a591960a92257c8cb095d0abe46582ae8b4f232c2d342539196094a15bc8cb056d0a5e465829685bb232c16e40f396461eb4079490186ba2cc22eccf4105ae3d242b385d91e6a1604798843f1eb11b0e1a2834105161b0a464c47d0902228a110c48104411f7e59784b50da51a2659a83910805080646887de83fb08040fe824e8b6339ac74281b90b563ab42d88ec10b6a3b544188ee90baa20f4344858087072cdc464838291fb2cdc58088d10a091abe6e884cb09a61aba1adc35b092628d247bc761165523ce20f847a8e7f2cd420e83fe8da72cbc39f8b6d0da51b666b886d91ae523c63538b2a91df3a2c4598e8c91db373c6cb859291cf107c27d482d819a20b428948e394662fec51a48e19302210c21e48df95761eca46ec5471766144a378cb2b0ab61bc427f48db86be2604324449f9602020c04085cb093d21ee19b887b0aee0df246cc57b09d9235e58083af0f65233658087d08ff32c043fc43d793560f5a465cdf1049637ba12bc2571abe359a463cb330cd62014462c4fb11772fec22048b98c4e18b40e248b58afe1be214dc29b04fd22be591835d00821312455c0c100191bb6599854317c6149a2dfc6ed165516ee2dd85bf035d228e0e681c916811aee4918bf112491ae635c86bb09fd22466a5858f164e35ec6be86bf1aba162a1ecca311e8108ce59783d904652216571800891070f1443ec4d11dc90ed649e83b490f70cdc0e2881f125921de46f8440906f23444d7896c8b4b2b1c10f45a18b4a16846e18dc51b7636bc5c48dac8f1f2cac55e8656875b0eb41ed84b7166d1906063853e8b07035c05d84ea835319ac59385830cd219040d4463b964a18ec31c45d396660ef45a18ac70a851746470828911f61f1c427896e8acb15942e942f585ea174a15cc2f50ba10a9615282b8852b0a546bf425784ae36022e9c78f0ba50b5e3c78f3a85ab0b5434982d71ce91ef616a8e708f470b5473742ef9df20bba125c7a304962c8a3d1cb270f7a2caa0b9cb2b16662c9c3358a630cae144c24480db028605ca3a6c099106d02fe01080be8dfb1d34599459d8b3a2cca2dec8bd0ab616f22e7c5cf165d1a8e20e87a282c7051c0b145738ae62cb202cc0c300b1091611f82450d4614422b1c9cd0ac518263048b2e8bdf235c2f745fb8dd2156c2fc4329858a17ea120c329166500360068240872f015c37e429f872e0a7a370c8d30b791a0e454846911661a0a11ac235165d18ae1ca862a8adf1b842a9856f09e118fe31f8b2e8cbf1b9c32f869b0a6121ce374856d0aa617e2307c8c70c1d118e25b84631516117a406c289163a2032394c7291ae5163e2cd858e90e3098c3e48236857b1b8415e486984c60984388c711165913e656d84f890ab2afc27b485195be13da424c0cf0a6511561058ae708a920fe59b844b08dd0dc656d8370907b3bdc1774837906e2cca41dc8c30af60df241cc05b005d20de30986690a8520d633185309067291440f8a3681ef03dc5b680ee90172cac40584fe857b156c15e40d1819e03440d640c7818e2c8a418c5650ba11bf606186fc9037206440d8b4090570ab416984110d7e35723c9c82b09a22cc208bcb25022e2d7c1e943c58f263bd41e2482f9ae210846b946478c8e2cb2416c149038920ae76e83551dbd1cf6010801f0d422c8a383cb331e5e3cd47a585d90b320ecc38383bf09b61cf4256482987b62f7429f481b9d160c6474648199d1a0c5474548159d162e6474645e98bd20bb238ec6c10ecd17ae79b8f4b0bb23cbc2cc85eb07663d6c38e481391aa25b238ec4ad0e39204602e8b288fdb1fb4594468b93561a2a25bc4b7160a2cba407cb25136a)) (q (ReplayFast.packedGroup 6 0x22cc447851f016e2c9466c8cef138e1654225859703ce169c2af431f888a0c7c49b847f1166223c28f80b7164a336467782610b2a37642cb893909b511fe30981c508fe242a49ec231166a276c5d18b2b14e2282c5964775927a1dd2505c8ab131a04b43194231966a276c03b8b29164606ce597839d07362c9c20e8041089e08c417381b30021276e03b8b27109e253a455c84b1156250a4b1cb2512c6203a34cc7a30b6a3a0c4188e990d321a1a43ac8751d19264640489dc917333bc45c8cec815b2c942bf89b9015a11c2477c23f14152386126858a91073a0c2f0ce99117d161e76485e2826b33bc09a8cec8a7b27d44c988ef0bbe1fcc49c43fb85de0bd203bcb33166a12d403b8b2f135623821f9c5e905d901de4c8853d1b5e2cb459a84b51bb22cbc7b08ef109560fcc1fd8077096e352c3cd825700162c9c7318b2311b6192417587c706b201b475982150b460ecc178860f050e330c73b85c30b960ad45928cd912522ca46af89f30b1e1c0c42286bf0b7e16546d3877713ba24e44fe87bd1cd6177c25d8e830372264c2d585b3117e3af476b85c5164e1afc21f8f411a961344774883d0aca17542c38f490bc20b5c2f2888293232cd42178b28919b272c466453d8a7a2cca4c7c9ab11c114f629e8b35096a2cbc53883fb096e2c9c59188db0c1e0a1c0898675131b2b9441388e28a7b2cd42178b2887db26041f68bbb0a7922ae08982bc8fff177c4c946c38cd214d22d3c31713b50056598835d0d85004e009801511550046008800f0ffd0b562d382d484a7094c16a45a98b4e16a21d9c2530b510b1e1d982c685670ecc15945b3931a16ca46bc98d1d8522fe4c68ec0852b0a544c8425784ae2642157cde9055d21166be898e86131064184474d91a2235a306c1e30c1915164e685448bdb22fc2f6426183c2098236fc0a50e9917362e68b22817f007c05f4633939e1b7a1cac8450c65058e1ca81628ed31da459446f38de6273c33a8620949f1fbc38344af949e12ba53fc171146921ee59686dd165a2b941f4887b05521f0c3224a7d931626ca4f8cdaf0eee16fc6f38de3055e27c253dc675098d28166778ced140a1a82263cb2d0afe131a36bcae50cea1b5a14cca470ce2242a13fc29904fd04160828b2a94eb29d41e249ef921628f457384828f331e6425744b389660bb24edcec913dd275e4188ee913b5161e21f85871eb23e344eb47a58dba1e9253cc20500720832358c6b1149529de6e6859680eb01d42df4a759dca29ce7648ed094970cdc3098a4b0389161e1d788de854b161c1524a6b8d3e0462533c613147927ae77489ea94b30aa44974a55816606ba4cac577125d11966e18dc508ca26520a4c1491469294e41e86879e822ccc797843f0d0d2946208859093cf3b4477489e6888b261c1ae8444933302944cc4a4f9b2e1e62526c2ff05d1292e40f880309851a664c68699107928fe5148a230e21096612c898e912322444c74a25897627d24c9ce97132517866cb8b2b0bc20adc7458e8d11de22a43f94a1b9cd627fa03aca071b9901be03a806f1681284e5948d5f0d7e0ada17bccef19da0bdc35049a792f6269c4bb4a0b84ca08e2504c6150c8a0712503c4d31b5d281600288b892a72cbc11a8237019609b210bcdc31b8a085c4a94a03948a207451e47758152028c05387748437370c6e287f30436085c26749d183922742147c05f051d272674588ad1d191b7e36f89c894033a2c74688ef0d6127ce6a58b271652357c35f89f2902b2cbc22782708cdb264c40a866c93ff39fc4fa49fd9bce0aba4fdcf5114923d4a4fcc2d70e0d27de6bd898e93eb3a544c942f783e622e213cc2790c250bc617882f705d527ce2c5841093e31e8c15285b093df3acc2d849e7907a3b944f349ed8ce6291c33487450a6927ae41e868693bf3a642da898d10623b042ea8ed513bd27a62088da293cf0f1426649e58822164a2eec5dd095e177c48185e093c7184c51c49df8fe216024ecc7ef1f1a27624eecde30549276e41e85d50fde27667a48f5913af12b439145898b1212ba343c5d50fde1a1c2c049d391521a2a4e8c247034d272633a8834938f015c061832888e316ec0d7852104510dd62388374938b129428a49c38cca04624e0cad5147926fe3d58b2a937b02ac0d749b3835e17ee2bd85fa9363177c2f04999812e0cdc2ba83d082230444592449b96562b3424d49559b8625546e244db9d92134426d44b3896613442f44997903a22a444743f7903e0fda4cac7591685256e56a8b4292b3098c11a480b96562b34335880a927b2f4c49e4105959a04122f6c7fd0bd9136e2da84db106217524a9c9550369237e46088de801326f4004493d8146029c46544db9cee39b40dc8e7f131a19b476084da91db2ccc401893c8a8b1ff441185449197184c51e83e3103a229e33981c489b73b544c98ee91d7a136a449c1f103890a5e14b85e09057224c5da88968d6322a40e24693917a26ac4ba45d9904e17622f5c7470e8a1a7c45381c48bb326e42bf8ae50d75136e768883d1dca1fbc1e28f491e6a3d647a2820f1eaa0ecc25186b1077f136c1df45b192b2256c2d844cd92b6176217dc95311da20aa176c95b0bd506f64ac88ed12a6232c1768693037a0bec2668ef28e0f256c383456792b6159a39dc95311da1cea2c0c95b0b01) (ReplayFast.packedGroup 6 0x13be15f84ef1645202e2ad849a89df202c2198b0516022cdc557839116562ccc486866b065e2cb47a085691de213bc4e38703089607740f3809f00261e8475988bd09a23b246d78d971a921e6c12b8da51b76167c2d08b2b16662b344638e630cd61eac21f8f2f1ec22c047c68b0508f611043fe8635019a20b43f989990cae330c6e88cd912522acc48d81df0b5221144f844ef917a10cc5828aaf16562ccc4868569164a17ec3d08b3316562b343358441156a13ba3e9c7ab0cd6144a31ecb330c7a2b143e9499595ca0cdc4ca8a4a956f1584389480b857e2ccc58284330f422abc5998569160a10cc4868b2b0f5619ac56682bd1016110455ac7fd0c69138e13484e2956733645928d490e061cec6614ab18dba1362557c2bf160a10cc1ef480b96662cac405866b159a158423d815f105918be677862f19d913be5928b3316561eac33584ee955b00fc0da4407883e101a1fbc33707ee0712555cacd118d13be2888b2b16662b3423d844102be1ff441685750cae15843bc878d123211cc055812709dd2aa62bf8b2c954f2cac332851302860462476c6750cbd0ee659986130a4e23b41dc4383966e1bac5808382918f2ccc53088c6954b2cdc3758abf09ed2a8e1ee80eb04f113a62758bc709d12a6e2c9873b082221466778ced0c6220ba37acb370dea21420edc1db13af074c0da485595362cdc4608adb13ae215459549d796022cda42acb370dd621520dcce6b03723a1445f85ab1daa16cc2e289d695370afc54d47d396661f4c521863c91cf2ccc201841f117722ec4734aa1936a250c06c42ff836a0bfc02a830495372cac1448433153615a45d28b33159a19ac3d08440953f09a41c342bd8b920af2137cb250932013c1bc832b036a065c1e9803704dd0b6608c8513019a0b6254dcb3305122a6c2198a6308052a764a1827a95372cac599866b159a13ec5fd8440936726bc2e184e086430c844d94a9982e2093a54bc7ab0b9d2a56596826915052a4e3638a918e1627da0fac12303e92a3e0e981c28a97152c2ab8bdd16592a3624784568ccf2ccc3338a470a5918f6599863d14be2ccc31e8ac908812a2e2bd89228847108c4a14a4f8572293a544c6130ca529063d0844084f329045218278950f017c02e84ec950b0ce4198846e95072cb4249816f04091e2e59684930f152a063d589190a7d29ee6d087eb8fd62772133c41d04cd294e30d89ee8d8f163c363884484a31f24128465b8ce2196a51dc43307bd282e37587ab140d0d966cb8da106ca2caa27bc4f717fe13d2503c53f178e1402320c22d0c81047e6e682ae80e7047c03949db947a2f4c51c49c5965a2b9453d48838f46220a4dbc9c5051d02b659287c901590f061e08b2c927b1f0c2ac48ef939e19d451d45a790862cb436e85a691bf2c8c6618928910b122c34f487b9d3216ca40ac93909a62caa3a6cb2b0b2a1d323f8c4c91cc51d3626989388cf32634599465d914a17aa30fcb35066a1cfa163cda110110aae16382aa80db01b459945ed80be19322d8c26d09b515e62ea8ebd0b023b5c3f844cb8af213b203bc597140e0a92038c2af05a901b6591806d166a01dc2658b271302210c4c780708b4f26d43e486150b4d0e5e1cb844a8817170c20545a786de187c28f837289972cd4538806d165210cc2178b2b09962cb22a2cee505dd136e06288ee89972b344218981100a26ac413847f131a225c339836e893f1ef474142499dce0bba119c1e70abd01c6597823f04c201c411942218492088223fc9370cf1108e0ee844a863f2bfc4db8884848f186c3df81ae843b20c452941b195fe2d0a038c0c700e103ce0d7861b0cc61102038c21d12e901b659a8a7100ee398c7b0806d03622c8c595831f07f22ca4217842b086201c45938041083a0b844c389ab087901c615f8545087e3d0459386bf159a3bc46a5879b04ae002c4d58827087a223444b89830176330c15a858f13ee369c2d084451f1a01c40f782e714fa365c13d8b2519b2368457f870305f636f426585910b5201d415787a31162209c2688ec910f609a413081e502d205146ec8f2f028e27742d88469084602741f4847e80e30afc4d58827112e0c541888b27083a01040d4888d0176274c16782c3066a077424f8b27018203cc125824704922d042128b2d04d2027c0f3848f041601c423a449f964a26ac4138897111a02ec2a28521133229f430d82990d6111fe24a8204888b127c3a644258dba0b7408c43658b2201d2148c6ef0522092c1c484c486b326ac24f84250be617b40d7431f964e2cd459181b100da236c4d5843c85e31eb40da42e78b961724089861b0ffa1f3a0d9c65d0a6106c659a8b27083a01dc5978b2300820b9c0d881b3165106c6597823f0e7e0b0c4a981b116510b660a1833684632b6c23c406d80da2cac11886eb1602237a118c9db00da11ac59a839d073601dc1188b2685670acc16c4231902a2c8a036c2311f1a2cd44ed8b2b109e3d84593841d1cc601dc49e8b23198619243e382eb11b63bc41788e77109a212c48c8bef1a960ad42c7806d1d660d641b28b27174610fc7978f410ad22b34538879b04ae002c4138a0b1b5e2ca46af89f30d7e10c44fb82151b4e1ddc2df85a30b520abc3d18e830b560f2418f882709a22fbc21f8f2f1e820e742b483890ac2156c4a182990d62)))) (q (q (ReplayFast.packedGroup 6 0x35c412b879b1a9635245c08d7288532cc4591835d13350ee6593842914c90a36591804305190b9e1dc8b2680ef01dc59540f381e62cca169c8bd05cd0a96152807585a601d2503c2d3157524365538b268e4728ec59a4425884a2caa0d5c1ab0e45230e5058b348ea72a7c594421984322ca230cc9cd0c3112864e684a08d4b2abc59a44e389c62ca2283c753165109461288b2486c3243459a4267857e099a110c36104410e663528b3282db0e640f2816c87872cdc1e1846c89eb2cdc2838bf709e90f6e1ed8b2e84670c9411947b38f662cd2274c4e9164920a64148b2e8c832c143204685940e2cba02cc2cb00b117ee46185fa803b1a1476e4019803a00643644af38046007c36440ad815a06ba578c8631cc52bbe13187c904091ed643981ae87db09a43da861081eb0fb459840899646047404480f495db0e9421a837289ef13dc59b419b83362cc227cc9cb09f12a065408b2e8d9b2b943664aeb83e61392574c6f903890d160e0802706892b8e427894695b329c44474ad7909e253a569cb2f15a318d45404a55825a295201bc045006e081a01fc049007e081a567c28906791a1676f87930d0925966618b2319ae2c94208873b1ae235cc36089651409066e142833c832f066c0cb80f095930a0c14d49f1883a0b9202acb290866097c20a81c100aa27c2013c1c1004e093a562c5c3136a03621edc3db17b20ac23afc171049d1bd659b8b0111a21bd45fe875e87272cd425f83930359142e55e850a951b124454640d1965e09b4068869095872cd41ce836a8f1f2cac3758b2b0cd61eac3c74233811a08ca18fc7c914de0c7a0acc15902c2223a560cb2d0d3e1b741e042ab9dae171441885d50b320aac1df84ad157f3d647a487ef107a29ce5398eea9017202c5954a6394c62cca4a3cb35083e0ffa49fc459157a1a023e7c93f128e2d0a250c7fb0f9d06f625085e9037a134475a428185020a6a55dc07513b92ad63f383d29557250c3ce470d87121c3427f403b96460a1414580c1036a0cac01d46df8dbe0712552c9af07012a665948601036a059c3564977808a25da494c2c9125108660e382188f6710cc15f8736843305940e04213957a1eca05fc0bf042608645a047b391a21eca549cb2f0f4e1f0c2a04a8f837e05c420a8a41965a1f24388459d965210cc2ce4a0b885e1cda0a0c657028207121c1c383166d2746475892c931f2ca4219805d09c522be12587ab115e2c9a39fcb35096a1cfa3f4cb2f089e263a19fcb310fd20cfa4bbcb3100921fa44bb49ad8b362ca46af8d67152526966d087771b7a1aba4c7cb2f047e08da4bccb23047e25e24bbc049008a0cfa4b2c1d3165101d615a859b1ace27dc6d184bd00ea2caa47ec9d1164d239e7ac88c7895a083a460cb250c2609e428f83dc881f2cd4215840f080101de2c28076914f0d9415748779b5e1e6242ac9b90aea24ba3fec8a70e811d3e5928cd90e061632391c74f026d083e1078723077e2c14159461990461862364cd711ae62ca436489d68fa301843564757966e2b6c47e46f1937613822cec1cb00aa105227dc82713722232277c96511190a1e1438977020f212c08940ff81fe041c2a4449d95562cca220c5c30f4902be15f80ae8707124c1c6434782e228e20dccec909a206e2137c8bd131d060e1a783468187098c54c402f818600ba057cb2b015e0e0c2b484330306107c201418396662cac0578b370dd61eac24e8acd0cd613bc4e5887709e902be5998b2b159a19ac21980af0d3a060c37489190ffa186c55d8440830702bc5998b2b159a19ac3d584330936156c31a87fd030615a45d28a4083072ccc0578b2b0f56126c2ad86350ffa1a74566866b0866100c20f861b088102be599843303062e943d08ba50ad21674592805d16662cac566866b0f5613bc22087fd04de1b743738919165a075c134844b013e044c0578433121902be28880af09f509be5998b2b159a15a433588c7073a0e6c5d2859d164a01743d584ef10aa10cc32b83b9164610744e382eb018216c4183850104c609ba27dcb23156a04420c1c6f103062ccc595866b0f5613bc27d86e90eae10cc39b47578a22186c2e580af135603623a9c165151d13ee5998b2b159a19ac3d5865709f610cc39b44fb819a2a9c0e2880317f613ea0c1c4330306107c20146f18866107c2014183917a2ccc5958acd0cd61eac2778433088211ec0af87fd0eae1b9c48c81130e6e2cac2888513105a02bc0c187530ac203644b78473135a26944c186f08eaf2ccc5958acd0cd6057c23d87ab0866195c39b882c8de31d5c5a1459d965613bc2ce88e711822a922cecb2b0f562ccc566866b11ce1bc421987d10d3a1a6c55d859c8fa32cac59987ab11ce12745918561159a19ac2778433141612d43d088c10cb215a41cd839d08d60cbc23d844f105a1f442fe8b2c9577107c3d08ba508051e963e487a491cf2cdc59587ab09de170c45e89af0bf625cc4738569174a2aec3738aa095772ccc5958acd0cd610cc24d88f91481239e45e8b2b0bf62ccc566866b0866239c45e8b370b8613bc59585fb15761b9c55043b9819a0ee2473cb3311ce18d255dcb2b0f5613bc50384b50cb12ae64d783a292672ccc401893291cf1ff44734ab593760362559cae100110e8e37c83a2955f0e7451d49f182ca06d2494c0590359) (q (ReplayFast.packedGroup 6 0x1412069cb250a3e028c44787810eda034c06d845c81472c94051851f01d6223a37ccb25018e204459a8b29045a2da41b58433164a26bc113822b019e2cb423c88270c9a147c538898b014a2ccc06386f9078611b459888d5066e1f3a408cb01106d1f3e4d7899910760f443098a528df32c94413898b135e2b9c3a8868d140628f446a8807038a11bc59586e70cc613cc22c876d028113ce592857509e604a44924479966a10bc1b54039965a05bc013878b150600e4588403d807a072c0d3413980be0e1c59a40079dba3b7c1a680070f9d033e06780c51645033e0678b31117a02940638b250f9215fc4d786f9066e0f42093c1391651033e0678b69045a2cd41b5842f1651033e067822b045a2da44b58479044e031c59a8811164a1f242bf84c71652049c57b89af150d049e0938479019e08ac1168b6912d6204459284c7143e1d445994811818a2c8a37ec81115ed049e1168b69024e29c41b54127845608b45b4896b024e209c51e4127819e08ac1168b6912d611e40528b33018e291409380c51645049e59287c90afe1534592857f0f92049a1d1c0bb112d033e115822d16d225ac05280c7019e23441d180c516450e8e59287c90afe2ae21c2c57f135e0e12067c22b045a2da45bb8b79103e0f0c101896b1666089c1d180cf11de1bf459448ef935623bc4e78b7f11c61ccc1c2815711a62e02477c81f148a20cc51e87330ed614b40ab8b7a874708ac1168b6916ee2de45998a450786080c4b580a5044e031c59287c90afe26bc12888ef07452e064a1889696ff29c41b54b7b909e2252477c521100e14b44774b79845608b45b4896b014a031c5bc80c516452de65928b1b0f9215fc4d786f9038a04a4413892695d3071416e85770e811bf659a898f1675049e58d89af024e2ba21adca45103e2dec1ad44798dba2caa052c0a5165a08b45b48b33166a11e41b546ab965a1f242bf86aa88f329c4594842f0ce6263223acb2900ba2ca40b58139886e093a052cb69166608b409c8b3506d629c4594842f014a291c37e41399646031459289af16662da4116822b018e2dfc5c08a7108f22cc459a8b29085e0a6452388270c1e28e451e8b79027211d4290847b08b206bc5718543107623943494b8196d208b41b5447996ee0f0c5738a4708f12dfe413822b045a2ccc5b48b23018a2c945bf8ae707862cc459489cf139a2de4290832116552dfe59180c5164a2da4599822d166a0dac5878b2896f729c41b54b7986d62cd42198a71164a2d641908b2a961f29c42198751939e26ac4138a8b0c36250c4c546fd97fa08c2052cb33148e029404c8adb13961d441188139166a2c3c37e4a8b91a62a2a5bbcb3709260f0a5bac2890ccd0a0e141827e836719c40d94b73839e1b445934b6996d22caa5b8cedd069a3b7a5b7c05f02e21fb25b5c109124d2d361838b4c949b3b743c984e5065a07cc5264b6996d22cd2296c05f14e2093a287c50f17a214b24b7c97117ea25ba5b4cb690dd62cdc1ce839b089e2c8a365c66b0d952da659180cb01922cd43abc44b0ad21d5a34ccf2f1b5e16fc76482af0d3101de6cb807696cf149c5638b42807f2ca458e803f0c0119be3378b248ebf1d7c41a4b658f9e3b7a5b1c9311409133e49884cf0fe52d8653884048d93217c42e851083ab07545a042e980520ba22cbc131012203ba1d3c843074d0a9639d8d970b260ad436383651656165c15289550fe600143644b5f8ce60e8a5aec2bf165210cc1ef4ae1904e2b845378a3c96b72cac3d5880a96b3020404189431356223209ec139027a12225abc0a1101d03ae07583dd01ae0712229c66b157503c6591824b0f56114c0784b5592ba27d25a9ce7f15fb27d457e8e8c96a3365c2c88b4f856a27ca520c955148100de01b860091cf213c3ce45d79e92175c4734b4d85160ba25a5cbd50a4505fe446817f11292d261af828680af2ca402b8752968f12d425b8b2f0b8618fa5a2c0c712d92cfe59289b904a10bae1758b22967b2c942e189b501d522ee53188ba9483134c3f98b2d000624c40da4959948225643884b3b966a0b2432c4475966e2b9c572847503c22cb259cc577126e24ba2d3cb2d0b4e1f243224b21966a0b241ef4a35904e28d258fc0cb006a20e258ecb2903822d840e14aa58afe2b945524a978dba2a5a4dfcb2f03c626fc3424b1b964a15fc4d787c90b8613ca449c6c111261b2258cc1e1058f2cac6cb82c6962f06bc410891e8da72c8c08e86d2962b1394589c00300392c461a2816703692c3e20f8a71080913d627a8b3692d72b9c56f83c28be72cb46d684d312d513d62f98abd09e92c36450837296172abc2028a7114652c267b08aaf0d0d2c1e42788431607107402080648f1b1de43c684ec934710a428cc519134513f627e851d0451099e0578267164d2afe5798766843b3cbc76b85c514e608722c0cebd1dae171441885d5157e1602554cb2504c6097c55484ec95fb27d429e88a91d152be633286d10a8d2bde0b887ec8b0f161c7734af593962cca55dcb270c6a14423b2cb3505961d92557cb35085e0e442024aa7966a0d8439ac0af164d15b602f87011119154e594842f0e6913c62a9856d09e12a7e0f281e7059129962a08b2904c601741274a3b814e029438188b91649282e1b7837281f704a407d84e8933704ac3094295852a) (ReplayFast.packedGroup 6 0x1ce2229cb270f56114a17dcd5f052a0ad44d686b91b4e0bec6ed825313fa365c4d247b19bb2357c14a8b2d1b5a1a3415a8253135a1ec2118c2b5046120566af829504b21ae46ec825313fa2d3c39f47cb8b421f2a402c9fd04a51f2e49b82528f631abc4fe45a98b52357c14a45a98016365c6d285a10b5226944d682b48f3309342cd473f9b4e368c4ab46f799b209344d646e5965a36b42698660899f255400c86d9099d1ae60058da70b411abe6d38dbb0d5d1a665928cd90e06077a346cdad165a002c2d185a109a636646d24137826e2c9a318c1690385176e4fa85df0ece2bcc25742f18b0a0bc22ebce771cfe19b22c3ccef0c6233b229dc8dd164d140620e840089ff0e945a18a6d112d139e42988670879111621485db13410ee6195825486b30e8c346434b8e6a2cc217dcb0116662cac375821284ab09544dd8ab485e3205443b414396562c9c3d586650232050c2a3427d8bca21f2121c34b0879082659988350cc6285429340ed81da184a0ddc84f12e906e6580827c83432ca413481ba833f26bc21e407f964e0a2c20e82f080fb3cbc3f785671de20f1203dc0430082144203cc07b00fe01e403e84b5018a090c0f084e68303175c59b40518a022f2c26c404d92721e644788b6280973ad42f28586808b2cac3d887ca800b07bc026804b028e01142e38051083e213c6cb859f16562b3441384d11de209bc1ac88bd1356183c0898e631f1a0afc21e82b501b239dc4c1897b130e166c7b084c1160a2bfc5918cc304ae29c40208da5111a225c1d18a7d0b4206045928cd90e0626b44d285a9000a29c44c38b2b159a0a244f088f900da1e7c3d5849708e6052c2178b28800b06841668a851d163acc2d783c9000a2cac2e387ab033e13141c48473037214ea002cd4b07721cec5348275116e001437b832b0712156c4bc84c5035e092c0c680b3165217b4217826315621a620d0cb2300822cac2e3806d0f3e1eac0cf849708d213141c4809108e6068429d41b985521d5419b41a18eaa0aa2028c84f16562b34413805110220a2440282bf083a22f44d58113087a03644c388f909822bfc5918a7100da010444b87ab0f3e125c45884730eb61d541a5404596562b342e381ef04de258c0d085c716562b34137841d1cc6365c2cf81470096013421f81ef1de222f44d5860f022611147c6873f07fe376425b8b4901b22a744558b231986156c37485fb165a36bc0208b03056a13fc35c8b2519b20cac350859b1122092c3728d4b05f6095c6d389a501de135c2df85a10b5227f4048804513ba1e8c759820909263cbc7318f411ec206e20d0c05110220a2420e88bd1356044c03681a107fe0b8c4c389fe87470e8c4464615965a1b743e486148cdb19b44fa45df93ea264c4ae85de83370e242ad8901033510de594805d086e23ba292cae5122104de5a5852480532cb409b893d0749009601480250385159e7978f350e0e2c142b3434f869e0d2445145ed9652070c2f681c08cab19541d282e4876f01741db401b8046007c00d842f15312a26119844a94f710cc0578ac3062e2cc2281cb27010a020453085031575294e5738adb078504966778ced024901be19e834300d601ba47bc0a911ed1fb6594805d0fd9175e1c88b76888f29bc3e68aff1565082e3f785d68093011c02484470415012602480450685110e598844300d9289622781ad059200cc41c44438512110a49bc9a513f9215649b885493ff12dc4b949f38cae184a1c6c45f174a0e324efcb35045a2e943d9430380be0c0c1d043ab81420eaa151c60b054504be0978b28807b00f4593492192422cd24edcaeb003925ae5b28edc8fc302ac5ac45ad904e1f822d5c5ab0b5a25747414193856a22444f98192904726d441189431119259659a84331641104e15a858a83572cd420e8aae826f227c44e81ab082604da4b1cb35083a100a477cb2902de1eda462c7a30b5e3a0c1e489de91272714403483b96662004522850e906f2cb46d781e11b2e376453d45bb965e376c58c89dc8997208c59285bb099606ba2f9c9fd055e2c646ec450f8a1e2cca0c9cb2b1b2e0d944ee85f303c237620c3cf8d08d63e2a0bbc19302ee061c5a1482194e20f7a40fc5c90b96041c58b4533811a14ca40bc2a51cd50e3e5a08a49071d20464628b3280a32ccc4e680508f071e0c3c2896c84fb044c13e47cf93562084491476d944a3af2282c4bb0a091be640b87f7123d19866dd8dd08a7b39dc26489fe8a0b2d5429e4479966e07845bb43cb889619621e3c6d911250ebe14286488463162c4b2422d966a10cc15f8360845715a453883c71479089e2b48171079628da0d2c61313b505965518b24825f05940e38b1c81b7171c0d240d3964a1f244b140cf93962cac3c78abd1511028e05180c51645029628f8b0c81471be4426884b01b6031c59980a5164a26bc1168b6906d629c459a8b29086611e441386f915ae034c05188d115ea2b6c0ba82308147031c59980a5164a26bc1168b6906d629c459a8b290866089c11580cf165a11e441386f915ae034c425884d15c60ebc5938827164a26bc1e18ae711c61d445458a03147a06bc31a812f0cc21414066876d014514161e18ae7164a26bc0e281750aea13cc46a89250eda11bc595810906390ebe59888bd066e1f3a06dcb371602234457a8adb075e))) (q (q (ReplayFast.packedGroup 6 0xbe67978eb50bc226c42db804b10623b5c53983c5107a27e2151cee50ebd099e59b84b508f1087e3cc82571e5e3ad46d7824d0a1a15b43bb8db70b2627f424f8e6b0bc239fc76a89f50b8a3af44188a731da220f43f78567078a012c77289b109ca23c449c403f843e25144a081c4806f2cd44e58b37144e28a451189cf144227345fd856904ce2c9415184b5096e2cbc4da86ff165216b44938791079a1d4440388d5128614844b884ed1132094407d835f04c6055c2c18b2d038a124c0b7803705f20e1a01bcb2b0cd211b45988b2d16562ca40b7849303ae12dc25a81e30c161f545648b1d164e00fc01b446d841a1d8429a8b73163900de5b98b2d02de124c0eb8b31096e19a429a80f50f16078c226860b0faa0d045648037164d0a8e1338b25144e288c1e682a31661101e41e804b0ebd0a8e4e689cf04ce2c9437f89b50e7e272c59b8a27144628842b485ad124e1e443a888d5100e250c0eb852109d613b444c80d7025205840e282a304c628a44e58bfb0ad211e45968b2b05ba19a41ef8b290a6a0be420342a3965e0944596829f0545101e5b983e4879b26e435d426793962cdc59a8267165e12d45138a291446273c51085690b5a1e444d588bd100e250c5958b3103ae11e459683cd03c607ac0f4826d0aae11b428e8b2905ba2cec203446d853e2d621e6c267165e272c59b8b35096a15a451185ad14522cac43489cf0f22250c46a89ab144e1cfc510846d079a1fb4277440782ae1a2a133cb29139e288c2d68791117a250c598826704c609a451f8b2a87fb12dc06c4267966a28844e78a23144e0ff4133873f13562ca451485690b5a201c203805f0a3a23bc2a58b2b05ba055c3d9868a880f2ca43d98b5887fb2cb43a984370b5a017c5ac880684cf2c9c13389cd139e1cfc59a89cb144e288c5108569080e2c9c59489cd139e044c39f8a271452288c510856917ba16b43c888070c6a13f41fe816f0aae2cac4d58b27166a1eac16e81570d16226415f80ab0d46100a1fec24f07fa017c5ac44079652044c2d687911356201c31a8407079a093c02f8a8716b1101e59b83c3096a12745954267965628a40f18a2304ce155c51389ab139e101c4a1861b165a2ca44e68113166a272c59b8a210ad2197425a84b70faa2c9c46187b30e02225c0ab82dc8cbb1cfc2b4836a88a7197416e440794461e42133cb2903c61cfc59a89cb166e288c0f381e103ca015c595860b066a1e442b488c3164e2cd44e58b37144e28844e6861b0fca12dc20384530fc20a7c1338b308f23234c2d647739356234c4b6475f8fde0f142b3473f966a10bc594473b8afa16b2380c84f057e26ac1d146f99b6e047a363ce630bc21a343b38e7f15e624c473589e90fd5093612688451abe23822cfc59f0f951ae62c785910b421b9440246af8b1e16442d0877710091a564e7875e83bf1e640ef468d9d3622fa30cce9b11ad16ce74d85b28b571ef42d545bf8f7a3a122cdc7a30b550abe6e782ae8b27373c4ee4295852a3692005c2950015095e12b8da48b23095c6d3458f84ae002a2c5c73b0b2115b639d85928a1b1cec6d142b5856a163a280c2b50b350936126858e80ef1be40d7403980722ca203ac07500ed13e645d8b328997140459a42a385462cda083c0951045034e08380d2893b2a5c5974441960a2d22205c943162d0ede1db8b2887bb13e459b438d919e1f3a1b2cacb0a190c0e1328aa885f707844df42c185822c7a07bc0f716450b665388302821b017c131810d07b9006e00d8b28858f0e3459b41b3939e06ca118c9af151503f6420861881eb026447b407180e2357c14a407181ea01c46ec80fd1b2e368207ec6b91b4e094c4ab89fc81eb26b415a407181462ca41638d4901ea335c12686c70f36095c59380711abe08c2038c6b90e7e0d9403840f581fa2cd41638d490f36095c0058b270f221dcc3ca8797160a0bec59b85a91cc61c0c4e38d971b4a1684599866b14c2102c2888cc310d60ad43638da1134a0b5403888a70be6202439d8cd9088223544da832716620b6407a4441966629843358b37093a20445988459046620fa208c0a10b590b1e59485a91cc60bec59b80fd13be210c5828b35083a01043ca878516660b1c0f081e903d62cb430f8335089618cc1cd82930fea075c4e3805f0e02132c2b642c7847e136c11c8cd7049a166c12b800b1b2e36942d0825f0dca01c44d682c681fb2ca443380fd05f62cdc20882b50b36095c5968dad0d1a26b435782c700e110460f08b35096a028c2fe40fd99860ad42cd82571a921b1c35c80fd164a3364381873b0e7e0d94038440b90de21b428840fd856a166c12b8d490d8e369c35c8b271abe162c2df82b51a92357c2c5859b04ae1b1c35c8b2710ee0ad42cd82571a921b1c35c8b270f56219c59482fb166e16a473180fd056a166c12b8d490d8e369c6cb89a481fb0b5403885f3166a12d44e388a7058e104436084410d361a7407e8b5d015e29ec2258695166103f659b84b5108626d407e8b310466112c1b583c314e22b9c403840a90ef08c439f836500e116fe5968daf0eee01c42df8411099e37346db8d971b41102e413835881fb210c4c080fd0815219e15a89ad056a166c12b8da71bb21ae412989fd1b2e269225ecb2519b21c0c25e4853900e26ca423c8470943233c25047399086) (ReplayFast.packedGroup 6 0x24244fa48a7818e028c29f47d390f2222c3e942f992720be2151cee91d7a20f476882a291470aac43b8ebc855f36bc6db87fb055d1b3e36784e48f13127c3c44899920e133c2c9467f9b5e19fc59648919cfe1fb243bce6310ed220e73585be8d1b36bc5968e63123a1b1c34686c10b2639aa43ec3c713d11cc67598e631d92365c6d08db70e6239ac2df8ed50f4621de4378b530d822792437ce631cfe2d4c4fa8abf13c921b6290832083ab3b7476f89db06a60d340ea481996623a2c40c8909059a2324023478793d21e1a434c621035d211641389ab112e3cbc7c68eb5087e3d047318b2d1b5e0f344fe859b07922112433cf8d1d6a3d847318b2d1b5e0f344fe8f2f0b360f2442246cf8d9e25aa422ce771d6a3bc47318d971b4236dc3988e6b0b7e39fc2c089f515fa3a2c4f289d306220f1a411cdb7104511e63548a6681db03b423c4841817202d4291483f88662a9a41accd90c0e335a411c9e50ec33ad42c98e6b0b7e2d4c2c044079e5e238473b8eb51b2e29442c98e6b0b7e16dc418876113ca2d4c75e8ed714e6101a40bceb51cd639fc2df85810cda176c36084ae8b7f16fc346467f9b2e19fc39848099cd639fc4fa8580900b36bc6db8b2d023e0abc26787fb9b2e2792398c593099e241a2c0ceb50b011cae398872b11c51fb67318cd9164a352459389f515fa3a2c74681250b2a1cb618888a9078d1c9e396872711c51f8e7318cd9049a2c943468e6b024a14344c84409966a0e4420447d5885e1a223e9ce8d1cee220a3e7c569129d1f2e19a894e8e330a4c5d284028e2b1c5438c82dd103a238a3dfc9cf106918864e78620894b129414747978f2e2c222aaccd9164a398c3468125102d0f4e592809d023a0f4a29bcb310a6e2ada06dcb2b159a08942aa80db0aa10ade2b689391cc626c455f82b68f7b1e646af8d668f670e444f18b3287f73b242688ed11dd23b941fd47a396623acc2688ebd13cd0eae19b83aa8f2f3bc441e478b91aa0f5a3c4c30f0bc11e1e6db859284173b542db8ee9106220f410547698f861f14596823316491a9e6ec8b29164e1afc12c89e916a2164a2f4c84f137625b2099c13316450fce0d78807104a1efa00cc9b100960f1416b8eb50bc617a400c801d07e517a675a89b10096178c1e282d705da17a40de86a716291d8e3c4878712d91d8609282b6801f003c30581448ebf26e4366422f84c61f24117427d84fa012a3accebd1d7e26c475a89811cc51d460b7816b165a0c5c37a473f960a25b22f7cb25135e170c3e488b48aaf1fec2f7454d8a9a030c2ab41df8e06077c07289fd023e17cc6ec8db709b6352428645b390f61cfc2d9468d8bc21a3439fc95d1cfd1cd62b689388e4b0b040d643e784961eac1f34707966619ac5658a5f10211aee49f88108a971534061854a856b0ad44228d5f0825164e6cb8b2b120e164c2698daf13c9036e12580da8cf7116455e845e8cbb0a242a1447995ce0d144cd892487fb042423940ed81da0d121fac7610eb21d8c4528b4286bf26ac1ac434595ce124c51e42819daa17144188a731da20aac41e8f511ea6038452b83c5162a3b92103cb2900ba099402740e593ee1c2c12640e185ae1c1a02bc9e50e1615b201bc35f166a272c59b85691652197459a8b29006e0fd407080e506be11e405089cb166e15a402b8b2906be15a43d588c3164d015e4618b2707fa12d425b854104c615f42178b2d152a124c0b7805708c21134305820705022d6c4bb83448cbb2cbc25a867a87fb0fac59b43f596520d7c2b4867b166a10bc1fa8b2d0c36273c1af89cb166e27342b484b5096e2cbc08986dd0faa258c59343f59442289c30d834b08f22cd45ac805f0ea50d7e513834b1442213c4d5888d00be2cd41af8b2d0ea611e21afc9cb166e2cd432e84b5165e2cac36e89cd139e044c1fa84b707fa2cc4427834b08f200dc5138a21135615f44b7888d112e186c594835f10c202cc3ea8829164e092c4578b230036010401e809108d201fc3cf465d93962cdc59a8b29172a2aba216cb2d0c162a521feca21144e00dc1a5842d109e272c59b89ab07fa2cd45ca89cb166e2abc594442d81c2186c0588b5886970d2c15f8b3486970d2c2b4867b16510d2e1a5843708f10d2e32e861b139a273c4e58b37166a12d4597811308f200dc0508569165a0d2c21689cb166e2cd425a8b2f0ad21cd4594442d966210b435d81e300262c8a35dc4b7166a12d431f8b290f662c9a216cb35096a12dc3928b29085a1f94595442d8f662c9a1a5c6bb0696098c59689cd139e272c59b8b35096a2cbc08984b70ad210b436e8b2a885b2cd4216863f0e6e2c9a39acb350f661cd235dc2bf16690d2e32e861b03ae272c59b8b35096a2cbc23c8569165201743b481ad166a1ecc14f834a8cbb00dc32e843708f119762be8b2c88f3289c5118b2508f208c430d4479964a289c4e78a210ea22c9432e8b3513961aec23c89cd139e00dc2b4873e8ea326d4334473f966a0afc59b84b703ae020459786ff0142258c5938635165202bc598829f0afe2cb4249860b02de2bbc1ed8b2a8d772c9401b8bbf1442273c5138b250cd22cd423c8569166a0afc1ef46698102250c4c2465d939615a459a8479166e12d41b544ef8512204223cc42f165111de23b8b2b08b219ac3f1446d8fa62c9a1e6c5910eed)) (q (ReplayFast.packedGroup 6 0x112648c82130cd629843d58a530462186c1f986351076196c0e285750d52249c46a8109063a1a021cbca530eca08c4480861b03de0c5c49f899286ef10cc4c7823316410ca631a842108d9086e33d899282532c9c3d586b716e6199c34d8523100e139a05dcb270cd61eac28189190b862984420825f16de188442981af100e1e5427886b70389001e0568b311646017c42189ab104e001c05d851f12f22c9411984e306d60e6c22580c10651001e59180ad1662017c094839b073a0ddc09480ad16622c8c10d83f9000e08cc1cb400788122cc409485690a42111c10d8a71085610c44d58827108625e444f8b2307e208842248edd1dbe13941a98299000e2bec4294449845a02b41298dd90b863d841098f8d0a021afc6af8d6713ee03f42b48521036239dc79788271356210c2648ef11d6a2cc421f8f4116463b2415888c515e2218442d896f12ea0c9c23188d301e50dde592823301820ca422542b18ad22b9c22d8449068a238c309857509e6249c1318949002a260210dc22d0d7e14046af8d6713ee102429081290ad22c8c05682531bb213241098f8d1de2017c4aa8415038e072c00e821b06ee03f448c8ae513da1f241588269049e05c44b142b18f92170c5728827135608c427982b086ef36bc1e686af13fa3b2475a8e770b5e0f2479785b5106210743cb8ee91daa365c2f08da10fd6127a158c61312ed094e05185fc83632b944c688cb0cea080a094c4091ec2209c4d588430992084c7c686bf015a3bc475a8b31198614042c78b2300be294c1e18ec9025203f441389ab1086148411889190c3606bc331836b14e225e44ea829901da0dbc46a8575127e2494084855082532c9434c826909b627dc6ec85910b420dac538843312f2238c73b89811abe137c0e581cf0e9e00744f4895713fa094c2d783c90b6a04a43c3849f0bc23b54774883d05ea1a1a094c89d113e226c41388e301fa26ac36e89ed0e5619d439981c502261e444928a550252251402882b106ee1ebc0d84577818613ca2a6c7ab14c219ac4c940ad965a02b459387ab0cd61bcc2818576815b1afc05684331086132473b8a71165a1b747788409087e3d046618501164626ac0dc882701fa2b944c68f8d12f2169c6af86750ce62c9466c86990e9e044c1b7870309b627dc4f48677040637642c889571322098c05980ab0d7227f424f89810b5621ec0e7854d1a9609cc797454d8f56298436540ad965a1e9c59684d31b5a3ad42048cc30a022c8c35f80ad016e02e428e851f19de08046af8b2519b21a643a784db13ee27a46ec859112ae264435c81df0b560f244218b2d0dba3bc421f8f4119862c8c02f89ab0372209c07e8ae51f1a0dac2b4839b073a3cbc1398d4b0de626d4403811303ba1dcc2be843d12522bec57f854d12fa1d2427f47a7964e1eac33586f30a0615de59689ab104e03f45728807035e15f449142739ec21afc6d68b2d1d6a1d3473685bf0b0208b42eb40ad965a1b74204805f104e2b942a5861306d615a446583e315c221e453680c30ce6071441d827314ba24ec4a08b4315821e9c2be80ac8a972cb436e85770e8e152a4f0c7ab14c218d436549dd9b5a27946af858c93ab29c45878478917f2b942be87908c3b18741b283bc8adf22fc1d24203900e15ba0ffc1ff0406093a39cc4470b862cb444987c90afe2b9439c85a7131225f44e9ca6d158126fe12f80508aaf21cc37081c507122b3c3334549917a067a100c7a70f861d0c2a441b99086155c0dc8200936b23b41f941b993aa06e24d6cd97052d17262e4877284031b7455e8b010401266e6618b230e0636b415249938dda057c0a0475d80be29c4127450592721412332c75d0cca11ca0adc15b0389261e02f8171037d15be2b781ae930b18a411244a3965a2b94322420f9e8210fc76487990b1e16442d083b30b5e0f242da88310baa14344ab89fd123a178476a8ee9107a1fbc7a48f59041e128c7aa8f451e6a0f147728ed11d7a27d473f8e6b1abe281a4c0c05f02e2070a0a4c13b02910f567a084e507aa27aa4bbcae512ee0fca4bcca710866225a07ec8cf01f925de33a83e2815b2b9430981c507c604b433a80ad00a1258e4198ae892bb0b7436b495b83c2028c2fe495580be073c20a423983c208e23c3cdaf0f0d1d06339874089070df424a84828e17143438589e8800b00140a2493d8f320f3440b86bf164e35242868804918b0f3435789fd118908ae1158400926f220c2b547fb8ff624e2174c02d05d104f609e8657038920fe41f8b34919b22f42fd886d1332186c14c8a4a873f0e7c55e88cc844f283c28740ad92862b944138a7106d615a411380770a5a021413280ac922b21fc4258a55131904b60598ae51666186c501883310fe04b403b4911938e2a2246bcb330cae235a11cc25f014608e23e9cf2f083a398c02f84170fa6071c0e58ed5003a171477488310f2d084e3758b0104252406403861b08f123de22c852691df205c269811e91bb2ccc5738a150cf6149a46bc6130ca5205e4f482ae8ad721dc2c043479d1a24243b3887914f2291c1a3453987ca205a295c8271dbe276c27289150396291c0e1837b14fd068e0d1895a87cb36dc44c43bb95f22c9a1d8c5390ad614aa1bccb270cca0ec41dd852316e60f941bc8a71146922fe563803e9177143c22c8ace916b) (ReplayFast.packedGroup 6 0x6d40b8828b0cbe0d0c403835084d7084c5988181104e26ac158884502e2376412f824e82930cb473b8007166204d4593866b166a084c0ef8181025a3b2459180711a920ad42808d5f082603b4797839d073615a42908f41104e26ac21f835d1cc6017c0a488791d1a3bc41a38dd904be004412781ad02e2077404680870cbe02841a241498ad2170c10981810cd609ac1584079964a271c134891114a60f0c03c88d5062e29ec2d681ef158605a429680a111c611e408887331302273405d81490226213c0dd85e912f20d640c5817908520eec4ce80b3094901e6248848f198614046a482b50b2233645918b250e0614344ab8b31166a2444119826911be3d047c689ab1ec22c9c33587ab1d6a01c47318681127e3cbc24080790dba122438f835b05b901e66d788050b360f240a4884f057e0cd473b8ef1158605a448e852d12f2219c6ec8d5f00f20a942aa881b1011052659a8b270cd61eac1ff841f01761a8c09b80b310421a6c0a4828f0762238a1cbcdaf0cfe39ac49b404d9986104c59189e500990e166a48413056a2c9c731850d0a710c767788e771d923cbc7a08f611cc6211443a834682132cc451e8901124e291c30986e70212106c18e8340868f3ad42d783c9079a36bc7c68f6113fa231427286c106ed0d1640381af081616b43e08a0d11ed0cb609a8b31164e2cd410981df030203b42b485210b86209c4d5805f11160ac40b884330cd61e843db826a856315a410981810cd61eac32f88e30f66201c5738575125604ac33d83fc84d7237453388dd0aed03b62908213166a2cc40c088271356294c07688d513aa0daa076cb3113560dac53880ec83bf209c09a8b270f5619ac59a8b2316620d7459686dd15ca1bcc1358b25138e077c2b4839d08960c5c046801301420404493841b06860d04144845913e6150a0efceb51646001c0388e631b5a330c28081351a920ad42c886e5164e19ac3d58b2d0de609ac59284d319b2077c2cd83c90e062cd44e38b31056239dc48e8e77165a2b9436e8dad104e26ac1098ec9065a235418b85ad097e2b0c2be8a7112860d6439384a2865b0ad42868db70dba134c7c68f6108de3cbc22c8d970cae1bbc2b68a0109ca29dc2f085b51cd63b5473f8ee913ea0ae475e8ed11dca0bbc3f785671de20f12158cb5d166909ae59686dd0b8614843e4832882bf2cd42198b270cd61eac59686150dba1f24572857f0de6184c50483c106d61e842b4815f0a1e1c143fb86e1137a2aea09acb311646001c59a841d044210241168e770d7e3ad47318cc30a020e141a28b35065a0b144138bb508122cc409a832511aa0c5c2258ac314a6275209ac007166a08b475a8b3116460e141098bb504a6376428086bf1abe359c4fb8409025a0f344fe8ec9065a3bc47c680711cc6166c1e487d31b5e0b1479788270a42170c7a08e771ec210fc02f80ed0ad20fe42258415046607340e381cb056204d44ed826b068e23121a2cb2519b21a6438184db04d208cc4e389f71bb2112c1b5894f16c210ac21883351de2051479786bf0426209c5298f8d0786238c2478981039207540c8881b1a96083a076c8270426102459a836b14a624fc1e18b0f13aa03b41a288cf100e184c48c86630aea2dac2a8412d904e14842e186dd0f922b9419486d7046218cc09682dc865b001c5988b2306ba0e1459a821304a637642e1841d008201c473183ff0802103c3e787c7160627c414984311de22cd41ce8f2f1f1a08b441386bf198614046af8d6713ee14842048f411cee10747b0843f1d6a2cc45918ec9065a2b942bf838d03610cb66d783cd13fa166c1e48135062e0cb44e38edd19ae23142da8e8d106222a458482f7107a1634774878711063b5209aceb50b360f247c686bf198614046af8d6713ee2ed47a08b31164610741108e77072e271c66b82b1026a117a1cbceb50b360f247c686bf198614046af8d6713ee2ed47a08e7716622c8c225823319ae0ac422f81359b2e11f46d08823026a16321c2c0070d7e3ad459180711cc6330c2808b2d09a60e1459a822d083a18542908bb50c2605821c2cb2519b21a6438184db13ee365c6ec8591134a36844ee89fd132224e42cd8e6b110612ec2ef83c91d7a0de62048f6104263e34778821c82c32cb43e4831f0dba209c572857f11262824292893b02c208ac42788e70d162bec4e9422b84560ffa1bbcd9713d2208a194c8070afe2b94552838504060b743fe40bb815626dc1464007800e2cd2056c0af045a2c9a003c26f000e2c8c05d8b25015a2cc41198b270cd61eac530884100be0ca44e3844a86532c8c5928269164e19ac3d5850301fa246410988271356210c5308a5306ee0de446a843d06520daa1bcc93f0d020c744c9861b01ba1e42194ca7112f20d6442f83788177001c593866b0f56102459880ad14c2210402f8417164e1eac530866b0a0621044d5882701fa246444583970ad220ec21984470b86017c20a80bb025207142248ae715aa086c46a878b10e626244be8328889308c447186350186014220bc4470b862cc4593866b0f56140c07e88271356210c224856908c623543c5898912fa105c5938a61107619ac3d5850302520714354887315aa0ca220bc861082e20aa231ca610ad220ec48c866b0f56086c573823107e618d432d81c50aea249c084812b0a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x330c59185010d3203942c886e50be6064c24f858f0b420b542d5824b016a132443d8b270d7e352c59684d31b5a2c943818f611de206e41378f8d1d6a17846af80b11cda39fc4fa8ebd1dae29cc2e2883d05ea102434340b59cee33646618b230a021a6407285910dca17cc0c9849f0b1e168416a85ab166a2c9c35f8d4b165a134c6d68b250e06398c020841d081200f473581a70f5a39fc2d981cf13da1d9c4fa8619003a084c6af85b71f1a02c44d88ef11d7e3b5c7748f61107a0bd434340b393120d92058cd970b11021e0f08dd9198614046b389f7164620dc3c3893111e228142c64069884e0882031cd5f19862c8c2098a1313ca1cf451d85dc80570f2444185b7106215e200fc597164500465668e8b00220b3c14840118ece007c745890305a215843a380da800f018c28f8063017202d40088b23164a021c661850116461a6466c80e50b222c9403180b91ae6025c04c8a010022001c0388e6309b6376459a8f6100d2271c20e8e77155e16bc6af874f13d2255c4fe891d10f600ac031851d0022183c59a841d155e02e405b8201057a06bc3198675117a2b944d5898d122a29bc53687bb126a090a015cb2d0f0e39ac73f89f50c3200ac1198eb31d7a3b5c77885c51d920fec1098f8d0f4500ae59a841d0896253c5b0802a810f2c9c3d5866b1082117459a841f01661a6c4e3860f035e077422583ff16c200aa031c011166a183c0438b2d00c6170c2908919016215a41c888bd104e21b44cc86630c260cbc0e28671053228dc3108a7110fe29b456a8b2712aa152413d80ed06ad02c6008860f00c6148448c8bb5010e2cb445e80b1164e1eac2fd886d0c3618d432f865b066e0f4424185ff137d03b63aa8534816322f4290860f166a2b3420e8aaf16c223344cc85fb10da186c14c862480c7021c5968011000e04243078e771ec22cd459180711cc6330c280805f164a336434c8703138e09a40728ec909a2084c7c680ed164e35243d5866b11be24f42cd891d00c60e441cd839d1222112c79780c11d6607741e983c90c6a16d405d85470a0e24242f08ed51dd20ae43438ef11079018e591800700e2398c0438cd9164a1c0c66185010d3203940768d4911be24f42cd8daf0a1a36dc593866b0f56084c7c68011021226ac41388bd09a22cb4134860f1cee3d8459a840906d604b431a8d5f0176144452d8a5f15c625e409a860f0c6a19ac4d588bd01620b4c30d89190cb6018c298413581b23bc457f81351236050c08c833707560fd422a41359cc624745938ec91b5e2cb444c8e6b0b6639fc2da87ed0c323b54774883d05ea1a1a096cacd0dd2156c38440ed84263e340038011021213447648cc31646140434c8cd901ca021c5968b2504d22cd473b843f1ec2398c02f841d04a62abc6ec8f4101da0e6c1ce89111e5e030475983d309be242477888c481db001c7318011021239dc6618501010e2c8c34c8cd901ca0f3459682531bb227f448e80710b362cd420e8aaf0d7e084c7c688bd09a23b246d7843f1ec2253c77880ed1abe1d3c3c38e6b0b6616d40028b231986140434c8cd901ca2c9419a82330e6220c479740ed966a253c778841d080a2abc7a08f8d1ec214040368a85059a3acc74588c51e5d021e00885d908121b7459a8011159a001c30780ed164e1eac33586f3022622f415e89ab0c6a021c05d85690a221a8c1ff8a5b14be06ec54e897b15fe1a7c2444109966a0afc41f40ed8022102459a822d083a22f4572882713562ce4309822b109e021c2b48b61131a19cc1ac4087904e2b9459c861311960f8c43c8673132901e638b871280c70cdc241401180222cc45918063166a147c592891100f22cd4488841d129e2d840154079964e1eac3358841083e0ffc5b0802a80d32cd41168433057e2c9c3d5866b12422102031cb35165a004405c80b516622c8c0318011017235cc05b8cef012e02645008eb51646001c0388e63198614041168e770a3e16bc6af8b2519b21a641e4874f09b627dc4f48d971bb216444ab899113ba27f4735888316a63af41bc4063964e1eac33586f31082117420f80b30a3e2c944e380630896004c57289ab104e201c3f3406387fe2d84015c8270e0100460038135164e1eac59a843f16622c8c02f82131356209c0ef818100f22c8c0038b31026a2c9c59a81df00e2330c6a482b50a02357c20980ed1222335c797839d042606047a08f8d1ec210fc75a8e6300be3b240968daf079a00ac19283171de20cd401a80111bb227f42cd83c900c6330c28083cd13fa36bc7978b2316620d7475a8e63169a29342da88310d0e20f47748ed5110622643c38db715e61a8438540639cee0e146778ced0e7a28ec48188c50266276a015cb31166a077c59180ed122205241968007166204d459387ab0cd62cd410981df030204b459180711a920ad42808d5f082603b41ce839b0ad2148441389ab087e0d7402f8a7107f20fc41588171063a3764051825f002226040d681dd011a021c04d802b014204245738a150cf608342a18063051206d4034834282930cb473b8007166204d45938b350426077c0c0812d1d922c8c0388d49056a14046af841301da3cbc1ce85690a423d0441389ab1ec210fc1ae8e6300be10540a48921109e0cd4778808d04d621e474683471bb2028c12f8087013600ac127804f0142) (q (ReplayFast.packedGroup 6 0x170c421813f01622cd4073800701ba079c2258451030e119c2b4805f0a3e14845da8409008a39dc0328b2300661afc42185c31de23cbc75a8cc30a02365c12b81e11bb2357c6b3812d0b3e13242d783c9166210fc7a089a50be607940f38f61166a078c19a84cb017210740348a710862335c0a48a610a9a20ec5658ac70fe604d435f8b311b2e330c2808d5f1ace04b46d081e11bb22c8c043890703f607e452884df0386163400a86a0826b127c2f0858113ea39fc7368939088e03f441381b112f236bc32a813513c9052679784c91d6a10fc7a08d9703c237646618b231a96064c24f85e10b0227d473f8e6d009a0bc46d78a3b104e069209fcb271a921eac530883b027e20d4028869b100e0fcc37d8556827f147c530883b0fe6078c2a68ac71596357c20985c31e5e3ad42808d9704ae359c096859f099216bc1e4843f1e82148409f849f0bc216044fa8e7f1cda24e422380fd029207ec0fc852d036105266d78a9a8287298441d88070aae0fca09fcd971b4219fc44c831f14a221442c541358c5e163200ac34f0029039e03280070162037428f8521176a0114073800701ba07940f380ce81cf2c9c530866b0f562cc459a81e30b86210c1b58135064e21840734135927e12244088657100221ac09f81c481cf209c4bc40cf8f962cd2032c05f000e02c406e851f0a42357c20480451d6a2cc421f8f411b2e14046b3812d1b42095c0f08dd90b3e26942f98e7703ca079c7b08b351646398c19a835d0b363cbc1e480cf0ad2061c2258911006a335c77880650162170c66b8eb51986140400380dd1b2e095c0f08dd91abe359c096859f134a17cc731859b079207940f38f2f16462cc41ae8b35066a102421f8f411b422ed473b8f6103c61afc26587c7160629c414481351a961eac38380e71d6a14046cb82570b3e398c2cd83c91abe1f242fb81430255039e028863f0d6a2bfc28788c101ce2612032cb271a92104c09581fb03f2194429683f10eea01941e38134819f14046b3812d166a079c0f283351ec2253c1ff8b271a92033c2098f8d1d6a14046cb825703c237642cf89a50be6398c2cd83c91e5e10fc7a08ef10b8604ac3e486f303c60ca20a1ccef0b1904d621f8f4119862c8c2098a5110461d846d785850eea0bda095ce631d6a365c1cb404584de2b340f281e7166a078c5918335026a15a422580350c1e04f45938361083a050c0f88561008a036c0e3812b06ce135a09ecacd0f5619ac5ad8933027a21a20a1c6130c1e2b3445e832100da198c32e4135959a2cd44a783ff164e1eac3358b5b0c36235a096ca9105690376058851f01620374116815e81db0f7c490856910750376058800703c6147c29080dd164e2cb43e485c30de60ca206ec0b1176a148428f86150c262cd420e816081632c8c00380b101da04d410989ab16622c9c33587ab03ca079c5c28b25166a078c4e383351222182c18b83ff127e11dc000841f09f2122432b8841025a2aec09f88d301ba05540e24135800e2c8c05881e301da2c9c59281e503ce2d6c3078635164e19ac3d58acd0cae2cd44e383350eae0ffc20f81731082243452540ed800e02c459181e503ce02e459240d999862c8c6af874e81732cd44e380b881632cd40588cc30a023364591869901ca1644372858f0b42001c2f982d5165a134c6d68b250e063d8418782bf138e04241168eb5164e35247978ef11b2e1eac335850d0b1615b453b85ab079202dc6ec89391cda16fc2048f41087e084c7c6858113ea12ec7318503016902de59a81eb079502d64d586f3104e2b9440389230afa091a058c0b7016a19ac3d58e771986140466c8b230d3203942c886e50b1e168400385f305aa2cb42698dad164a1c0c06c8d490a1a36dc204843f0de6084c5728d5f1f1a365c05888430a061284403873b035d02c675a8e630b360f247788e631e823d842b68a771e5e3ad44418e6b1cfe16044fa866d1d163a3439680b080e7276c0ea807281b32c8c05b8b25166a271c75a80b51986140466c869901ca1644372858f0b42001c2f982d5165a134c6d686bf083a10240768d971f1a36846af8db70e9e279453b85ab0792036459a81e303d607a43ab861e81b3376449c8e6d0bae16fc75e8ef108123d8410e40b7965a02d4592800703c62c8c05b80d8825b21ac05d40d98c1e1bcc0898acd0cd61eac26a86c516b604644a181af0e9202ac28e8abb084a184c52d8a5f1006207421a80d915fe1a7c229894b098502de59a89c7016d03b6379846b13961e3c56e839f16c2147446540b988961f2a05bcb350812183c379841d0cd61eac0f18b5b023206bc31a851d084a0cbc4a78b6105861c541368050816b39dc0038cd919862c8c280869901ca164437285f30326127c05b80b5099202e475a85e10b1e168416a85ab10f62c9c35f8d4b165a134c6d68b250e063d8477881b91f1a357c0588e6d1cfe27d475e8409043902e600380b704de02d673b8cd919862c8c280869901ca164437285f30326127c2c785a105aa16ac59386bf1a962cb42698dad164a1c0c7b081e31cc602d42048e6b044639fc2d98d971bb2084c6af8a130ada2d4c7c68ebf0c323b5c2e280ed1b2e2cb42698dad1ec22b3426884d50dde3ba450085e71dca0bbc17a80b881db012c53982ef05ea02e62668ef1078902de73b800719b2) (ReplayFast.packedGroup 6 0x16442e18b3f0eee27f42cd8cd711c2209c4d5817f112a36bc5968f411ec2084c7c68b37087e3cbc1238225048606bc338822a80d700cc59285c3167e335c6618d491e823d843d588271356084c7c68ef104d6084c59b8033164a170c59f8b2d19863d043d588271356398c2d4835d020e020c040808503ae1a74426898b08e2193444a804315860c5c09981e104720f7c149823d089605cc0468459159a19ec07b833f00d62a32099c9ab1abe209c426817f112a1a747978d49056a1e6c2c88b250b862cfc3bb8daf165a111c66b8f610cd61eac1098f8d087e398c6ec87e500a227f457d87c50b36091c5a1863b158e096c2b481730805041e1098b3700662c942e18b3f165a19ac3d58827135604cc12f81e1020e234c43985bd0af6203c27487850f0225cc0bd813d14e2223c2c1813b0ad2294c587413b8c2619ac3d58827045a28e4289850f0276056a09ec17b07be100449085690d460334325828d1596268a083c133164a00cc33587ab104e26ac09e860f020e233c42587dd14e20a4c44a819f15f61e5449086a302f210a40668519051904f630d8d4919860ad40198b250b862cfc5968213166e04cc6cb8da10472078412f879b0b221ddc6d78cd71e8219ac3d588271356398c2d48ef10c6a06bc298867102e2357c4708805052229c44478223045a091406682a5051a04f446a85150906275425480fb02b2106c56a8950854b084c59b8b250b862cfc59681e10cd61eac41389ab019a237450181c50aea03ec49342919abe3cbc6a48f610cd61eac7c6843f1242009c0e08513019a074c4ed813d140a3ad4038818484d72cc47598acd0c1e16f431a80a7109a262c44a81730525029e31a84d1159a3cbc6d782b50cd639dc21f8e630b520c8430d85310ce224cc6af88b911c224f42cd813d00e20264053425b8ba60a2432982e2848f39dc731891d1de205e44e485870d2621ec1c2424383461c3a116cb250b862cfc59688271356297c52d863b041227bc4074223964a05f4245857509d1082659287c50c76068c51e41859d9203d2099c2131e5e352466182b50f3616440198b250b862cfc3bb8daf165a335c7a08f61135639dc7c6843f1cc616a47788dd913fa357c2cd818511a621cc2de857b1d6a13a41e4838519da1cf4099862d12063b244ed88c4830b352466b8b250b86357c47082b50f3616440198b3f0eee37644fe82131e5e3d047b08f8d044a186c73185a91a92330c15a879b0b2200cc59285c3167e1ddc6ec89fd0b361eac6af82131b5e2cb42238cd71e823d843358635150206bc0288afb0a6219c413187c5041219ac41389ab1cee3bc4538888f0446296c0c285128447398c48e8f2f1a923d043358f8d087e088c45c81551cd639fc2d985db070a186410e8ebf1b2e046415b84871b85082629881710ce239dc731891d0b52166c6af8f2f1ec2209c4d58f8d087e3bc40e089210a2603340e98767140a21ec1c28acd117a11ec104817484573b2457d8b25088e2cb441389ab1cee3bc44b5822b12d603ec1548a011d6a2312115c48312ce22f44468eb51456231449285751401089673185a90b3639dc21f8ef10c1e3ad41e4812a844722940d18a0284432cb46d684d30df1049673b8cd9164a2bf4092858484231e6c15a83cd13fa3364592858f0b2216841d980f50f0e0494156420d8c26143a08fc11f09a62012105ccd91abe2382084c1091271080640586570c6a186c17341fb8232202c38d863500a107e61ba84dc83cf2cdc30581ad058e05a422c82110e9612220efc2170626085203cc66b0dba1f943d58acd0c1e1bcc0898ad30c7e156c03c825a80af2c943818cd90e9e015a0eaccc30b1906c636e81b08387008443e899083631f245a341a5960a2aba0c9ccd91abe23820c3cb33006e18ec0b0418180be0e1a0b0c85710ba143a059cafb0165057e36e87c90c050526119835d066a0ebc0d640b199b22c94058814882ab14046b3812d0b1a1c2c1f2414b8cca191a0a4c125095d050e2d28aec827f06b42258147028904d64d4897d12e10426156805681eb16ac01a83c90415018e6af8e77009a26c40108e771362018c0438a4080eb330c59180b113ea01d425740359cee127c01a40e78b360f2206eccc3056a104c4f4899116462cb42698dad164a336438180150e9a175a058ce6d1cfe19b2056c099136101d6043802105ed01c603880748153365c2c440a7943600aa011cdc501ea370a010c0230042242204cc09701322802043c0a701522802038c6d9054901a6735859500cb2d4c0154045962a026429540358bc21fc44414033800e2cdc55e86eb1602234427b40158ff639b2003c0b10a3e2cd406e8007002a2a7c1f5843300be02c421f803301da079c0f2896508ce078c2b4844b015a1144200888b110e22241168b270f56170c0eb8b23138e0b7c16d833d071208940a581c50c52030c310814280672cd42198a9f1e5e079c0f289650896061c1f58f41198614046cb825703c237647b08b231cc601c41878109045a271c01a8b311d6a2c9c6a48ef119ae0d7415a8b4d134a17cc6af86510b36104c6d7867f079239ac441858113ea12ec0268af3099e1a8439a4015800e03740738451030e119c2b480b10a3e14845da8d5f0812011466185011b2e095c0f08dd91ace04b473b8065134a17cc7b081e31de2))) (q (q (ReplayFast.packedGroup 6 0x26ac0738213166e213c425806b138e19ac3d582690206084c59b884f1e5e35243cd8cc3056a16440358703010a3364286895711be3d843d58e771f1a398c2d48ef112220ffc20c809f1d6a04c40f0823907be365c1e1823d0862162c2478a8d1d92047c40d859b123a17841e48ed50b7220c4343883d16e23ba2098c2130f56213c1ff809f1d6a3cbc4258d490f360ad42c8850d12ae3d047b08e771f1a10fc7318ef11bb227f42cd83c9026218d46af83851b5e2b942be8790826335243cd82b50b2214344ab8dd913fa084c7978f610f5639dc7c6843f1de201446af83851b5e2b94379872f0f22250a081cb31159a023c1ff8a630401039e5968ae50de6250c403857d1245035e3268d5f01ce352410980f716623acc30781030de6035a081c4d104263e3421f8ef100e23cba073cb2d15ca1bcc40380e71662398c2d48d49056a1c0c66c850d0f3616444ab82210b363ad41e489c71ec23bc479781031bb20dac1cd844b04da104400941039d6a39dc7318d490f360ad42c88957044224746d689910fc639ac448858081cf183c06bc2bd035d01c615a87031b5e24f47b08e630b5201c40c240a78de622aa047c84b0f5615a422581dd128618d4298867502e2023a04fc66b159a13e4482849a810b01ac01987ab104e26ac10985c3088e021434e884d0a36193444a809f0cd61eac566854906d6126c32b88f90c2604c204fcb3101ee2cb43e4857f0f4a0f0457d8452810b01ac4e380330cd61eac41389ab04262cdc04f806b0066209c4d580d7010a029c1098b37109e212c4e387ab104e26ac48881e107fe1dac529888f0462250c31a81ef020605ca053cb2d11261b32042c03300d6035c6a4879b056a164473185a91abe104c042861b0b7a3ad46ec82131e5e3d047b087ab1cee3e3421f8e631de2029c6cb80511b4226943e4880501ce04aa042c827135604cc1098b37109e212c6a48d5f08263764035879b056a164473185a912220ffc04280a71096021475a8f2f1a921eac6af84131bb21e6c15a85911e823d8473b82131f1a10fc7318ef100a21f243bb89fd0b360f240954133965a224c366409f96622b3430785bd0642186c31a85310cea27140b88269011e027c326836a826315a42a141078f8a18140d18a58813f16f430d860f109e02141ff408f8736112c305809f011e081422d855e82070c5c49f40d7888e170c41389ab0426193444a80f7165a224c3e4857f033e25b430b83c10316035c22940f7966e24441b540a79d6a084c7978f411ec2209c4d58e771f1a10fc7318ef10d36201c6cb89a513fa166c1e486cd02550216531866b0f56209c56688bd0b7a0c8447989330c6a14c450a8855105901ae01987ab104e26ac1098b37164a170c03581e30dce1ba44a1864d112a05fc04281d7014e376448d877b014609ec407836b16620284006844a814f2c942e1806b0dd21b9c4a187ab0066209c4d5889502fe021434e851b1a92335c6af88e10426223415a879b0b222cfc3bb84471e823d843358e77087e398c2d489fd0b36029c50f8bfb143a03dc731891d13563e347788f2f0cfe39ac2d9812b117a27442a440f7966222f42a48ac513320fdc49689830ef20aa43378151029e14d2053c033164a170c03586e90dce250c3d58827135622541098b3703c62cfc6618f410cd6029c73185a91a920ad43cd8591164a170c59f877713fa166c4d588270dd21b9c4a18d5f112a36bc5968cd71ec219ac1098f8d087e3bc4797824701ee2b342a4898311f618ec2a140f79e5e398c2d48d49056a1e6c2c8877713fa166c4708e771d6a0f2409540a796622b3445e8549158a260c0bc87790f1a18ec0508b2d1266150c07588f911ca12540a540858dd21b9c4a18b250b8626ac30d8919100e01dc30787dd0ec6067c57d877902f210a43378b3d133a268406b8275094e145c45b828d0d06117409881510c8501ae0198b250b862cfc59684470cd61eac41389ab04262cdc035884f05862e54162864d112a05fc3058ac3066a0214051836b0ad2029c34e851b0452010c0998b2506ba0c5c046853301ee026c050810309d21f140be86270d060b84144810682672cc4566854909360cbc0a087d8814f084c59b89ab104e00cc035884f0c9a02141b5856901462b0c19a81dd058a2c942e18b3f165a0b0c305888d112a335c6618d491e8219ac05383170a6604cc0508781101d04ce0518b250b86209c4d583170a66028440785830f06201c29886711456055c49380fb0389029e7b082131f1a3bc45988eb30c1e029a083c7070ba502160358033109e2c946af85c319861eac73185a91bb2021434e851b0fca01445928447104e26ac0bf8afb0f8a25ac7318d49056a1e6c2c885c3167e1ddc4fe859b19ae23841098b2d112a36bc7a08f610cd63e3421f8f2f048e068c5a18ac71d921eac77886570cfe122407a875b1d6a22f41fb40859cc616a46a482b50f3616440198b250b862cfc3bb8dd913fa166c0358213166e26ac413884f0c9a2b0c19a81dd19ae357c47088951b5e3d047b08e771f1a10fc778861b010a1a6c31a8807155601dc307877f01d63ad43608f2f07920dda042c06b04262cdc4d588270066213c3268ac3066a37645928d5f058a170c59f8b2d0586182c66187ab00a21a1457d8b250f8a098c0ee861b1cc616a46a482b50f36) (ReplayFast.packedGroup 6 0x3841e28ee51da23af43f689f50ece071c2f6408f91fe1c22042cf41011e212c4278213166e008425a8ba5096e19ac4d58acd117a029c596806b164a271c0548d49000a052405c869b0d6a110404286488173398c2d48dd9014e084c59b84b7117a330c280884b00d6336434c80e50b221ddc4fe859b1d660f2473b891d164a1c0c3d58b2d1b5e13445668f610cd63e34778853f022625844e785310ce2357c29b8a0102aa178473585b71cfe27d475e8ed71dd220f42b280e1078a3b947648ed081533d04040408f811e2b9437989430afa1e42047c84f109602a44e38b3106ba084c59b8021096a12dc3f28ba5095612c43d5882713562cb41f68233011e352402087370f8e27c4583814914e210ac14281ef02d207940a2813f100e0644318805f00a6223c0da8315012229e405f83550929023e3cd8213166e008425a84b71bb23d846af8d67025a104c2c8877713fa023a054cb3104262cdc01084b5096e1f946ec8ba51ec2209c4d58b2519ae170c0d88b470f321ef45698d5f01ca234c43985910eee330c4fe808f11c216346a48cef0e7a010439b89f10bee1a0c56c408f9d6a398c2d4859b07923e3421f8ef11e5e021a044c66b0f56298c329864b0c26210427440879b5e3ad473b8e631b2e19fc7358883114502161448810800b079400240819cc616a41098b37004212d46ec80a7096e330c280884b00d6336434c80e50b221ddc4fe859b1cee24745968b250e060ab46d7850d1b6e226473585b31cfe3d8433587ab0102202c31a408184262cdc25b8cc31b5e134442584b51bb23e3421f8e631de214fc08989cf0a6219c46af85db0c3216dc7648ed51dd220f42b285d5118e3d647a487ef1e5d01ae3f285c30b7a2b4a010c213166e102433588271356084c59b8f410066008435f8041083a01ac0f186e70dd21b744a18b2d0c9a22541298ac306c20dac6ec82c3066a15a404082691222030410c8b31159a22f430782d30ec60c2c48c8089045211a435e84ef05c10206797882713561b9c3748943111a357c537817f112a1b740208f610cd639dc1098f8d087e398c2d48ef1164a335c2e187991ace27dc2c8877713fa166c0408b250b861b9c37489430cd626ac45e860f153a0c843b18779045218e435e847a81032cc475a83c9010a1a7427e822919861af4095858d147618bc2c3861301022b2c293408586ba1b7466b87990b221ddc4fe8b25104e26ac37386e91286357c44a8f6104263e3448c8077100e330c2b1822505c2163418882f680d7008435f80331e823d8441389ab1cee084c7c68b37087e398c2d48ef1010a008420e80410d7e00cc7a08f610cd61eac41389ab04263e3459b843f1cc601ac01086bf00663d047b0866b0f56209c4d582131f1a2cdc21f8e630b523bc445e84d10c1e021c566841d006619ac41389ab04262cdc427884d15ae0a4c3e7832f111e02a44e38269011d02a630788bd159a107433587ab13562c942e1844706420a6407582230f8a18f414487c705d6236c45985370d61021e3268895111a05fc21e8ac306c20dac5378cc302f2260c16182c5066a357c280860b03ba3cbc6b382530c6a27dc6ec8051010e1c0c48881071d6633643a78ec903f619fc49e80f4810f098c2b488bd1356084c59b8b250f8a090c154848280d72cc41ae806b0c9a2254446817f15860d841b58a6f05860b1419a85691222357c30581dd1e5e2c9466b82530b861e646ec8b3f1ace27dc0438b250b862cfc6ec8cd70f321eac04180950d3614c43388a8109b2098c3b4822a810f021c34e82290fca136435e8afb0ed20204456822316ea0b82043c7990b221ddc4fe835d1ec2084c7c681af00ee201c2b1822505c20c4417b81d4810b2cb46d684d315ca1bcc6af8cc30a02359c4fb85910cc202145988eb506ba021c3268ac306c20b0c1628335011a3cbc04f80c10b62065c6ec8d970d5a27f46d081710b36264426383c91cd6220c3a7856a813f2c942e18250810f2b5c0698943073a077405c40858de6209c4d580a7057a0b4c54e889502fe2bfc06b40818c762d9a035c41d008200cc41389ab04262cdc4278ad705261f3c17287c71222223c456899711620a2459287070b86082440780eb0af60a644a140218066209c4d58213166e01ac01086e70dd21b744a18b2d0c9a02046a48033104e26ac01086e70dd2250c6af84130426193403586dd165a0ad43cd85910eee36bc7b08e771f1a398c2d48ef109a20b4c54e891b13fa166c0388eb3079202146cb8da0810b36dc44c868d1cd616dc7648ed51dd220f42b287a31b2e21da040cb3112220daa038cb3715862444119833507bd008603587031a921e6c66182b50b2200cc7b08827135639dc1098f8d1cc616a4778808519b214344ab809f010602042e5869d109a13f45ac889502fe29bc6af80211356027c6af882700662d64537884d112a19342e5869d09fa02040418d49010a237c0358cc30cd61eac109843f01ee2cc454e869315f605e403885eb023101c659884d11d66352466c8f411f1a3bc40388f2e80432cb46d682211336134c2cd891d1cd639fc2d980d71d6a220c10e8ebd0ffe27d40108087078e02a206bc66b0f5626ac56688bd153a1a4c57d81790d3e1c4c47483e8813f352404288df19b201ac66180331e82209c4d582131f1a2cdc21f80d7104e)) (q (ReplayFast.packedGroup 6 0x3d8425a8dd91f1a3bc475a8e630b5233643cc8d9704ae330c34c812d0eee27f42cd83c91abe1d3c0438f2e80d710bc145803880c3000c36e843f04263d8401086e70dd22cdc25b802700c2250c25a882713563e3477885c3088e1e74054896f119e1a7427e898b0a420f6c2388a6d112a12d46ec85011abe359c09685910eee27f40bc80430f8a2cc4596835d1d6a36bc25584b10f56209c21f8e630b523b2403586050cd60a2438384291686068c4cf8ac7124a14a41da8189012611ca035c79f1b2e0c5418c831b1b4208544ed8db7120e01aa030c943166e12d425b882713563e347788b2519ae170c223879d015225bc6af88cf0d3a13f44c5852107b611c4536889502f2330c25a8dd90f32359c07285910eee27f40218b3106ba3ad46d78b2d1cc616a476480610f3e22a418d831105ee276c0aa806b81ea3cba030cf2f1d921f1473185a905120a2c38381a312d603d40aa8cef05ee17d40ab402792860b4c54e400384262cdc01084b51bb212dc7b0866b104e26ac73b8f8d1cc616a477887e5010a00dc217806b16623ad41ae807909a62b9437981b11abe201c1438b2519b21c0c4e387991ace03942c880810b92247c5a281af00ee0a2466180010e9e1c2c4ab89fd0b360f240308dad132239ac44180d31d7a3b5c53985c5107a159476483e912461aa40138ed10142098c0098645035a0d7c50081c502d6365c5368a6f145e000c36c86ad00ae156449c874300fa05dc1e2870d05ae065c04782ec804f3bc40358eb504262cdc01084b51bb201e40d88cd90f3212dc6af8d6701ca16444d587e50de6201c042842f16620d740408cc3164a1c0c3a7870b12ae27f473180611322220c2d4859b079236b473580d31d7a3b5c2e28a73107a15942e481af000200dc413891f0512271c57284d31ec239dc7c68ec912463b440508013035a05ac0138d9700ae24e403e83c505ae159a047cd49037901f60258ee5136202644ed4013966202340098325089a0cf2030c06b1d6a398c2d48213166e008425a8dd900f206c466c8799096e357c6b380e50b221f943798807010a10bc598808119862c94381874f0e16255c4fe859b079217240d78001138e134c7b087ab1cee3e34778816f07da08cc30581ad0c561ee42a98061003a06446cb8d490b16241c73588831cfe16dc05f8ebd1dae29cc41e85651d923b44772807c81032b944a1857d0b5901e60358b3106ba021401b8213166e008425a84b70fca2e9433587ab104e26ac59683ed01022cb4035808504262cdc01084b5096e1f947c6884b00f2023c4b488d315a5023e5d28b310f5612dc59683ed1b2e213c76488c31a921e6c425816f1b5e3ad421784b51bb212c47b08e771cc616a4778808f138e1eac25b8b2d07da12d43f285c3168e181456983870bf2042c541842d089a11840cd408f99b2064c12685910eee27f42cd83c90faa154c0138f2f0cfe39ac44188771daa3af42e28a731da220c441e87ef0ace0f147728edd1dbe00741a9834d03a2115a03cc213166e2e9442788c310961eac25b83ed085e00dc25a87e50cd626ac59285c3088e1a14569869b080606042a988d310e615ec1438a6309d202240bd8ac7159610842148137134202f403c40818b9202a459289c704660204467880711aa2b4c31a81ef0a62031c0a481ad066a28bc142829b111a0e8c02f898101760f4c17489d708b9020659689c707da05bc21788271356020434d85310ce228bc518835e810306bc000842d01420e34516888d00be093a03cc517051901ae042803704262cdc01084b5096e1f943358827117a183c03587ab101501ae0d786350a6219c405c8e630b52084c59b8021096e2e9425a80850c1e01ac59287031bb201e466c8799117a330c34c812d0b221ddc4fe884f1186352459681931b5e14346db8899014e084c59b8021174a021442788c31a9212dc3d588bd159a00dc33588271356020404782870d3614c41ec849b11ea24b2053ce771d661a34268859b123a39ac2d985b71cfe1eac56680370fca3d843358f8d1de2022c34d85310ce22b4c6af85db12c23af429b8ed714023ba441e8565048225fc0e280a7136102e65178a3106bd029e36c84ae810b084c59b8021096a12dc3f28dd91ec23e3421f8e630b523bc47a08085014e3ad40548b2519b21c0c3cc8d5f1ace039466185910e9e1c2c4ab89fd0b360f2406b80a71d6a398c2d48213166e008425a8dd9096e1f9404280a919b21e6405c8d5f1ace03942c889ab0de6330c59287030e9e1c2c4ab89fd0b360f242e481af0002209c4e38b311e822e947b087ab1cee3e3421f8ef107da08cc30581ad02d205142f6819100c235246cb858b113239ac4418e7f017e3af41558f2e81af36b44c88e6b1106034c75e82ab1e5d034e73b8d9710ed02fe73189f50e3a049205cc213166e008425b84b50fca02140548cd90f32029c75a8f411bb23d847c6843f1cc616a47788cc30d3204b42c8877713fa166c1e480d9010e3cba054c5c90b861e744678ad2814f084c59b8021096a12dc3f280850b92186c6ec8f610cd61eac41389ab1cee3e3473185a91de22b3445e84d10c1e01e4562843d035e18d45968daf19862c9466c85310ce2357c1f685010d321d3c3818171025a24f40aa859b123a39ac73f85b3011e3acc36385b71d923b54774883d0aca) (ReplayFast.packedGroup 6 0x3e3459b843f1cc616a46d788170b360f2400884b51bb21a9c4418e631cd639fc6a58f411d6a2c9c35f8ef11ec23cbc1558ebd00e9004637389c50b86008400182590cc6273c04a808b01060014598835d164e01046a588271356084c77880331ec2004456587af0c220094427896f0c9a22540ce821901e6149c1448a47092e1e7a012c9cf164e107402088270f8e27c41498289132e223c2a188b3028100860018259139e1b9c0028b31164e10746a588271356084c59b8ef117962bfc5828afb1ec200cc0088ae50cea18cc04f898d146e2c2c3bf8a7114da1c6452389110cee213c2ac8885112900460f78b31166e2cb4012879b0b221ddc6d78b2d1abe3d045988eb500821afc73b8f8d166e10fc73185a919ae23844f488170b360f2400882c3058a182c79782531bb2365c4114011939e107441389f10526265c14c888f044622c410480ea800b000c593841d1356084c59b88bd0c1e00142178391005626ac0018b27083a22f4002842f04262cdc1c88021164a271c3818cd91a961e6c0d28cc3056a164401b84d100821afc4138e771f1a398c2d48ef103de1b9c3318d5f082627a44ab84bd11de166c48e802709a62b9433a863316161cdc7b084c1096a213c3b78dd9087a281c7358d97020a004408c8e7f0b660bc447f88e9136227d43ac8eb3125e179413e86191dae1c8477583c505de16dc6d682d70aca12ca015c1130981009e2178b2d02de09a434482c3066a182c19940218b861302002c8bd00062c9c20e89ab04262cdc00286dd057a00840018d4b0f36001412c85911abe1b742698f4109a222f4593841d00821afc41389ab1cee084c7c68b37087e398c2d48ef115fe2c1457d8f610066027c4e3802713562c9c5828bcb15ca1b7445e841d104e273c33a86330cc6263451b877114da0a4c52181bb06ae1d0c08c4027915610f4446817f12f6330c5b0869f08260e6c4f485b11e5e255c6ec89fd1b2e036c2cd8a5111fe23a44838eb30a4a39ac0158e7f0249008601386750c66198c4c68a7114da29bc38c884f04f6269c21e876f130629aa002cf4109a2000c6a5879b164e1afc1098f8d166e10fc73185a91de22cb401082b50b221ddc0028eb3005a09846ec89fd00ca2cb401080051d66398c2d480031a961e6c66182b50b221ddc5938213166e00b41308dd913fa166c1e48daf09a21afc73b8f8d1de2357c2098787110616dc0348663139e1b9c0018021005a2c9c5968213166e098445e8acd1356170c22388e712e6182446d897b13060ef4144854280d302c475e8ed71dd220f42b28061078a3d840704065804e3d842fd88df0f0e3cbc0c240619dca3b24768402d917a2b34593841d1356084c59b8b250b86111c2fd88e7154225cc46d86e7139e198c4bd8983051200b425a8609077a150a016cb250b86209c4d580330526150c31d888e800b22f45668003164e26ac1098b37000a2c942e184470bf6239c55089730ba2236c37389cf0cc625ec4c188eb0a860cc419c8495077a0b1c0f086088043084c59b8003164e2cb40108b25000a3acc1308dd91ec23d042688f8d087e3bc4661802c80a7108c56b402d9e5e398c6a58b270d7e3b241084005938e2444002814880433d845828daf165a3d0430784d10006352c3cd8b27083a1afc41382131f1a2cdc21f8e630b523bc42fd802d1d66014c596802d1d66000c5938213166e2c147b08daf1e8213446a5879b0d7e39dc7c6843f1cc616a47788d5f04b216443bb802104c237644fe859b0826365c3c389e51e5e39ac03240218006352c3cd82590b221ddc6af8663139e2cb40168eb3164e084c59b8b0500663d8457d8bcb1b5e3d0426888bd159a107402086bf104e26ac73b8f8d087e398c2d48ef119ae238440b859b00c2198c4e78afb160a2f2c45e8acd164e107441389ab04262cdc427895f06c20a4c221806d111e0a642b082890041018621e830b112a22344bd8cc30c762d84149839b065e0b1479785430c160a24129879f1bb20c443c382f700d1014e190894303ae262c6af825916c216443bb839b0826182c79789e9102e094c6db8dd90b263b2407a402d8bf6000c5938213166e2c140198afb1796183c45e8acd083a010441389ab06ba00b40018b2704262cdc0f780250cc6273c1ae8003164e2c140198afb179622f456688271356014c33189cf15f62c145e588bd159a107441389ab109e257c32482930512223c14c847f0041014e21e889512f623ec31d8542805b0c844a181d7131610f444a864d16c225ec47d88eb158601c42b4839b092a0c5c31d860b0a86117c19c81a90f3d00964e381488043150c245863a8007084c7c68b371de23d8401084b7096212ac5d284b51bb2000c0f186e70dd21b744a18b2d1b5e009c5988eb500c210bc0b78025006e19ac41389ab0426170c3ce80a9102625bc467898b0a420e0c508889508b205e42938543090a297c222880c804b2c9466c8a9504d21e640508ec91b2e095c03b85cb0d3a13f46af8d6701ca1ddc6d089fd1b6e01e413489db00a600940d0802d03b201ca03ccf2f1cc616a42cd83c90b6a20c466c87991ace039459287031b5e2cb473b8cc30e9e05543468e6b1daa034c15140778dba2cb437386e91286209c4d58919071a28b409c888c80c33d040308213166e008425b80030dce1ba401386dd087e)))) (q (q (ReplayFast.packedGroup 6 0x26444418dad0036357c2d4859b0792134c3818b311cee3e347788f610046031c3698cc301ba365c484874d052e3af40258ed714e60bbc2e285651d920062011cb27085e107459b86891ec239dc73184b51bb2352c0d281930d7e336412689e913223ad43cd859112ae27f44418dad0036357c2d4859b079224742698391004212c4598835d13563e34778881300563af4011816b0d5a365c0e5881913ca007417c4023966e0b0c36e84b516620d7419a80c1011a03c4011402d938e0e44010835d0082209c4d58b2d029207940b18b2d092605bc1348a790ea601ac02f879f08d22252013c01f138e084c59b8003164e003c00884b51bb210740d2842f000a2cc41ae8eb51a961e6c35f8f8d1cc616a477881ef0dce009c0a48d5f04b2006c2698dad138a16447b086890cc233640c982c3066a27f44f480c1011a166c4c880f10792220c01185cd1986007420340239e5e357c75a8f8d1de2150401582631d7a126476b8a73003a171441e82b90fde159c1e28ee51d923b4200fc213166e000c593800f002212d46ec8391004210740d280051d6a352c3cd86bf135639dc7c68e630b523bc45928cd7049a16443ce8023164a170c0018b27083a084c59b800f034a0e4401089ab1026335c00884b1085e0014598835d008223f435f8d4b1de207bc37389c50d1200b419a8b1b02be023400f803d034e03bc03f81cd00dd00b675a8b3707222cc41338dd90f3609342c88d5f11c227a44ab89fd1cc61e1c44185a90b360f2473b8e6b1b5e365c4f28b531d7a3b5c2e28a73107a15947c68f611e5e1fbc2b383c50096018a011c8071abe14844708f61013e27a45968daf0eee1e1c1578e6b1106166c48e8d971cfe16cc797802d00c63af40258ed714e60f1417785c5149d008642788c28023084c0d58b36801f001475a8b310006352c41389ab04263e3459b843f1de23d04008800f15ca00840118053135621344a188070afa248a029c0250326014c73185a9096a37646a5879b04b2164459386bf13d2255c4fe859b079212dc4e388271cee10fc1348233029205a40f285ed002e04fc0e786a71e5e27b473588830ece39fc4fa8ebd1ec20aaa029cf611cc612d46ec8259164e1afc6a584b7032627a44c88eb50f3616444ab89fd110616a42cd83c91abe3bc40158ebd05563cba011c213166e000c0028b310022003c01089c704b2357c36e8f41164e107441389ab1cee3e3421f8ef10066014c032888d02fe22541cd8911089629bc2d88f2f011a3764457806919b2170c3e4802315f61502034ceb51cc616a46a5879b0b221b944fe859b079236b47b08b270d7e23844f489911cd6220c2c08b531b2e2792015cdd901b9009625b835d164e107402089ab0b86057c3ce803d034e131440380910a4201fc300889506221e7a011cae50dba1f242bf86150d56122c560402186ba2c9c20e804113562c9404f8b1b0b8614840038807096e239c0af801f0be1003e0088f41000a2cc475a8003164e107435f8d4b135639dc1098f8d166e10fc73185a91de22cb46d780210e06271c48882610292376400b8169001e365c76481471e5e008c41389ab04262cdc582803300a619341b5402380ca12c425580231a961e6c12b8dd906ba2c9c20e80411cee398c2d48ef1109e2c1c4f884031ec210ac0ef82590cc236844fe8db70b36241c1e48e6b110603d41408e7f0f2601a2011c0251a961e6c12b8b2d04d236bc59386bf104e26ac73185a91de2357c12c85ed0eee36840e681cb13fa36dc00e802b003a0d744138e630b52262c2908f6114e2225407a824f120e043c0118215042e125c1a481f48057336447087871ec203d2012c8070f3a2d1466c8cc311be1b4c126893d12123d842cd891d10f6083c589821e80433d040028eb500062c9c6a58e7704263e3459b843f164a335c0158021096a398c2d4879b049a16443bb8dd913fa166c1e48daf0d7e3bc47b08f2f1abe23843c38e6b110639fc15580751d79008601580031a961e6c66b824d0b221ddc5928daf165a00447a0800516623ad4593841d0d7e209c4d58e7704263e3459b843f1cc616a477880331ec200843ce864d100e10046af81d71e5e0b0c470860b13d2205c129859b1bb20f240124069916a3af2032c8271356084c59b803300a62d84446402d99ae09344708787164a36bc03a4021964a170c20e8041104e26ac427884d128600843e389f105261f3c40388730af62b2c1448997111e160c36f402b8006352c3cd8cd7049a16443bb8daf165a00447a0800516623ad4593841d00821afc41389ab1cee084c7c68b37087e398c2d48ef1160a2bec7b08033004219342008d5f05860b14470860b1e5e27a440b82530b3637641e480259b2e208a010cb250b86107441389ab109e250c4f882930f9e15ec447880f116222b410440119e82001475a8b310006352c3cd8b27083a1afc1098f8d166e10fc73185a91de207bc3738d5f04b216440108011138e05245968dad138a1b94269867519b226347b088e114e21c644f482c3044236dc2cd8f2f0792009425a8dd9120e220c1558ebd01b9009659684d30e06084c7c68b37087e3bc42d88dd9120e09cc6614011939e1b9c592801115ca19d42f787c910662572008c0031a961e6c12c8591164e1afc6af8cd711c227a44ab8b250042001475a8e770426) (q (ReplayFast.packedGroup 6 0x1f440da400d801a115a00cc29f06ba01740938475009e09543a881ad023a0cac3d4808d007611f40c14017964e084c59b8391057e10cc201840d0c6e12d425884b7015e2cc414f835d0f5601744e38a650a82059c0b5875104c603040d681dd011a18d44128255023a048401d806e80230d2c5938437165a23b457286dd015e2cc41ae866b0f56017415f843304262cdc1f787d5096e12d40d8849d0c82298c41487e504c601ec089804f100e2d3441283b8801b0d34184400984262cdc00189df000a000c5938009164a26bc1098b37013e06c40034009965a2c9c33587ab164a170c4d78213166e0e441a582bf0866003434d869d0c6e100c40384b70362298c4ff873f0022098c3088919104a054c28787070cce284450b800902ea21040b24011892605bc59380af16620a7c1ae8b2507220d2c15f8433070e154c02f805b0c1600e45418b4d053a028402183cf09da148c52487c50f9a1b6c293817706f900361098b3707222c9c0578b3104ce0d7433587ab0b860afc21983ef0faa12dc0d883ad14c61834131807b169a00e2002c00304262cdc4ef8b270006001400686f315ca1b7438180af16623ad46a4879b1e820c3c1098f8d166e10fc73185a91ec2006425b8ba5096a06c43f2820b1bb21bdc6af88071e5e164400b805d138e0afc2198269046607f44c781ad02220c5c0008285054226ec00881ae802f1b944fe859b079236b466c84d31de2330c38589911b2e39ac4418057002e0aaa00ccf61164e000c00686f315ca1b74269805d138e02bc598835d1a921e6c33587ab057e10cc1098f8d166e0dac4908a7b0ad20e6c488844b1e5e36b42a581dd011a003c5228613105a1b6434e86351abe201c5528d6719b227dc470859113d2198411080191bb2099437e826d0f021acc42440199d6a398c2d4859b079236b421f8ef1132239ac44185810a0a365c4f2401792721db2008c57d1245003e45d8526801b084c59b8b27015e2cc4596823304d2244402e89c706ba0afc21983df131e013c18b81ad050a09fc18681b5013a011c2268048800b2c9c1098b37164a26bc00281b10066027a002c005164e3d846a48003015e3d0418782131f1a2cdc21f8d5f001a12d475a8e630b52335c126879b0b221ddc6ec89fd0b360f247978ef1003500360028b271ec22c942238b2d0b8626bc3358f4100060afc21982131f1a2cdc21f803308022b0c1b589210ad20e6c00b800d0d3a201c3ce8aab11020774439857b0896022440784eb00b62b2c008400d8736357c5968b250b8626bc66b8b27015e2cc41ae87ab1a920c3c15f8ef100f6144c17d8b4d001e21344258943001a2a02007c81312da201c0eb844b001e028c00c400f99863cbc470824d0f3616443bb8daf165a3ad473185a91bb227f42cd8d970cfe0f247358883001e160200dccc319ae09343cd85910eee27f44708daf165a2c946cb867f1cd6220c155800f1d79006604d81db00a9003e4fa84bb009a2bcc36084cf140a0422006c1dd0e4900160018b27015e3ad473185a91a92335c126879b0b221ddc1098b3716622cb4582803308662b0c1b5839b001a37644fe859b07923cbc2b482bf12422bec7b08b25088e36bc2e189af0cd61eac7a0830f1f1a10fc7788d5f11c2003c00b80050d3a1dfc403866f167a10f4325817b158e20bc3c38e6b110616044fa84bb1b2e0132002c003165a084c59b8b0500662c9c2198ac3057e24841b5839b015e2cc4006835d0cd61eac73185a900f62c9c3d5866b08660afc58289210a26352466b8d5f11c20dac2b4821300662bec7b08b25088e09343cd85910eee2cb42e189af015e3ad47c68e631de237644fe859b079200643bc866f167a05940a8850f051219fc3cf8ec911060bcc00286b7082900666a48cd7049a1e6c2c887771bb227f415f8b270f5610cc58289210cd603342898d5f11c2084c57d8b25088e3bc402887c50d9e3cbc5828f61015e3ad47c68e631d9216d44188687107a3ba476a867f1105003659285c301461c940f0878516ae003200bcb250b862c9c0578b3106ba19ac3d582bf04262cdc34d86e707c201ec28980cd169a005c40784d90142028c39281e10019005e0b882bf0866098c0618b1d06020bf417981d30f3e0bfc14481f10419003e0018433160a0dac2b48213166e00cc57d8b25088e170c4d7888112ce005c426884b1232259c0018881164e10cc582836b0ad2084c59b803315f62c942238827165a170c4d787ab1f1a3bc434d83e1036600643c28dd908660dac7b08b25164e02bc75a82630f8a030c02d800e80332c944d7890f09b2059412f81e113dd005e4a181dd10e615ec225890f09d6016c008c2790186242a007ce630b52352466b824d0f3616443bb89fd0b360f245968b270cd61eac1cd860b1d92120c07d80050cfe220a002cf2f164e3b542e288310d0e0f5441e80cd1dd2296c4b5400384262cdc4138003164e0014598800f07220044010801f004e00b4012801900062c9c1098b37001e007c4e38005166205240b685c703ca058c020841d002e08cc134849302de06941c88021004e00b436e842f006e0d7441389ab0ea61ee4356805f039e063444a89ed092e1e7c144807f103e024404e8813115e079a00cceb5166e12d46ec8d4b0f3633641268591164e10740d281930d7e27a44ab89fd1cc6) (ReplayFast.packedGroup 6 0x6c0018843002225bc4be80050026084c59b82610dba2a4c4d58ae5104e02cc02f8373074205fc450848d10ae2174537861d16862b1c01f83988037137c0228f41102a084c7c6843f0d4e3cbc76480f4802f2b9436e882704d2154c3a981cf00be27b41b983a11142226c2468a6f142228bc57487c30add004e0028b2d0dea277c59686dd0022000c4d5801b0006004428080050d7e357c6b389f70b221b941378eb5165a06e442185c9099239dc36e86f509a636b40598ef100262cd44238ae5096a37643d889fd0b5e0f2400c8d4b082627a44c88035002a14f475e8ed714e6171441e8565002e33642e181350afe1f2418f89d30b4d006e592809f0a421ce200bc5010d7e357c6b389f70b221b944fe8eb51a96104c4f48991006a2cb42698dad002a14f475e8ed714e620f47b087031f1a132400b804b078a038200cc6dd0de61f9431a81131501005e6618e771359004e00189ab0066209c1d08a6f002500465808b370006001400c89df00222c944d78b35160a2f2c0598843104e0dcc326889d0c76005a00ccb01166e00640088b35000609bc5988911166a26ac42188270c9a2c141b54019800a2c0459b8b0515fe00444ef8013965a2b9436e8b35000602cc4d58843104e0dcc446864d0026005e431885b06d615a428740139486283c014401196022cdc5828006801326ac4218a0a800b005c5938b35001210cc00280030f5619ac2818a610166211c48c8011165a0fb400c8005164e1eac001866b0a06211c009869b100e044c4d584e080272c9c59a8009015e2cc40088b2d0466263c164805d000a1eac001866b0a06211c48c83ed14c214ec28888a70a0e010c006844b062e06b4141832b0026214c40381130de2045200ccb25135e170c4d9885311a61a6c3df81b3139e1a54327853b019a05c402f87cd03821b6c4c9883b158e0714311857509d1005e1098b36802701742198694802300140018b270f5619ac28186f3108e201c08989ab09c1003602e82cb005d00260028003164e1eac33585031086172400880050006210c2e48b35164e1eac335850314c2211c30d89190c6a06bc55d87bf001a12d43428b270f5619ac00180051086172442386350a76140c48c8b3514c2186c55d81af0f7e26d400684b50b9e05344d58827001206cc059801314de219444b4013904e210c4d5855d0fae14bc147889502fe22341c58aed06ea283c51583b50b49004659b86eb09e900364138843135600cc44a888d10b2283c28740099142210444a4005960a2f2c5938003002e26bc423800d000a1dfc31a803311b100160068003164e1eac33585031602002459a80af000a2cb44238919002e10cc59b8bcb14c214440668043002215a41ce827700262c045828b27166a02bc5988b2d14c219ac13b87ab006603342818847123226bc59b8a9f05960b2418b81dd04360fcc57381b3038a15d407d8827124d004e009883900b6032c20a84d90d6e098c0e28695100e1ed2009cb3516022cdc5938a610cd615a413b839d07362c143d58033019a140c4238919165a26bc598844b0c160c5c0ee821b07e62b9c0d981c50aea03ec413892680232c1459387ab0066298433585110a762c0442389af166e2bfc5e585030166004c0f781690d4a201c0d7884f09ce067c2bd881112fa13b456382630021004e5828765164e1eac530866b019a140c5808b35015e2cc44238919166e006418b82c9127e077430d89928023108458e400d80062c045828009164e2cd40578b31000a2cb44238017135e10cc59b87ab0cd6140c530805d131e08cc164800d0d360f7c31a841501da201c2b488730022004a006cb27166a00240578b3116022cdc0028b2d0466263c164805d0006298433587ab0a22010c0068019960a2cd421983de800b005c5938b35001210cc5808b371796000c3d5866b0a06298436e80050f9215fc02e8ae50de62a3c0088328802f2c9c59a8009015e2cc42198b01166e2c1457f800314c219ac3d580b3164a017400b8b2d131e08cc1648847003618d41ef88d3082a03b42258011005e010c29186db0daa1b440e289ab0ae2006200dc003164e1eac3358b01166e00245928017165a2c145308511166a02bc5988a610cd6271c53d891110d61aea00cc3b506f9005e59387ab000619ac28180b4802704a40e24011964e142433e400d805e112a004cb0515fe2f2c0018b270f5619ac53080b31356210c00680fd104e002431a877f11a615ec01983d706e6185c42f852302a20e9456a8922801b000c1378b31108626ac5808b05166a2c940068003108626ac5828bcb164e1eac33585030dba2b9437980fd104e201c10181af00660f5c2be8895091a1b241b7877f0e81003659688270066193407b4009964e1eac335850301fa2464413884313562c145e58a610a2200cc44a888d0d9221641eb88d3100e186c11387be8007000c59a4005964a26bc04f81b1000d000e1098b370006277c001800506962c9c0048437165a23b457286dd04262cdc0578b3100ba271c1c882bf0866004434e86370806201c25884ab0362103400b80c70226209400c825d0ac60034183829d0f760c1411d8369054e0aea006c0af16620d7415f830d02262094258880715ca0a7c4e3843313560fa40068b3108fa0e041f480a106a6004c19d87db035a024423087510c56))) (q (q (ReplayFast.packedGroup 6 0xa5437284d31b5a002c6ed89fd05aa00741e4857f15ca078c08088d113723d8473b8ec91086029427285b5002a352415a40158b76001c34b82b90baa005c1598015095a3d644a68ef11079009659781e10fbd003673b86e513fa007448e83c90b6a20c42ea8017056600542568f59129a20f434b803503861782004c0d50d1e148a002c9b90b82148418140018002000c5928b2f04ca031459a836d096a1a4421981eb16420e6c392400180062cbc00084b5166900060018b2f164a0314132800108722c9c59a836d0d2208dc1d481e303d6092c596800915ca209c4e38335117a22fc225876b06be250c33a80050cf100263a289c280032cd40018b2f096a000459280c50d2207ac132836d059210cc11b865900261144233800d0012038c06f80e9067a0d0408b820700ce2ab2000cb33166a000c5978b25018a09941b684b50d2207ac1d48b2d046e22fc57289ab104e271c19a800504da112c4a380010ed6238c33a8943035e00944468a5511c500963f08244804707cc57989fb0037398c73b8b2d09a636b44f2886f12723af4768801b0572175400b82b3002a12b47ac894d0a8a092427280ad0bc5000e0018b328043209c3af401f80323b44418801b0baa20f44ec401d9cee16bc3f8859a80373b5c77540199daa16e2005c00b0b45005e7c68598802b3e341df400f88f6003a009cb87016d0046041866880130b2c01840078f1200d2002c42f138e0e4c1b54003800a00240018007164a1fe44ef8b3680132cd40038b250b8600440018843026a26cc46988cf0ff22cdc4d78013000a02cc4138447002e0024538842f1316246430d860909fe18744e04009800600440038b25000a26cc46788d30b86004c3fc8b37002e210c09a83a70032098c1ed8009002600645be80030022001c59289b3002a098c5928447104e210c2e189af0166017c086817f09f607e40b2880f003628b448b8151028500560df80030022001c59280051366233c46985c300261fe459b80170032098c01b8447104e210c09a89af0166073c00d8521123206bc304866309fe187456386ec8013005452a80088037210c59289af014a111c41385c3016613ec0fc8165167a28bc361838a8033000c0088007164a00144d988cf11a6170c00987f9166e005c4218135074e006459285c3108604d41d389af016606041b9818680330054004817100be093a00bc4b512b500565928447104e210c2e189af0166002429089190c3618243878ad509fd00265928843135e21841b94007966a000c00d8005002609a4008800304262cdc11980070b3a04bc2198059131e0edc164892908960c5c14181b50656024442184030332065407780f906c60062003c0050026084c59b82611bb23e34001843f0022357c35f8ef11cee13244d5826f1086209c6618eb51ec214046b389f7000e36bc1e686af13fa16bc1e480091e82005c2e1874f0f0e00d400e8a7112f20e8c44d87f3002a14f475e82ab1e5d0076002801304262cdc1308dd9000e1afc6af80030022330c2808d6713ee005c2e1874f0f0e211c08988430b92172c30d891919b209bc75a882713563e3413487031de2086424c801d003e352c53086350c421a540b8805f0d5a0dcc1d081cf141e278442c850e803f39dc26485010d7e357c6b389f70d5e16bc1e483cd13fa00d42db8daf1ec212bc736853d1d7a3b5c539883d0aca038403083c4803709bc5984019818e25ba00bc003000a00440098213166e001c004826f1d6a39dc26482611bb2330c28086bf1abe359c4fb86af0b5e0f241e689fd1b5e211c42185c91ec2209c4d58f8d04d23bc427080210f0e00d400c8a7105b225e41d184df008a226c3f98017002a008a00cc0050026084c59b82611bb2000c0088cc30a021afc6af8d6713ee001c1e689fd04de3ad442388430b9200843c3803512de25f473b84c90d5e16bc1e48daf1ec2209c4d58f8d04d202cc77882190932006400e805f002e0e840bf8ebd14de119400a853c8033004c00282690006210c008896f12fa084c59b800700123d041378eb51cee13241308dd91986140435f8d5f1ace27dc35785af07920f344fe8daf108e17247b089ab1f1a10fc3818ef1082a093c0e78171004a006448c8521015633643a789e10f0e352c01a84af003500667a08eb51cee13246ec85010d7e359c4fb86af0b5e0f241e689fd1b5e211c7b08827108626ac1098f8d087e02cc00c8d4b08261e1c01a801b095e336422386090a4213fc30e861b003d00964308372804714f475e402188261d3c6a58635072a2a0200bc5b7002d007e56a83e280373ad4736853d1d7a0aac79740198fca2b4200bced714e620f42b28a7501c100264138847108626ac13480b3006e154c3a981cf00be0dcc1d0817f113a29bc5088a2f06ea005c2e581131232198c3df85350ede1df400484890a9e2b1c07f8b42802f210c4b78160800f209c0088003108617244d58213166e211c002801304d202cc36e8ae5002e00642e180c70b96044c30d86330cea25dc51988330efa291c5388ae9012e002402f80070eba0f4c1bd81ff03fa12c425581f70c0207340e4811b069e048c464838e8033000c0598005002626ac421801704262cdc1308dd90022140435f8d5f1ace27dc2c885c9108e00646a5841313d2255c4fe8f6104de3ad41348ef109c2) (ReplayFast.packedGroup 4 0x8bc1f3800f0cea002450c86130dfe13ca00bcb35096a07a40f58b3b0736289200ac6750015004659680c70dfe21c433a8710801b233c552400780022cb42bf8003165e2db406280c7135e2354191800704c6254a005cb2d0afe26bc55286ff000f2cb45728b5f0e2100160008003165e2cd425a8025165a15fc0108ae5000a2ccc001800b000d001611a8959000a19d4403400b965e07ac0f48b35096a033c19a891300820e6c3fa81b70fd1001e7788e770006376c59a802500022cb46af8b2f1b2e0a5437289fd002a398c48e85d9096a07a40108f2f08123d040f583351a922c9c21f8eb509a636b400582d5003a0f242bf8ae503c6040446888bf1ec23b240038967128619d44c685730ed6280422585e1056a271c00f85bb19ae3af473588e110ed001e00a8e6300062cd40128b2d0002176459784b500423cbc2048f411a922c9c21f8eb51abe365c14a86e509a636b40058ddb13fa0b5400e83c90afe2b940f1810111a222fc4dc8827124a3d8473b8ec90022335c12688e10b76001c73580190046006c58a8d711ae61ca400686db02ae2504345815d127629bc3838b4280232cd40f481eb066a209c25a89b9138e112c1b5876b0c9a004430381ec802b000c59a8025165a00042ec8b2f096a008479784091e8210fc75a8d5f1b2e)) (q (ReplayFast.packedGroup 3 0x2cb40028b3280072af40014005966e2b7c46889cb166e1b8c2854003966e272c1b8400180062cbc00081e10fbe2cd2000c005000217645964005800a00040018b2f166226bc59a84b508660094596857f15ca00340048003166a00945968ae5000215fc59784b5000a2cc446a8323064a001c0078b2d165e12d416582c904da07bc11786910015003e391846712b208bc348801480132ccc0048001000a000c5978b35004a2cb40068ae50afe10cc25a89af047e004400b8271046a256406580c9060605c4225898708762c840c7837e80132c9c33587a105822b0c1b5835d057e15a41cd844b0026113c068808d12b2) (ReplayFast.packedGroup 1 0xb2b16462ca40028b3300022cdc55e88d1166a000c25c83dc8007000c59b40058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008808000000040001000000000000010044020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008808000000040001000000000000010044020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008808000000040001000000000000010044020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 86, 90, 100, 156, 174, 207, 215, 219, 231, 234] 0x48008808000000040001000000000000010044020000010040000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
