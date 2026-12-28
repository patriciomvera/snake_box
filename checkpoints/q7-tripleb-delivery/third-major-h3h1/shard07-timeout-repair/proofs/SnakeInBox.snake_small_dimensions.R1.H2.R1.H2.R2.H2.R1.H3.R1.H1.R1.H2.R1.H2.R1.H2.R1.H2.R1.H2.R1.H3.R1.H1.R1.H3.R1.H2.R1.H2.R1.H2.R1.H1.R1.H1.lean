import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd55a3246)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xea1cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcdd94242)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe65c5388)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf45e1258)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f43a83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21e434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5d03a)) (.fork (leaf 0x1b22e44c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf05d9256)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c71867)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd1d9c244)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x101147) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc2d7e23c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0xea1b434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x420740c815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1151d1)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1422744c821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb7d68236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda19416825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d452825) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdd5b324a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12d82a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcbd9031e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec5a8b3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12589a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf25dd256)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123816)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc4581300)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10218428821) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x202384688a1)) (.fork (leaf 0x1021e43a869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12789e)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba15426845)) (.fork (leaf 0x1822844e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f636c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be36c678cb)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x13b846))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0xea19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17e2ec578ab)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd9dac248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf15db256)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1bc33847) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c71867)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd259d338)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb2d5e2ba)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x109159) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161ed)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc357f2fc)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf95eb25a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394718a5)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2dc578a7)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf24e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5a034)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b826)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1a433827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c63867)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd0d9a244)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b23544c859)) (.fork (leaf 0x10416f) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe7dc838e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11e80c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf75e725a)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121892)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8c5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdbdb024a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12c8a8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4c821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd45a1246)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xee1d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4d62234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c63857)) (.fork (leaf 0x1da1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f80e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43b869) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12781e)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132834))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x14227c48821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x85)) (.fork (leaf 0x1722644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xed5d3254)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf4de2258)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca38c62865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xca58d240)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1622bc568ab)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe3dc037e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd1d9c336)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x10a16f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107147) (leaf 0xb255d2b8)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc357f23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf8dea25a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e434859) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc8589310)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a452889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4748b1)) (.fork (leaf 0x16626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844e891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15a29416825)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x122894)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d239c728e3)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe7dc8250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544a855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdd5b3364)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239452865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121812)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdb5af24a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12c828)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123896)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4561234)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe05b924c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe25bd24e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b806)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d5254)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcf597242)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe75c7250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba35462895)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc05792f0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf5de4258)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x102145) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12581a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbc5712e0)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf1ddc256)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4e821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb355f2bc)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc3d802fe)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea394718c5)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb956b236)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5b036)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c718c7)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd159b244)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10616f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb155b2b4)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x129822)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12689c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x11e88c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcd593242)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be35c678c7)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa34c62895)) (.fork (leaf 0x10a169) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf3de0258)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd4da2246)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f637c6d89b)) (.fork (leaf 0xee1d439833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e478881)) (.fork (leaf 0x13225c4a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f88e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfbdf025c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57e7018e0512c2258c0954087810e057c4e5423b9aba35ca11ccdc90276372a119ce55046508de52e84ca846b1d344e7413f827e397a119c13f1cb9088e11189d48463254c4a889ea845f23f41fa89d2845b1364266422b9292276a114c7530e99089e2ea858e844b1c2432c421d934e0872111c37514920dda110ce03089a381210fc83514e620ca09fce59027e396a10ec67b0e85086e05f80cd025505ce0b989da84331ffc4154217887e293422042158d4e1ab40c0407380e6169c4ea421393b210742128047089204a2100c2d90401084624c849b0da1083e33c8120841b0e841ce8128841720bc5508832841318344e44207912e226c09542058c222722101c1f704030b4408f41ff822a045c09441fd898607ee1a38345023d07e641889d281ff275443780ff10e507de4e483e100de03920fac33d0676047a0c1c9d71096060a0f9ce7b1d1505c60b88cd283e305c466841ef82e2333a0f6c171199907ae0b88cca829f053c5f341e9829e2f920f3c14f17c507260a78be0838f053c5ef415982b22f620e2c15917ad070e0ac8bd4838305645e941bf82b22f420aec15d177506de0ae8bb8836705745db41a582ba2ed20d1c15d176506860058baa833f05a45a9419d82d22d420cdc169169d06660b48b4c832f056c598416182c22c820cac161163d058e0b18b1282db058c5884155960605b40aa8af4832705b4578419187ae23944eb418d85261fc44ec418593ae234455288d4830723bc46741818db629cc36c417d8ce21b620bcc63f0c8227aa0bbc1330b3621542c7410d821a272a0bacce519ce05ce40382ab13a505c66638001199105ae5948b2b02cb16944e6415f8b7a273a0aecbaf026a2ec20accbcd179e054e33e89ce82a32ef45158bbe829f2f6c09c8bdc8293179c4e840f597362e645b68a2516dd02465c180f51709002e0058b9517062e14080800b02ce05a45ca809116862d4c5b2800b02d2056c5ca8091172e2dec5be8b6d16de2d845a88171168104065ab8a2316b102465c28b831672284c59d400b82e602440b48b5502ce2d1c0b28b3702c22c9c080814f02a2054c0ac814900163a247438ab68017002c562414982922b4a0acc15d15b9054e0ac8aea82a3054c57d414f829e2c2a080c15f163102460b4816702b605840b18b6916d62d5c5ac8b5316862d1459c8b3b16662c84589810102aa05445798af515de2b8c0488ae082032c0c57e8aff020205aa0b9c16902ce056c5bf8b8116da2dbc0b78b6516a62d140b8cb3116522834595416f96de2db45ab8a1d16b105b60b68adf025a2b820b6c15115c505ae30d89ca82d32d2409b8b4a82cf056c0b28b3482b7059c0b4815b02aa05445828b0715fe2bcc57a8aef15c6023c570416982c62c520b3c161164505960b2816302be2c5a0b2c1611649058e5868003161d058658d81331639057e0a7815b1611053e0a9814f15f1054e0ac815315d105660ae815915b505760ae815f1d0e3a1455a415f80162b0a0aec14915a1056e0a7815515ed053e0a9814f15cd054e0ac815315b105660ac815b1d0a3a0c559415b80162b020acc149159d05560a7815115c9053e0a9814f15ad054e0a981551d063a04558415580162afa0a9c149159905460a78ad502a2054c73f8e7d1559054e0058aba82a30524564414f829e05447408e7f155d05460058abc829f2b2c0a4c9c5158d002e4e08ab880130024535800a828b0024534800a827f0024533800a827b0024532800a82770024531800a800f0024521800a800b00144fd8006827300144fc8006826f00144fb8006800700144fa8006800300044f98002826b00044f88002826700044f78002825b00044f680028257271c4e189e6825327144e089e48243270c4e389e2823f27044e289e0821726e400541099312002a083c9010015041640c80068207205c00340ff9026001a07ec811000d03ee406800681f3202c00340f79012001a079c7df000503be3ea800281bf1f3400540d98d22001a06bc68f000d03563468006819b1a2c00340cb8d12001a063c685000d0316341800681871a0400340c18b9e001a05fc5cd000d02f62e280068177170c00340b98b82001a05ac5bf000d02ce2c380028163160c00140af8b02001a056c57f000d02ae2be8006814b15ec003409f8af2001a04ec577000d026e2ba8006813315cc00340978ae2001a04ac56f000d024e29f8002812314f4001408f8a76000a046c0070a720012045c0070a6e0012044c0070a6a0012042c0070a660012041c0070a62001203fc0070a5e001203ec0030a56000203cc0030a52000203bc0030a4e000203ac0030a460002036c0090a3e002a035c0090a3a002a034c5110011019e283800880cb141400440638a060022030c4bb0011017e25c800880b712dc0044059880a002202bc40300110156162800480a70b0c002405185820012027c2b90009013615b8004809705c4002404782de0012022c16d0009010e0b580048083059c002403d827e0002017c13d000100b609d8000805704dc0004029812e0012013c0930009009603280008047018c000402180be000200fc05b000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x6560f6819502ce32c20cac2af197d064e0c981e702022f140e1419383122fc20b6c16d039207040d28bc282db06245f7416b83320a6c0b5819502da064c158439f8cd227321cdce29056a38aa149cdb31b620a4c6d883e31b650a4e0c889d4845f08bc1fc89ca85171d444e987550eae1d4c14587fb0256157c4178285052507f64ef84ef03f90aee6c58d8d04ea0aea000c001103a20043f24399826616542c74141826a051c0a0425f93be1364266425d92a2254c12f825c844f04cc113438b934e273a0cbc19713b90e261c98a4d072905de2fc870b02ed0e1e1cb8a1107210e0e4e6872714f21c9210fc21f13a50dfe26589de86fb130c4ef437b899a277a1bcc74b139d0dde39189cc86eb1c844e643738e4e27321b8c749139d0da63a289ce800f001c3e9436586e227521b0c0010fc904f609e898e86bf24944ec435d928a276a1adc94d13b50d664a189da86af252c4ed43519056274a0a2c1450a2503a607489c8869f0f244eb434d8c1227221a5c60b13910d263cc89d0868721c44ea433f90e62752105c20b13a50ce641a89d2866720b44e94331905e274a191c8d913ad0c8646889d6863f10744ec431d826a050218dc37313a90c661ba89d4862f0de44ea413b8276101a188c1390d25038e07189c881db03b44e440e581ca2722073c0e7139103ae07589c8861f235c4eb430d884a2762185c42113b10c2620f89d8860f108c4ec43058886276a181c43f13b50176001805c860311ac4ee42ff919e275a17dc1451375002600489bc85f31e6c4e842f78e3e273217ac92113b10ba626289de85cf189c4e542e58266163a171c62113950b8631489ca859b1e744e841b38c4a272a0cdc79713a1058e3c989d0820306cc0808ba3174a2e6c5cc80f5033604045d180f517322e6c5d28637170a2e245b9816316ae05245ac419b939204744e58b8317122dcc0b18b5716b202de2fb80b713ad0406166819b170a2e0c080819b17060b8c16682e102c62dd45ad8199053605ac0ca816d0562064c5768a0115dd0b8e0cd8b83059a27245b78b7305c2058a080cb6d16e604040b142e196ae02a45ac42499b1609246c642dd93a21e5454a8798830b275c47185e503090b6e4e487a50b46082216acc1b0dce3072087c10f139505f636f817c85630ac4580419b83362e32139c2731c9d0b3e1398e4c859b066c5c7416b82d62cb214dc29b16790b264e685a1058f27343aa8722858b34e41918d3a858731bc3ac8c708583277423d82b508d50afe6c5889d1b190af637a81e5025600140944167995a059c65542bb914a27aa15cc743139d0ade4e480e5142e038a15ac4a313a6260424d89da856712640cb41a18f76273a0cec3c914a1065e2358a5282df272407689ff01d105a64ec828f09b210720b3c7c313a1057633d86d082b70ec444e89d482b3276423c841c82a310f44ed412d825a153a0a7c9cd0e4e2a2c39141138cc21c7a086c85510a60482078c9cb021a284408940c9873e0e6c4f4409193ae234c55488ce80170544159814f02b205845e5815d033a065c005815b02ce05a45d58b99175a2d5c0b7809116b22d5c5cd8b9916522cac06485ff139102465988b4501222d645ab8b9b17322ce459d80f10c2a272a048cb5316822d445b38b7b01222e420cbc19716c2068407a8b76833b068407a819d16f62e4c0058bac856706245fa4151980e3014159815117ed0ace0b08bc7038a07a40dbc18917e505860db82b303362e4c0b0819d16f90ace5d4819b171a2e0c5c28ba71736289c5cc419b82c22de45bb816f02c705545ae416182aa065c5b1415583360acc15a816102c60ac40aa42b582d62cba159c29b167d0ac615889cb15fe15ac57e42b195fa012457f42af9972001c65d42ab99e6001467a42a99a060aa416b89d68553099c68142a7854e272c6df83f91b790a9e6de822f1b7d0a9670f848d1c4109ce4ef8e4b04e63922151ce6b028a39b20cfce73001239d20cec19716ce067c14d81671685065e0ce82a302d6065a151c29b168105ae59489cd165605ac03989c883132fa45f5818913b905d6673817513b60ab4672429f8cce1c7a14ec9cf0cf61eec3a5429b9672021c59d429997322e6c327864902550a5e6998d471a9234e469d8d2d14ae348a14ac12b026e04a2149c84113d50a2e4e9882b106a157c142812b107227aa142c83705090a1e39289cc850b20f40954283939e272c2d78623017e1d22140ce03089e381213fc6d5018a02bc095427d90da275213dc71d1399031636880c50da909e61978325025109de3e386750da109d66c58d8d047a22ac4ea427389b609bc4ec42718992277a027c38d009e0e4a065c857069e275a061c0c301961b4a137c99b139909b64e5862504c609ae318812a82171e943d489c9006e039a083c449089604a206fc10701be042c4f5426988ea12044f4426793ba208417289d284cb27544398a9d10e9098e4e5862501721882130c86f13a9097e325864d13d509764ab895312a2255409586450c8e27aa12dce0312b2381212cc8a7115a04aa12bc9d711ae2a1446c425593b2112c0a5842084a727742358a54849723b447a89ea809301242b689d28493228444f812a848f308461b41118222272a122c9d10d2e1e72121c87713a909064a38aa1129508fe719813d1c6908f66c583a31b19)) (q (ReplayFast.packedGroup 6 0x157c13642e7939618bc2d782e6844f16d41134467939a1d4c2334507939a1d4c3328286819b0bdc0668376818f031c3694505820e085a281c63b0c7227aa25acd591ae2360c25a4501856a0cc227fcdfd081612bc27dce0b1c1a08846f88df689f337dc70344f798de1d7463844df89be051227acd6b09e735fc6c9416d939a0dd4543837682ab16d415c40f582aa03d40b6403983e600e40b544f19a2e34b2276ce0312d63812111c9d500e20e8411144e99836075c60e44e79b160ebc6c6443f825210fc270c031036113766f28df68133057433d809882a3306c37a8c1c805f00bc0a844db988a3132267c117139502d605a8234867f31bc3af8c7084b3362c12c8d8c816b02f405a833e899b274c1988a9f03f1132e60d86ed1839111e4ed8df3044210146fd8e0b095d11162238444899307fc073409981321b6225ac3fd08720ffc6d4840103de12d225ec7510979131e2b489ca88fb273c3a9847c897f01cc2d180e482632e6c5cc812f026204a206ac0d5050d081e09582070ff2224a25ec75713d512ee6c18d96897333540c68cd680b7016c4f444b78ff20ce225ac4051bb612bc259cde9096337ec705415b82b604a2257c40d054e04fc1e281b7046607a2222c44513d112b63aa812a8957313463144a98b360b92252c9cb11f6272c2dd856905c5128e4e7866f0ea60de2137c99d04de27521a5c0ad014a0d2a24ec843107e27aa231c463139d0a463d18244831b063414889d489370ad425083508923105c1bd447f824211bc096447d8ce60de223bc1cf052906c60d58a2903610a364ea828d073a0c5a23ac2b5092e0d42239c7ef05e911c62d7862f0c5911be350869f024111b60bf811e88d71fa43f98360848309044ed427f86a20cc407c827e88d31a7434d81208453273c339822888cf19941ba4465920e242409044638b5e1d5422fc23515220dc2000c907000111764aa89570255113e2d4839882cb05944e440018fd60002116c22d13bd1136016837c8893073c0e9820c888709441a44441834e28c40d4443f839e074c094426f84de13844ec443d806a074c0d6443b8bd60b921f1c8e507c6275221ccd971b3208f46bf8d611ad510c64e886970f460be2212c9d10d4217ec0b14423939203b450580e68843378c6fc441f9bc637d20f6cdd71b6a07b220ecd8f1b4507060e08d80882b359c6c044139ace35ea1e5cd3f1aa9059e0b38d288783344c69442a99a2634ba0f5c1eb05510efe63a8c8a877b31d464843bb854a317a1dbcc4918bd0ed66248c64838f071c61b41898312304a1d9cbfb18250ec60c48c0c87572fec60642af85560f046c842ab83820efc6be41c183820ef46b441c1832a0eec6ab419582ea0abc6a0417582ce0aac695416782ea06540e0816719b905d60ba8d14832b0e940ca83b719450e9619783b519190cbe15e83b318ed0af615283b118c10a9615283ab18950a960e383a51871071e0df81c7184506fe0c481bf181d06260d1818917f90a56197883b108a0c9414a42a38dda077415e42258d3e242409a86770cc20892139c8ff109105560aa83ca82db05545c4816d054a2e820d1c15503460a8c5c5423f847e09ca1e1c3c304e50f1e11f83c6881b0f0c1e3440b9c023842204cdff1c21101e7008e0e880b37fc70744039bba37ba200cddd1bd90ffe6d681f087fb36246ce43fb9b0e36721fccd891b350fde6c38d9a87eb35746ba43f39abe35ca1f8cd351a950fb669b8d4a87d334d46a643df9a6e35321ecc1e71a3d05c664b817087af32640b843d398d632021e8cc6d19050f3e61f8c548017002c61743cd801630b21e5cb89034505561e5815516bd0f2e5ad8b74833f398c0cf41e99cc2067a0e2ce631ccd06de7308e668203040460b419382023052005c101001630620b0c19317fd04061e581b703d20714080816117910f2e0c98c028793064c600419f9cca067a09fce57027d09ce7238272878f391413942cf9c860b3a1e2ce41059d08fe70e823e8787386c11f42b19c320ac2153ce1705610a6e70a829a83e336ec0f841ef9b7207ba11ccdb704720a9c6e142398472373a1e0cd79077f35941decd53077734f4157cd27055705d468841e799c6079a0e4cce10391070e66f81c28553336c0e0417582ce0aa41558cd902ea33a2155c2ab19ed0aa61548d0482e332a40b841a5994e06920cccca5033107ae650819482cf0edc0f582af193e059c65742af855e32f21dbcc89076b31cc1d9cc5d0763311c1d5cc35074b307c0e3cc0b037f06245fc41a3973e05b20c4c2a50312071c0df8bc1173a068a0c4c18917d90a965c382a396b62dc20b5caef02d507ce576816a833f07cc0cf82a31ce1067e0cf8e7883e707cc15282a31cdd0a960cf8e76847f08fc71882a51c4d08fe11f8e3a85630ac471782a51c490ac611f8e3885370a6c71682a51c450a6e11f8e3683e307c41538dc683e308e46e941ef83de0a9c6e241ef847237420f6c1ed054e37020f6c2391b99079e0f381ed02ea33c20f6c2ab19fd079e1548d0c839307240f3817519dd079e1558cfc83930aa468541c3838607240ba8cec83930aac67d41c3855234220e0c1c1038605d467541c3855633e20e0c2a91a0d05c60b881c102ce32da0e0c2af198906960f881a502ce32d20d2c2af198506660f7819902ce32ca0ccc2af1981) (ReplayFast.packedGroup 6 0x310c1db45df9bbe3792239c3cd08e5129625287c7139510c640f856706a10d664ed835915560d72148c70113a21eec2188a85052117762b088450665176e6f8842f1be5175605b831e8a8f158437186d488e7114c2a3439f873e11ca2e9c9d902b211e4023c047061917464ef8579139a09bc26c850a8b9f1914325815e8a5f32741288c9a820314bc08085cd182104060808c288b9b306c60e8a3b18110cde6a88d4f066e277c06589d48b9718f4321812a8b9327443dd86a302c5171e17c88bf059917164e483e1006e0ada2e1c70d139917062f585ef024107560ea81d113d116fe6b78e0b1b0637ec6cb858d0ab116f65fb83b3184a309c2748c09075516c64d180088b530334095456b8ad2100a23bcd931b2a0afc6bb8412809315ac02489ca88071f1c0ae43d187a2319c62c435f8cce0e7c3328477035907c64ec823113d626441af41c383e2100a0ccc1990385064e0c98c288a5f040461544038a5e100a0f3c52f1bd507260e484b903ce34822d3c1c91a3916960e48d1a83df36ac0f742bb847a275412c86f30dde0aea253c4a7130e274a128c9cd0f6609444e44401810610022c0c7f70b0115ce1a0857282af050c0ab43b18762275a0e3c9d10f7e071a284c5091399167e14889d08b2b1c044e7443b8e16166c21d459393ba0b4a2c8c83b04f2211409c44519c063814140845085cb1c142c985ab05c905560aa89ce8003214c00043b387920eca0a4c70502910976118825d0f5a08221b4c369139d163e4ee82008b1b36a40f7440188022762245c48b028915762b3827e88031174332835e85f7265c17d427b939a09ec17b41498b361572054c0a902922722087c9cb021e281408843ff87fe10022c5cd0f1a2d162612d89da8b0f15fc19689e88b0b06fc299824709d23022298cd93047314c46d28238826325947024123803600645cd8b990262048c4e48521139509ae135862c8b0708840af89da865b34e41968d3a8b0311943f483608aff34ec1948d388afb34e452b8d3a883b10740f6457b90ae0cd44ea457993be0ba4530837e8663274c47b8569066112de4e988ef096d15de4e588f705c509be13789cc8aeb177c2cb87050ab903a607489c884f72a5c13d457393ae0cd44ea88570309014602881288ae3273c62c82c318c631e225ac9c916de12d22b7c2a7096714bc2594519852e1462285c50b13a9087610e89ce8adb216442d81208abb216c2dc82e48aab31fc62c8c62825b159c34c855502590cfe27b833f0255114622889e883c731bc2948c7083bf077c0f189e881470284051811e8ab7365c7058da91bf607bc2acc52f1bd1155e3d187a90aa705fc2a14319948a0c62229c45312b2276a2a8c5fb0bf204822a7c7a305ed153607583868a970e4c52583908a93275418b8a0b063505963d285a3069901ce03981648a87120c2a145478506000c09445418a8227422a2c003075204a22a1c037035114fe0ef81e3019110c621889d0899f1e942fe84cf0a7d15063dd8424899f17942f984cf139110c63dd84308a7f27243d4803101cd14f605b81ac88971e8c3d481aa82af055c0bf831c829b052c2258426816f05341cf89d8815302a405b89ca8a77348c6a28d0f0781009e072802701cd14e660d8c1d03ba14760f2812884d718bc1354045835201140d542e1939606cc53d82e089ff046408d89e880ab015409444c593be136426244b581ea068c2868b82895f0bf452943b191ee17cc17f4139827204aa0f9c3b103e613fa1d8c9d903e637f4205851d095d071e2eb82cc80730e6c60489c900722dbc1d882470a2a071a149c1f3052637546a48d5b1a8612d2223c1f3088d14de0f984ae878707cc1e143ff85260ffa0f6cdd5052607b214dc1f3053508e6149823887930e6c1e441eb897207aa0e1c4b90385072625c81c887b312e41ec41938736064a0b0c39b02c106260b5839b031104061cd810082eb0e6c25c816b02e9059e0b5839b0972059a1ddc39b02d60eea15ec39b02d60af2155c16b09720e6c155419582d60e6c25c81951aa914d60b5839b07610e961cd816b07490cbe0b5839b065e322a299c39b02d6071a0dfc39b02d606fa0d1c39b02d6068a07ac39b02d603d2152c39b02d60a9463243cf80160f3a0e0c39b097205ac0e0440d83e6103211fc1f3047d0f1e0f983c6856307cc15842a783e60a9a201cdd5080510066ea840083df0a4c0f741f1852636bc0f845319baa3762297cdd51bb514b64e48117006203b2295cc43189914a63b687690255149e4e68701055b1d540a7417393b604ac22e87fb045503ae156817281d303ac4fe80e88a4b34e414a8d3a8a17238c285452393a615a44bf835080e701cc4e6419d833a275a290cb9b0c6e2e6228fc9d51ac608f427a451d9c16383412d8df31bed146e70182831c0914664e982c51a8d0da61b48a97057105563de871102a90f364ac845513b5002e1cd83cd001613a4604400b8326002a1cdcbbd07362ef40a68bbe873727641cf8bbe83e70e6c4ee416b83e600ec0b545178bda16d4172451585aa2fda289c66f0dda1b62288c9d50b4222b413e428d93be13bc116428392d625a4095420f9396273c2d7828305721594107422384460a34094450f85420e741c3450d973604745cc450b8b46098207ec10301fa0d0a284c50714ea119a136c9cb0256))) (q (q (ReplayFast.packedGroup 6 0xd322bec6530699016e0a5805a8a77192c2be853a8d5334b41cd46a78bf60f6433e43ad9b1636341d383ad13d118d601b86348d3b365c6b5858d1afe070c29881f28d37324c2fe46999c06114c70246958e021e941a44051803e0142349cc250c851a465b689c917ee091c0f684cb05311a3e1518c1c8a2f166c28b439b9a86192a16bc5ab0731089e07a839b044e2e12133c2d704ce275a28bc7050a2d1a366c58d8d0b320eb41d381de8d1308e41fe843907fe163415746739b261a22188c67312ae19943a983108c0734e429282ef05e2073c0d643379a620f7c11d8d0f1aee345c19b8d2d1b16363414988ad1a7234c41ef823b1a1e35dc68b83371a5a139c30182928ab735dc29285451a8e0fdc32083ff1ade10146c1855a8d17091c627468984720aba343c247076d0b3e626867c8273362c6c684e7027108ce16782328c3b18741e546858782181c1e54139915a04e2341c3b70c351a066bf867f9a86192c6b541379836307429c813706b519f66bb8c6709b6324c2fe85a518c631e41f68d31191e351c0cc86411a2e0fd469682928ab7156c29b46799bca19de6bf85308cd7323c0cc4669848e313c63145eb9b0608e41fe84390b1a070c157452f97ee364c23b84e707520f2c29c83c1074b0e940f544b1880a156425885368507380c1418e0489a3274c41d84b6889f35b46bf84770a5e364a0eac4d1096a075412681aa841f272c4e787bd041e17ac227465f93b619cc4b1835c8cbb13040fd802d063d196e2cd80fe8b6f048421dc5b7087502d63aa80b48cb30f041e540f781f603dc121462b907618aa14fc9cd13320a7a313cc6f0c4e31c2155c7c1001105ae0b582ab1aee0afc20e465781fe04aa06bca9101ad034e60480d28cab23dc1874653813a0822089c5a31332044a069c53505cd033e06980ce8b33139c09483a99b160ea46c642e7848e14540f640d7810a022c06b426d85ce09b2067c0cf035115166c58d8d09ce151412c42278b32089a1b0c7eb10020d821adc6ed0dea04aa06bc9db08ba0d6c12087fb0ce604aa063c0d7018d19464ad895f13d518ae4e981f914e20ce2311c5670da1184e3f5850a8be3258409545e1907604aa2efc9d7109623bc1874585939a34e469d8525093a1d4c4c983748a5f08f46b044b98eaa1d4c25e883902550f161e28232896b134426a89e8888f1bdc09e43f38c46184a1cdc5e109690cde19b862b07e50abe31585f083e718ac0f381f3088e177a0f6c6230bc216120b5c3370bc2188c29781ed097205ac1cd82af1b4505c619b862b02e1193e31581f285270cdc31582928073178431180388a6f18ac29b43cb866e0f2a1fac33707e908ee19b823a831317840c441678bc2188c0b343bb8bc2188c1dd42bd8bc2188c15e42ab866e188c2f0852f055514d62f08534874b178431183a4865f1784311832e8a671784311853281eb178407a42478c46091a152c6230bc20a921e7c623079d002e311800b187e315a0e0c3370c46178429781c0827f18ac09f42338c5608ca325c3371ab119163118c3c8c87188c61d4641866e356a31fc9d311f615941a845d5829e175231ec30d08520dea312c0ff0c49086e07f821a895b1d4c256463b828e0c722eac377070609bc2ea41958f4a238c2f2821a80b70c2c02d8065863e0194185406393b2277c268837b00c60c320bac623066e17840ba83cb0c5e0652141c453026e0a0a1dec3bd033118e601b8637828e18d624481a88c6716d430a463184c609fa317cd230afa3492315c9cf0c56276c72889ab1ca518ae72884fd1ca518a6634855481ab036406a46278eb2273a10dc71905b60d3404e821a8c4b0bdc10d83768c4730c42908c328bff364c2ff462187de272a30fc5591bf5185640e881f024111b6045808508ba25844ec84790c2905664ec828f02b1061e0c3846c8c3b0f0430dc3bf03d5178e4ec828f09b20c32096c5e3103e04b230cc4130839185e3fd81f88c2b1364147830c8c27178429c81230b0918464e4807107c203a2307c14b035906fe2f089cb170a14340df41a38bc2068c25a45e196ae2d6405445c3989e318c2f045218b8627421abc5a51a610d3e053834e864f1c24385812084fb275413e8aa90685068e0d180f50a422e12115c9d3052a087a09dc22b15460d5a092c125064e04ea09cc3a9114e04e2306c3a100f60e22305cd3904f234ea14bcd47052e34e469d85e71a2e20ec0f18609833231e464746079a72180e2c88d3a86270cd418945ff847237922d4c5a102550c4e106850f072601ec09441a591c60692024c04906260d42163c2c70b5116fe0a3831e80530d940148316834b168c43c41998a5e06620b8c52f07a231a40b88c7d07b2324c1f881a5047616941fb8d3107fe351c2028d5b0b7e14da0f5c52f03d517f629781a487af14bc1eb45fb8a5e05c20bac52f02e9059e2978166832b14bc0ca45f793b2136418644c9939201142644139827204a2280c4970a0117d61c98391045e03ac19c45f19be2276c0f38dfb03e6102c6f285371bc2096c705427f93a623dc13f44b389ae05121f9cd171a6614641ef8d5b07e635bc1fb8d8307fe365c202858d096614da28ccd330a3117be15f8d7689b731f42aa82c309b5114e22983cd025114a629489cc8abb207c2ae45e98ad21efc06245e79a72211469d45e198f6) (ReplayFast.packedGroup 6 0xeac2db8c53006e310c6268c690aaa14345c282e7076a170c2ee85a500160f441ec8d231a620f7c11d813509a20e5c0f189d311de0afc4cc870100920524642866b052e345c2fa8d2d07f2031400087ff06720c9409b82bd0c3619441e08d6b1b0a365c2c681c303e608e46c984150ca63162062c7bb13a611bc062812083bb0b2c4e982d105b2275c10081dd0b2a275c15a84d113a623bc12b83e311c62664051803703fa00844e780e501d2094408a82c90a0e0c820eec9cb0be612944e7414393b60d842c08225100a10c4193812102ee16b4448812b0ce20d62088c9d311de10ec19885690f7e0d443ff846f0bd21b5414a81dd028606b2024c9d311de00dc05485510ffe0ce402483250222132408a825105921642266c4ef1332165422689cf0aae111e164862a872f274c2b0884509990c862c8832102550316370856704a2133406286c886431584280415d8ace1eec0ae40a1814207f41bd802100ce13fc4f4824d02dd0b1e022812884bb1c042568728800b277400289d705a500164e488e313a2179413389dd1c26120c68782b505a60b2c23082570642274c47a88ed136627344cc85a30f4a0b6c0b2803b013a09744e488e30bca0b6c0b2809d0596274c169825711ee2e14477822f1a46367c5fb8b6d03460ecc0b081010016126460483ab0b6e00146298c4f07a231a42aa83d9072d09764ed825d139e1c04163827b029e035c29e84b9097a24342234397988613bc3d285a3133238fc6bb89cf18b215c438082c30bba169469883df0a120b1c2938625076e17843f7851b066a0a341de8d4710f2377c68b83f5074634b41cb86b705251b9e0db81e882e7276c33d863e81af276c06b817284db142413646ab848e1aaa372c3ff08721b6a371c67106b91b864e887010f760b32355c3b70c39156e687839b0c9634e469d86ab07810cde69883df04760cdc1de83b7048e306c60e84cb03ba156a319c9cb0c6615da113c0f5044e2e14237856a8d93011414a44a3846a29fc25146c38ae219aa2e5cb9b0b962e6235ac6e90dd627aa089c9cd0e121e94089469d81ea068c5c28b6f038f1e940e3468393a60e6c341883b1a751a5607a83aa8d23351c2fa468f9886273469189d31a1e2fdc32983c10d6a186a341cd2313a6343c1cd86511a7234ec1db83250d9119b669189d31a1e1a6c2d28d3107be08ec1fb83ff0cd6345c28c8d2d0bea360c6cb858d0ab2193c6f282391b2635fc6b5839b0c9634e469d85e7078220ec192833f0d21194e6878bf70796194c36143af9a62351c1fa83f7075d19461cd864b0bce0f040f1861a875f34b42fa839b1b061a721d3c9cd18860b0c34141df875e0e9c0ef46459bbe107a0a8c41302d6054420e4643866a03241c94641849a011434681aa8b0308942c0405b80b6276231fc9db134e20141ac462b8a0e04aa222c44513b116060008550842736146cb41e19836078460e4119822a046408b821288e71a3c60d43d79c0611cc702435b98360d6c60e421b93aa1c4c10d407780ee01f42c041c987ae07222fdc5fb03910f661eb83d8838b17ec1ec413f827e07120dbc13f036d0fd632083f48bfb19046b845f58c8235ba0c9c1930c89040608086448bbb32542fe45b7984e190a27ec4fd13b626ac4e741d589aa075205ac0b5139d15762ae89d2833b17941a0819c832b06544e4454b8a9617d228bc69513a1115e31589d286c3241c1b0444f8bba274a218c43113a51006044840085f71ec417d429190aa145a10bc29113a1017610b89da807f113c28f40318062045c0e9803f00b9046e31f85b680b7046408d84ff00b612d422b8308843b273c38885b90f760872301c6511c0904ee4ed89570cda04ea254c5250296180a197c5b9095107ae19781ea85f723a417d46df990a19aa1b4c9cf134e1eec1b442ab93420aaa2d6c5ad09510d3e4eb8341069d1abe63c83bc8b871abc2e1416582ca272236ec4d90af119ce6b5858d1afe070c33946db8b1a37c44ed89d91bbe096c25846d7848e0ed2365c3b70d9304dc12344f391de10c212ec25d13910da633d8368839b13cc0f741cb839a072c07841af835e27f40d645bd8b7a190a325cd450c9503664e6866505ea03641ba467982160be2222c4450cf11b0e62189cd079605d469c8d3b0bce20ec0f142138236276425a82128d5f1abc63c46c180ce27a235bc4351be50546265815104b119e625a8308824f2e6c0938b988ca7306c60e84cb03ba1492184c30913b113d66bb85450a4a365c6a1858d0c9615646b586790c9d0c360d5853d0ca50c261868a2906110c8e4eb88dd11da0c8a0efc1df025106661f8823b18b2319c4e782c318fa37844ec8df113b635dc6268571192a17f42d28d311a8e19046b78d8307fa0ffc33e8c8f1c0638140cc896308b6345c2a28d2d1b2e350c2c684f4828b1354127814480b7276408c811b00b607fa35ac1eb03c6054419746b384de136431246b188c611f409540ab8156025c36946af8586316a356cd2d1b2e350c2c686ac877f0efc0f5462b8ff618aa0b9c08d010a022c0b946ad838613d6157864b09ea08e21f7c02101c90d3e1f7834e8c43079c6fd419d8152175c310819c8d5720ec192869183d604dc1dfc687077d194e128827a87e704dc15e400596da2fdc3488247000a0fca2f0cd391a76179c2f040938126)) (q (ReplayFast.packedGroup 6 0x120c01b846104ce274416989d7139a028417682cb13a6266415a89cf0e02007c5c288f70662095c422883b11c603941288446803f343c5fb81610202002c00289dd090600dc2308e1304ce274416989d7139a01240508023188631441e889cf058631646338c7d07b21c042868e3f09de1254176805f1aee302460882cb1a46274c4cc8d9f056a03d41d585b7189a15c42ee85a51a620f7c00f88e316de00e407483b71a8e0ef41fa8d171a5a0e6c2fe8d8307fa10e42c681c300ae0cd46b08d6b1afe14bc11c81e703e6193c21b842f1bca377c0a381410982109a02bc44d00ae155c45788b105b9015e27789d3089a0dec2a9824d049e015c2a68339089e20ec266401f9a1e273c1618bf702c2040424180371886314462c8c6718fa302460880f5075616dc62685710bba169400583d107b21c042868e3f09de35dc69189d31332367c4eb82b504ae08bc0708b6f007203a407b8335045a113405a860d1bbe06b40008c85003e37cc34c867c816b343c5fb81610202002c6218c5107a2273c1618c5918ce31f41ec87bb0e0238fc2778495089a0dec2ab80b50b8e021c0bb846e837338fc4e989db06c2096c6f882b5090600dc0a18bf702c204040058c4318a20f446bb8c091822348c4cc8d9f13ae343c4e78c590e020b0c1138c67075631f42db83d9189a15c40dc89d711c6038412b41b981d206e40a38ddf0cfa32120dccc43189a2fdc0b08101001631441e882c318ce31f41ec89db0cf61c042c0825b1be226642ab8c850dc219f42378ddf02ee166c13d814f1236245439a824081e32fdc0b08101001631441e88c6718fa0f641f885dd0b4a34c46a383f50a1a07b41db83bd190a345c30d8d2d07820e6c1e585fd007e17aa067c0370906275c47185a30f4a095c17b88f7016e14f42a980cf037606e406e80f082d706f423780c50355057642288f7041504ee5fb81610202002c62883d118ce31f41ec83f10bba16946988d4707ea07b41db83bd1a2e34b41cd85fd1b060ff421c858d03860abc11c803f07960f0430d8c8482370bb416589d313b60d844eb8037090623bc40284d104ae0d4419c88e301360d7c09d81350236272c4e789990e02039412880da82770b2c4e988ef13b6201419c8325090600dc1af835101361344176836105a20804099813b0146132412880db139d04ee4e5856502360c9c232813b02560e2c10740db8e0212b41c140d1837a06ac06880db0395013e4e583e705a20b6401b8483040207ec0518081021e036c08b811509fe011409484e5009d050e4e989d7139617cc47b83b1066215a43df88451076098c095827f0cca031c3bb8785070504f6283846704a201cc15b40e99a76039412882c90a0e1782072c045056e0a54039846681c3275c4e988f511da343c4e782c317ee05840808c4318a231646338c7d0bba169400583d107b2348c69883df0e0226646cf80370906168c3d281850a1209ec164814f136614f42f087510eae12f46a3849d0dee32141fa8c1d0cd6091c68b83b71a5a186c34183c10bfa0f2c6c1803f07fa10e411c81ef03ce070c32781f31bca08c46ef891d0279008e1768c090596274c23082d9056a080407084ef092a07ec02f8d7717ee05846088d2313a6367c4eb80371a1e04040058e3f03fa0dec4e78c5918860084011802505860f4c6288c8518ce071463e869b0b4a02d412b88e316de039407481a3049a093c1d58059096a27a42db8ddf00ce134c6268d8b1ac215c433640e193b60d84112814280af015c36040b5939e0b0c62c84ef00be2fdc0b08c11045e23dc1c9838d170a0d8c02b842b086a03d46b08e031be60eac2db8c4d0ae20cdc6ef8419096a093431a40a1809227741658d2313a6118400282d313ae27344cc8d9f006e27441338e1309060ad469c82fd0322095c47b80b50596274c4eb819104ae23dc5c289cb08c2367c15a848f092a0284286819107c230244cc8037090638fc0ae80e10b461e940d480b704f6273a0aecb6f007203dc4e740a189de0b2c4e989d70322095c47b89cb045e0b64241820103f602041c4804f07ce06441ee83e1006e02841bd80e10b46019c02281ab03be099205ac9db1be2096c1b08581044a38fc0a189cf170a310c4e5850d0f760b0c3808d0f17ee0584080800b1812304407a83ab0b6e314c1e88c4d18d215541ec83e11ac206446bb8c590ae217742d283371bbe18e407080c516de00e4237865b0169050e16589d3040204cc4e7811188de057409040f79a1e2fdc0b08101182203d41d585b718a6310c6268c690aaa0ed42e185dd0b4a348c00583d107b20fc409a8d611aee274c4cc8111011a02143f780ff01ee0964121859b020607e42b3812100020ebc68b866b190904463dd87011a1e310c6bb850d133202d2062c2510dc102d61618d6117ee05840808c1101ea0eac2db8c53189a31a42aa83b50b8617742d28d311a8e17d400583d107b20fc411d8d8307fa31641db83bd1a2e34b41cd8d6b087235fc2c6852f038608e40f381f30c9e19ec6f380b506b632140b5404993ba0b2c4e9800505a6275c4e6803713a2099c7098483056a23bc12b83e305fa13441cb8143056a0b2c1cb89d709a2274c477825707c6238c2308d9f006e120c0ee8e3f099a0cd41c283811ac204444e58483139e343c5fb8161020230246088b6f0346) (q (ReplayFast.packedGroup 6 0x127c2508d231c26343c2c98d9f09d22fdc4eb826713a605741d9869300ca07ec2c78d77139a274401b8c43189a15c462c8c6309260ad46f083e305fa02044eb88e107c627344e78701006e13a45fb89d302ba0ecc3498d9f13b6348c4ec87bd11ee017c1458e3f00c602fc039886b1ac2016401b8bf702c204040058c4318a20f446268c690aaa0f644e689d9016e14f418f81d109aa321409440598706094422584bf01c607440128059096a15e205fc9cd139e1c0401c8bf702c204040058c4318a20f446268c690aaa0f642ea82510f4206a464280b70b0a0dd40cc88691ac102060df80f080b727444eb89c911c627342d182c317ee0584080800b188631441e88c4d18d215541ec8d9f1bc2276438087a50bca08241a685d50bbe00ec04e80bf0ea638fc01c85830a4a046a027c2d10942274c24f849302f6276423d822f11ee013c4e580a30102043c0a2805a80cb2fdc0b081010016310c62883d1189a31a42aa83d9139a27640a3863900ca05a4642824d049e35842c38e3f0331012e4e887a50bca1b82006c461000a276423d82d313ae099c12989d3001a23bc02589cf13b211ec16989d704a6274c4778267139a0ad401b89d10072165405082570f760f8c17e84d1072e08ac256888d111e0dc2025c9c911c6095c4e840438d3a274201cc9d902960c2c02581ac801b00144ec847b0286384c6878bf702c2302460881010016310c62883d1139a37844e78c590586319c63e83d900720d041a28347066a367c0c3858f1ac2094c006814704ce274c691865d06160c742ed842d008638fc4ed80c302ba0eaa061c9cd139e0b0c62c8d771a1e310c2db8c4d0ae217742d28d31066e0f7c702823b12c2258c22c81370a8a149412383f71a8e0edc1ff85f5077a360c68b8140807327440db800513b20c5401c8c43139a050c15a8de11a460b4c6cf89db17ee05844e78c591aee3024608826701862e1407a83ab0b6e31342b88c6301e106de4e98a5482bb03d40d18b8516de0546471801e8253161c0cc40f19be2276c6878bf702c204040058c5107a2273c1618c5918ce31f41ec8e13190a1a6c2d28d3107be19ac14b8d1707ea34b42ad85fd1b060ff421c83ff0b1a15646fd840b1c7e0abc29b82391c1600fc7018e0512c2258c22c845b026e149435540c391ee15a414884030a462004237403993a200144ec847b01e2273c0a18129000a276423d82d31b3e099c4e787bb139a165424b89d301e2384c60482b51bc200e43a980cd16de05441d885e90ad21ddc061838282a3272c5c2850d02ba321201cc00513b211ec1698d9f04ce125c4e982550286384c2a281b71a1e2fdc0b081010016276423d8c4318a20f444e689cf058631646338c7d07b2125c69189d304aa14941f88545006e0b4c6cf8267044235dc6048c11056a378447183e316de0bf40d1829507560cc42db89cb170a313428680390ae20edc2ee83bd0b4a345c28c8d2d07ea0e6c1fb85fd07fe360c6cb858d0ab2101c0a88c84836f095c47b8b851bc235dc6878bf702c2040400589d9188631441e889cd139e0b0c62c8c6718fa0f6424b8c09182203d41d585b7189a15c46428e3f051a358433641299392238c146812882bb343c4e689cf05862fdc0b081011886314462c8c6718fa30442658693189a15c42ee85a500160f441ec8d231a620f7c0d183ab048e0edc1de8d170a320fd4696808d13a635dc32885fd1b060ff421c83ff0b1a1564347803f0472379471f864e82a3125c6918d0f13b211ec4e689cf0586310c5fb81611822068c1d585b7189a15c41de8d171a5a0e6c4e9822118b235dc6f0861b0782194c01f82391bca37f427d82a7047e06dc0f482330536381c6fb84210bb605442fb8d608287275c16941419a5a13d2066c0cd139904ee37a86d2826b168c3d285d48253273438089c90b461e942f2827b0436175208dc67d190902864e787bb0e02028207bc5990d1a1382078c26f0c79039633282f481c316d417140df83b204a206ecd9303dd03464e989cb0f7e23dc31840cf8b4e34c2066c5a30f4a033205ac24f096502864e7866f0ea6128a03bc2250241017e4da88f90b61015e53f8234809301dc095402387fe1b6a00fc5d90ca900164ee82b51a1e120c709826713a2001401b82d313ae2734165846113a6007c24c89db06c2008c176811b1aee012409a80571c7e00dc2418c43026a274c24c89db06c213a469189991b3e275c15a8bf7139e316438082c3019e2dbc074813d03460ecc3498c4d0ae203c45c2845705221ef409084630aca05740954057939623dc1d88257136a26cc4e5845713a623dc2a88999139e1c0414887bd051604842b2820b05c221141af88430d620a1c4cf80de80930ad468784610932046c6bb82ed0596274c4ed836105a2275c01b8483040204cc0248595093213a44e989991b3e275c24182b50146020402b89d711c6168c3d2825705ee08bc47b80b7021e03742a1405798862fdc5b781a307661a4c626850d0b2a276c69189d3133200dc71f89cf18b20b0c074813d0ae204ec5c284570f7a118c095855f02b901264e585f302d6273a011c2cb13a6118416989d7006e120c17e819104ae23dc068401f93ba0b2c230800505a627344e882671c26012405082ed004606e44ee82b504ce274416989cd059602840a1800513ba) (ReplayFast.packedGroup 6 0x276046809c81b303644ec41c7838e274205ac3e501690976427832e803f007c4eb425585a62772123c97d055508de4ef823706f9058e0b189d0832b093c0ca42438596277202bc9cf00ae0de20adc15b1b1509064eb82d2802f005c0098538846b007400c8538846315f4312419b900a126a0adcd8d09ce056a0c5c9d70be623dc048416383362a640b140518052014418b410393ba062c0cb405f8f7a25ec02f40fb81f6040c199422b93ae099c165801f13a5089e11e8d9682d705ac4e6421b8d46274210cc48f092a13fa08bc2bf1ac5039e4e48033022e039a0cfc19f0cd5083e11788ef07250826477821883e7365411c41eb93b20a3c2e941e9939201140ff842283cb276423d81e38b7e27620efc9d10f421ed41a441dd84a21e942e2419587ca06520eac36706de038a0e8c9d506320c6a0e5cc4d139e31a426d417393b625fc0b941bf9392168c4718208833f068c1e48c110d26313c15285c31399039670582a7033d03564ec89cd01aa03920ddcc5b03d506e63018e02836f272c5c2850d0a6906c64ee8499060102e605c8398833f0f1c1e286e683330834224860e832b121c26f416782ce19147044047808e0c7a0c7c23b07ed05ae2cd829e81b7198c06d416984721a046c941498bf205220b3c9db1be6088427c415d8b420d0a09fc18f027d051670982a6826304c4701414386d60d4c174413f8316047a09acd2313a60fc41f48d391a76179c698883b0b4a0cfc066cc790bb9003600689dc813b020c332825c811f117c4e7400d89060b4c04e89d913a2273c4ef8039001a275c04789d710aa214c4e689cf006e04fa047caa910aa27344cc87010942274c24c89db023627243d285a302261794066852704f60ddc086861502ca065404780d70ff624340fc849b050a20e445d88f505f612f204ec593139a02744cc811b13a2273c380800d0942274c24c89d7026a277c006803913ae215442989cd013a273c4e88037027d04d64e487a50b4604d413d891501ae065209ac1351399027616989df0072275c554884b1b3e37844e789cd058631645fb81610202310c6288c6718fa002c1e98d0f07b238fc4e88701001a128469189d3093237c44ed8a3709d2384c04e89df001a00e44eb885510a6274401b89cf139a28dc0a1409d93922db43d285a30bca068c2ea816505b60ecc3aa8753013a1a4c254815f189a19f4642414388de1c040de80c5036105060eb844a827f12844e9849913b628dc2c0816a82530b4c4eb411b856a277208cc9c916de06fa087cddf1aee360c1fe86e481e700540098017087d03b66a383f48187186c16189cc812727341dd82c30c35016e55480930219003600689cf13a21c044e6400d801a275c4ee82d2801b277416580c313b6260c4e8800d139e27341618c5917ee05840808c4318a2319c63e800b07a6302460889db10aa214c23789d30ad62e1407a83ab0b6e31342b885dd039204441128de101a2348c70987bb1c7e212c6bb8c8501da012c3358d9f13922dbc2d3850d0a6634c402d83df1a32146469683f51a1e156c1e085fd0ca6360c01f868881db232446381628187273c4e880c30e022732061c0c3092e2772074c8370971030e00680c3109603ca061c0f3139e00344e884a710a6215423780d1139e27444e6800d10a6215423789df018a277402589c9006e13bc065837d0906125424780c313ba1182061c54301da273c4e889cd001a214c42a846f13be03141618c4318b2348c6428c0917ee010c1d589d31a1e058460885b7189a15c43358d171a5a156c6bb810118a2319c63e869b0b4a34c463182970bfa360c21c800b07a60f641ef83f507fa277402589c905a6367c2c681c3006e13bc065837b0906384c71f87bb094e043c4e4803704de277424189d3001a273c4308367018603a417e410f8a8606ac0228d610832144c6ef84f481db0b4416c844d0232028c08f802101d903ce4eb89dd05a503464e987bb139617cc2b482770c660342062c7bb04a2031454282f8818700344ef89d113ba043c4e789cd058631645fb81610202310c6288c6718fa321434d8e1313ba13bc69189d301961eec2538c091822214c42a846f06f6010c02580c3075627245b7810d0b6e143433a8225189a084436c85710ac215a43358b850b4e14cc02d8d1901e634b41cd8d771a62351c2fe8d8308722fdc0b0810118a2319c63e800b07a61a6c0e483f107ea0ff46f98e3f181216340e181f3047200fc1e581671836132c0f2825905060ebc1498d61051a377a087c9d705a503ce6cf82d281872aa41378425117610c42ae80c30a9903c603f825881870d8c28840bf81e60d42040cc4d0ae101ce16989dc80cb018c62c89cf1a5a0e6c2ad84f70a49018e4e98d25058a1aa2004c8f1134a1f24004400d93ba00344ef405b98b20e9c4e74059898e15da027c13f033d00e600684e917ee00144ec84990b26275c23d82670942274c0ae83b30d26343c7098df11a4605ec4e78c5900b6273c00289d9001a12642c989d708f6099c4ed84a113a6127c249817b056a00dc4e88039009e201447789a70672095c1f182fd052a0ca432f81d50611013e00289d908f6003424c817b13a213a45fb859313ae099c25089d302ba0ecc3498d9f1a1e384c691849f00ca163c027825711c62dbc00289d908f6003424c82d902f6))))) (q (q (q (ReplayFast.packedGroup 6 0x272c09f89d713a623dc49c82670a4504fe4ee82d282130dec4e6826f0cce153a06cc9dd01b20b2c4e940d993ba036416989d681b3274406c8109127624c41b38197001e2754351813f08ca05dc4e641439bbe10546cc8477028504fe2b381a10da1003e4ee89df001e0c7c0cb8347027d03a607484ac828716340a140d9926a24ec29080d88287156411c84028213274421989351276277424c8109092e274c16989d7046e275449889070342050c232846f0c45050e4e6817713a1042629089d101b3273c3dd82b880ab099c16589d311de026a023c5e3008e015205ecc63019901f67098a551a4638fc62183cf13b201d403e89cd064e05ac5fb816102020f442cd80791bbe0b4c4eb8d9f10aa17e40bb83af031a0bac6878d39017a0dac19a814306f6010c4e781db09de321468b82d707b237c434d84411a5a097428d83f101da0a4a05ec9d9139a266413080fd04fa238446e80bd02560364084827304ed0a4e6bb829284e7211c139897487df00941f740df81be1a4c2db85cd0d29115e21f8c110b6e09a45fb869484570f3c115434f876a0f241e881db069d062621f8188889f35242fa44499a9217f21facd4907e9111e6a385fc8627169c18944418b4e34ca1f6c5a506250f5663d866a8327064c62843cb8326314a005c193001504060808c508793040462943b58202002a0f6c1ed07690ede0f683b6876707b462741a383460eca07ac1a30791037e07a83b280d701ac06f41118e221c3c08841cf839e273213fc5c104fd0e261c489d687170f2c4e8431b8636276a12ec70504b90e1604183ec825b343c096422b87a208aa1a7c69b0bf508ae11585fa825b04b40e28c84825b04b45fb81610202002c1e88c4318a104b61c284410202064c1e48c0901ea068c5c28b8316de0dc44ef834f13a21eac34b87bf0bae0b342b4812d13ba05ec1de89db12fe2734385870907160c9a1a7c9d707aa0d3a220c00b188631441e881c5190910fe07a83c8870b274c1b841db939e3164161838483b3272c5c2850d031106ee34681d903b60eb2061c2bd018505f64bf854702fa04aa061c0c3037510ee0a381ae833b17940ce89d6885f25fc08842fb830e0bea216c9d108de071a213c26705a60c3a163cd770a3d0a261448483058d0be617c8a85059910960a9863e8137026c1a84423939e1c043de84628507306c60e80170dea0a0a031c0630a760e6a210c57b13bd0f061cd864b0c5e0f021f3c3e7049e122a02cc9cb0bda16d402c440b927a24fc19c423193ba05ec11844039bbe37943274165939217940b243ed811a14a21f4cd8b114a36321f2c9dd059503962ac80e487bf27541ef803887a715a43e383d287bf0634130426998120b541cc422b83961a6a030c26913d20c0403081ae81a70b4c115401181a60eda007c011001e07f21afc9d3100a25fc218431387be0fb43178d3081c313bc18940bf9396275c2f989d311ee0d7c1d880bf01c10f7662181ca8087010c5c280f50b7a0e72021c04316de068c2de839c875713f414e422993a615a44bf869f071611ba021c9cf0086276c29089cd13a2071c4ee82cb139a274c11488f705a6275a1c5c9d311ee200430a835084d725fc2b5422993a615a42eb87c7071620043fd846f0b6a08a4135438b8a46099a040c1a30755010e1c5852113a2273404085bd0d46010a040cc850cd602021e9c5bb11f618b21c5c9cf0716274c16589dc87170e2c16989dc877b2774241823087170f4c07a8b8513ae0e2c0d18b6f077a2fdc0b089dd07ba120c118839d18120e621eec7c711ee15a4238835b13ba0b2c133833101f20d421e9c5bd07390f2e2f28516874f2fdc0b083a6877b2fdc0b08521073a27341d3c5bd074e010a1ddc52b02e10ebe0868004874f1b1c35c8c09183a0e621cec0810dbd0e66608869281c3272c2e080e102410e5e34d8c84872727540648548871703d40d18b850bb22dba07bc3ad049a03da1c4c8e30bbd0e166338c7c851b277c19a828c8703306c60e86f10dee27aa06fc39d0a7e037a1bbc60707350dc616589dc824b0fac092431f863e277a152c9d5139a272415281ce86cf277c277823686c302dc220435f93961ef43194035806a074c0d5409b81360ce21acc7a505f90d3609584ad0b661d3a0e8c9d5041a074219fc11b06010cde36e89de865f04bc03880e282d727343d1816a84c7272c3df85f300b1088e4ea84d9044506ce13181b3015a04aa194c6270c350c96165832513a50b9e696839b05ce34ea192c26705a60ec2072cdfb080e0392053c0a701520bfa108c497023608442378321903a082218fc4ef098502ee1bc80bb05710c6e4b186e2863316cc44d8892862b276c4d3880506b902064e68c430101082610489d28493272408a861082b70924001815a8617121408d8300861313bc19a850e836311ec0d842fd939a167429342fb8c76047a17bc50513b50bd611a85248047377c6c283fd044e008a173c39b0ca220ec69c42e3847208f46c942b5801a0c02155c5cf03710a96089810c853f13f427783588463277424c8300839f27544e485e511c61e942d1823105b5052e0a581cf035d0a5e27989d2852b022c044850d0b96272a13fc1210ac611fa0c9c193183604040b08bf71472307213bc48d12e5031606289d0825304a44ee413d8a1204f20cfc533033d) (ReplayFast.packedGroup 6 0x33c1da83d103920c4c4ee817b17ee274c4e782c318b2272c2868e130a42343c14b82d31a2e367c696815b188632141db82e70c3611246c183fd087216340e1817113320b24283816b1c7e1964157803f047100d600782510069043e4ea8d63047a186201acd2316de272407a81d900ca0f240ed83970086033c1da83d103920c4c4ee817b13a6273c68780370906150c14b80351a2e06ac02289db1a5a056c0eb83110a4a0e6c224817313ba05ec14b8e131aee0b4c2cc8d831b3e0fe46cb858d038605c471f810f083600340cb41719c7e2754163823903ce05c415740f393aa0cd41f08037091209cc079819882e30a34201407987920f741cb40779c063814098851b12ce140a03ac58d1c7e12c2034c32f139100664cc8d3900320bb409e400f801e09544eb40198a4a006469c860705de16843aa8068801f003c1b8856113a5003e4e7802313a615a4007402393ba0b2a007c22702e627244e589dd006e008c007800116de03d40ec80650a1a089c6f88d0f1aee0b4c6cf8077190a0dc469189dd02f6120c07a83c9170a38fc161825b1c2626641da807900ea166c0bb81970af21b141548bf707660c341d781d306d60bac20b81391ac234e40b842a98e021e8c33382f90e5a1ca20b8cddf02e1003e4ee89db0932003a113c9dd02f60a5a0fac36b075d0156402805483df08f47098e3f0775008e011825513ad008e4ee817b052e384c2748d6313aa27240968d0f16de03d44e782c300460dc42b489d28047272c5c281d90a1a1a4c6218c850792072c62683270d361b0c30d83ed1a2e04fc15483c1047635ac6c2822707fa008c16382d303de367c0e182391c7e0aba011c9dd05b205ec14b837113a6120c7098e3f05a6367c01181f5067e10921accbf70f461b3436282f883eb131431d81f4864f31644e783b7042e2fda18ec56d0639001e3d087b50ea2001a18ec2e502410c6e36b807c862f0f046b542ff9822019217ac9cf134e11f216bc4bd00ad0ae612a82b880ef159c03b42b9939e1b343d289d70e021b1417c42b38eaa16ac04742618a4a0982014c28f09b200a20b6c9d507c201bc0b6413f9a2e04fa04bc68b0dad025604b8094841b27540a38273087a083214dc4ef06f504fe220813e82071a1c081429785662772084c9d9051e0b64084429393be13bc1bd4095812a081213bc53d06e508ce1198e13053509ce4ea828f09b20c5a134c201004213120b6c9d5051e13641b24069939a26640a7816d00d20dd2132c3b70c36343c32c82f502e90986313861c8373173c2c1864d037103966c183f91b2e0ffc2c680e4848b274c400809a846313f411b414b88f6052a116c267045e0ee417f421586b227320f2c38f14c20e520e2cd190551032e065837c83470edc343812308e5068634d8c8482fb380c4b38e04807f35dc01f416b8bc20b144e9415b81da047c1fa415985d20dec29083aa82af02c41348bf68287302422b413f8d22113c08fc62f1a5904466b088691ac504260f2811e82071abc27840b7816e199c4ec84d902b103664ea810d04c902ce4ed835d063617c2058c1a30d2616dc2e6808080cf0f34033407d9886273430483d50586316c343406984a20d82033c23902b6364a032c4e90d2501862748686807b27544cc83428017273c01e800b13aa099c13b89d3027e275c49c8935121224c448383670a42273403089dd0266040c100406188ca10c42b388f511da07e44e885410aa20a7423f89b3014a12e201ecc090016358c4ea82771a46274c09f8d9f01b2384c71f89df121224c448389d1190a10bc08880b10b7216ac2da8d77170a13bc11e8335051a0d9c21f845706f604246ef83c904de310c2338043039608ac2f0869b07e2033c11d869107ee360c1ff8d970b1a15642018239058e0e6c6968d0f1a2d002e13b89d304c204fc4eb80d9010e27744ef8909120e0b641688a5300fa002c277831f05260dec29089cf13a2154401e8231085e04cc03a85b9030e047c1528197089a125421a8553071a0e44034824d07d6019c030403d93a2273438089cd133227440b582728017277c27789311272036409f89d704ee002c14b84650b72273a005c9df13ba0b640fd89311272036409f89d704ee08b4210807d04ce274c49a82b908ca02cc0588293001600f401689cd139e27440cb82170f76073c14e83df0aa6238422189b5115e026c16b400b9212277470980d9027e098413b807d1ac224ec4eb82d905a208b46bb82b908ca0dfc4ef81fb0206302400580b10842343c14980b3068e348c4e98d9f1c7e2aac4e88c850342273c2da85ab170a10fc22b83c907a207140c38197086e0c7420c8ddf00ca274434b824502fa08541cf406597ee0ebc1ef81570d2a0bac47189cd1886073c2338d3916de0b0c62681cb0a1a15141f881ed0d36316411d860906ae0edc1fb8d170d22186c1ff80651b0619640a142d781d20ce20a1cd6b02850ae64ef89dd05b207ec03a827713a6242448389d1020610bc4e7410393ba1264081422d9212241c2a889d080fb277c03e84ef13bd01f619a827713a604fc4eb80d9010e01f4107836306f501f64ee82d105b2099c13b813f13ae277c49c893101360ce421884650266047c11b822d007a274403e8196852726644e6427793ba0b2a139c9d10cce1e8c23482cd0e5a0a1a130c9dd0596)) (q (ReplayFast.packedGroup 6 0x7ac1398029008e099c01984af04f202d20e3c4e9073105f62c6817c837f04a402741bd82521b9a036c9df00da0cd44ea406d807e27644ef89d509b201b203fcd7f00fe19fa06cc4e901b101b603689da80eb0fdc25d83ff00e906e64eb8592836b05042c686e70ade04a20bec5ff1bc227640be84fb054e04a4373823f036310240c482211be106be6f2817c834b343c1f6419b883e38220cac1e7080d06262ac840682fb15646fe41799b0a36620b8cd8307f505966c18d9882c30ed41e841599c7a10320a5ce3d0789050671f840c826338fc1e341299c7e0f1207dc17b036100a601489d480db0a6c4ef406b80da01aa06dc0db139903de17c89d081e707b4072c0b1076501965c2843f03b2019462686c31a2e34b400389cf134e1c041cd807f002a12b414e40d983121a4a06bc23b07f102f61bb8d6a81730f34130403f84aa00fa05ac20b0d9e0ce2057c9cf0e020b5a048c6c3190901e618e812a807f277401f89db02f60ef201fc371000e120c0bd89d3100a275c477803f04ce0cfc1a84077800e276c15c819a80bf273c62c82c30179016e155864703710126098817d02f201da01dcd0f09e1001e4ee82d313ae001c10b89ce800f27740bd80070932065a018cd390afe0cb41758444803304c40be824a800f04a44ed80190062001c1b88c8517ee05844ea803b188604040ed869b139e1c04096823d1ac6276412d8ddf1be238fc6bb80491b3e384c07286c300863134058867b16de071c114823102a901264ee82d2801f120405a4007807627740bd89db003200c4241837113b2003c02489d313ae000447b80371332273c2118291000e1fbc133820b00be04ac0528078800f273c00c804913ae0a444ed803106e227644e98007044a1852003c019139e1ef4380804913ae016c4d989b506e2274c47b89dd02f6276c01889d9001e120c0038301067e126c1458933126e0de2003c9db00320dc44e98049006227644e787010586108c62c803b1a1e384c6cf8d23025a266412d8ddf1be22fdc0b08e3f190a10040b5800701ae0e9c62183c9059d001e1b889d30032276c211804913ae23dc01889d9001e082c4cc8401050a273c148805b136626d400085f30256210405680a5015e001c0f8866108fd01e6112827e80bf1c0418881410a0d016e00c83710092274c4eb88f70be60244133404993ba0b4a007c2b9001d00c64ee817b13be00ec23d814b0062275419a816d07c208341004031939e27740bd803b08f6277c00c89db17ee058471f8c851aee1c040968037188604042c989d71b3e17cc1b889d31a46017c47b8e13032e099c19f800d03b60b4416c8493093e024468782eb051e1a6c4d98d391ac20fb41ab828b04761a446c183fb009213f4018834703f6051c31b81af049e06d407b82fa80930a744ed403193be05ec71f837d00620dea01fc2b9001d006600c89ce8063135407b4019807e367c5fb8161170a037c1e48df113b638fc01d8c851aee00644ea8d63047a00c44ec8ddf04b6384c0968c43189a072c34d80e50d8500c64ef801913aa0cd44e589dd02f600ec0a5819504be13ac024402393be0cd412f4019807e367c5fb8161076a2e1406f83c907a2272c6f889db0062276412d80231a1e32146218c4d1c26348c4e98ddf13b200ec01b8701058638fc62c86a7003100c601d812d007e367c5fb8161170a037c1e489cb13ba05ec71f8c851aee052c1658c431a4631340e5869b1a1e0fb41ab8e13032e003436182eb051e345c69c80311ac2056c696839b0b32066408f86728093275426c833501e60f84147824d04460e4c1958030807f2774169403b807609544eb403b807627744ed817b052d00ee4ef803b042e273a01dc9cf007627641128bf706e2274c4bf89c90bca1e94642870100960b7435086c50d760c4401f804913b21aec18886c5139219ec38082c304b6377c5b680f501620f244ee817b13a6348c1da87a51aee01e419a822513a625fc4e485e50f4a238c0df89990002016c2be846f02ee02e4043812b0fde1fec0d2829f0746083c07d40799ac6343c1de8df104aa367c0b881ee8093275447181bf1332036201fc9d3139216742cb81210c2a20041a881f9117622bc1a580488077273c4ee847b02f60dc44e9897f139217943d28c850e02012c16e86c5136a26cc1338301037a00ec4ee8b6d17ee02c469180f51aee08f419a84d9066e05640218079069e1d543a98313019e05ac07683f7007d00ee4ea88e30b4605942be803b04ee12b40748616807f343c01f417185fa178201fc335090605ec1478593032e367c006803f1a7205c41768272823f35dc21c811f1b0506666bb83fb07ee360c11e8d61027d047e223811f089105ce13a83e902e503961898119047603920b9c6b50575036e3d18083011a036a06cc57d01b2030402d865682e334e400982f10331018e68c8d2d00c50076638838518dd006e00e801b0c1501fe03f808302d50056045808d02d5004e00980150c150466687813e801f003c4ef40f78086052c07b8d170d59003e1b8800f0ad2274a01fc9d5047a35dc6b18e130d22360c6cb858d038605c41cd839d09e100d61ac8118801f003c4eb89dd05a5003e1b8800f139e085a007c00f13ba05ec4e989cf052e05ca007c035001e35dc6918b8516de272407a81d900ca0f240ed83970086) (q (ReplayFast.packedGroup 6 0x4640b383ff080a05043738129033a187c2c684bb02ca36342738259027235fc0608473003a049c1d2806282070ffc2c68102816b02d46f04169838e0f2a0b0c1ed0795027e04f86d28207187c0c481bc80e701cc4eb40978a4a05a203ec09700f903b66bb823d02c20b1407640899ac2022206dc8f1048d029625d81651b1636342738d7f115a11cc081867e812b025419980a501b5027e04f820482e3274c477835e82c3348c0b08d0f09e105460e2831681e305442f7817081b30914095408f9aee07cc209862701b102260788089011d07c61c088a906b5018e691806281e335844ea853101e2023e691808f13a5019e30f84090282013c094819d028a3814276806709b9007e00f89ce836b06740da81be837b06740da81bc8337066c05c861883df08f40a8401f803e277416540d3825213740a240619c0e075a00fc9d3003e272c03989d711ee034c4ed89df13ba27244e887bd139a1c043d280f70436065c08d856904ce13bc01181ef066211d44ec826f01f201820f7c3350525034e4e4801f1396274c4ee89d5023e1f1c4eb805911c627444e68701085a214c06941c781ea071c03641ed828610fc17f41319c1a04c20a2ce0d0289075e70682b0836b382c098419d9c1605120a0ce1302810566709815882f7384c1e1417187ea05c20b3c23b02e103b607683f682c30fd41fb415187ea0fe2072c0e50c5104961e0844881d30f046b6406180c2272a063c0c7139901ee0eb89cc80eb05444eb406b874201aa02fc69b0456069201ac36b0071007e4e7801f07ca274a00fc01f13ba09044e68216803f274402f89df13b60f944e687010f762db407a806d0792007c4ee82411c2637cc4e48c8502fa012c4d989b5023e1a8434f86a31b3e065c133811b1886072c115869b034a00d447781b50ffe082410f809b0d7a03a402b40359aee13bc19a823d051a0d9c1bd89d91bbe010c10a803503ea358c08c80751c060f5c21583a1070d017e4ee824113b6272424c89cd032e086c02540559c06381402f805500f6114a06fc2830d0e02e202fc4ef0502058422840558502037c228403f9be6379c6fb8e0d02ce015200fc01f13a60f9200fc9d1139e273438087bb13be272400f819d0b3d007e5b6817b00da03d41e48c43190a08ac0e5869b139227343d289cf13aa35844ef89db034a08ec00f89c9139a1e944e7870113be00fc4ea89cd1332047c35082a513ad00fe0ce86e0803f27646f0822103da277c1f28d2318122db45fb808113ba03d403683c91886072c642869b1c2637cc4e486a3023e1a8434f819713ae367c0928267021a00e4471801f05d62e1469c8d0f00be00fa0f6c19d0dc104964e489d7024a20740da89cc82f727744ed817b052d079e4ea899910a6184a02fcc4316da2fdc0588c4d00be2732002c005030e065a0ecc4150173380c70284ed017100d6691803483af167415641d3839a125406441cd886a10cc1c341a988f6106c0d441b98436012c4eb82de836b2744025857508dd04de6bb823d0975043e6bb810e81f72e144e5801701f5017e5b6805f1391048e07a80b107920394314869b027e1a4409b819e80bf017c091831a8343039463140c78cca031c14341178a62045c0ba405f86360b543138bf700bd066626984e304e106166bb823d0399048e5cd8b9902461924239417d93a21eec1c540b5816a377a0bac41505c505ce11e821280030004217416187d6190a0adc4ef04e1004e6bf80130cfd055e0808160820b139c082413b80361b2a068c9cb01a20164114408b8d0e145404541378036005409b412593ae17941c4411f85a62772088c1731839018e0318d6a820b0ea429c40fb824e030a045cb6d13921a1c26583b70346022c14c40df81920f6c09240db815a081206ccd0f02e902de0c4840904b637ca05ac2210b110246292867e811f14c40f984e70d0a104a03bc561027501b607a8156806b033c01a406593962e1428680f280c323dc2ec826c80bf03cc3044055856204c40de404781d212da01fc0cf1a2e066469683ff0736101408f81b4806b162c0ad403393ba00cc4e982ca806706e401f89d913ba00d401982cb000e212c13389cf02f6001c2dd87bd0e0223cc23c8593052e0ec44ed89b500da023a01ac9dd006a274c165403593be277401f89d90066090c69180070b26343c5c2843f006a2fdc06f83c903b6310c626805f06ae04b40d28d9f139605ec07d81b9139e0b0c4778e130a1a0afc6f08267032e024400680771a2e0a3c1758b6f02b634b464283271ac234e4227839b0c3635ac023403593ba05ec5c2843f139614340dc80070066212c01f89d90b2601540c28b6f01b20f240ed8d0f1b3e11e409682cb1a461e8c05a89cf100a23bc4d3831905861c0462c8e13057e378413381a1067e095c0d2835706a2310c06d80b7006a3214030806502d608ec6b5861b088e011e109865907f2011a02ac9dd007e276423c803305961e8c07d8007037202d44e7884b100a23bc4d383190e022a144d989b504ce036c0bd833f00aa0ce4095820701d204141c183150d4a1cf416640b79ac2044405b886b04f503ee4ee803f01f6276205ac9dd007e276407d89da80db26cc19f828a808f10541ff817c8067277416589d513be0cd44ef89d50372001c4e988ef00da201401f89d913ba13641f08479051e) (ReplayFast.packedGroup 6 0xcc01586a31a1e348c4e782c3190a277416989d702fa2dbc62c850d01da18242788b85181205a40ed869b06ae04b41f68217006e2fdc6cf8a5305a237cc3dd870113aa358c0918c4303de032c00a861b02e616340e1804d0152285c051844301c618e402280711bbe182c30f8659016e05d426e814502f604a4373404d93aa2744019802b0d46273c1618c8513ba0b4c4eb817d16de316428680ed0c122e1410b80371b3e294c4ed89df032e1254026828f09b205b4257814d00a210ec100404d93ba27544e88033139e085c007817d1a46343c6428c0916de05a40ed869b06ae13c409683ed17ee14346b1812303de310c00a81730b1a070c04080371be6276c62c8ddf0c3e02dc0338d77061235fc11e81e9009e093402a402b9a1e348c4e782c3190a274401989dd05a6275c0be8b6f18b21434076860909e22e14604816903b61a6c1ab812d07da01b43808217006e2fdc52982d905a21eec07b80c502c602a433c802b009a277401b82b706da07dc0068187060101366b0812301e22fdc5b789dd13b60b4c16c82d1009a02ec0bf818707de07f2026cd0f1a4605a40ed869b06ae35840918d9f1bbe0ffc621801a805727444e78217006e02a401384cf13b627540fb8203030e155c015844b09920114144802d095e01444ef819900a6013426b8219060503760ce84dd02f60372011c0250045006e4ea816100760afc00d40939bbe00ea011c04b018a080a00bcd611a1e348c27889d318b2273c0a086e70252067431080730126005c11a84cb0b32149401140dd9c0e08cc37340c39afe14c404b40ab833a04a43734097835e06c40a086e7025206740a28e030bb61372031c1611aee3584072869b07da0d5c091816707fe10140a086e70252067430f858d002612ec088819e80c327644ed8e031c0a0a0c27684550a8a018201dcd0f1a4613c46bb89d31be6276c6b081cb0d36017c08c816700260ffc2c6861f081205043738129033a05147018e0509da137422a80968037348c4e98df31ac2343c01d858d0c3e10240a086e7025206740a2828309ba030c15e853100c6076200ac67f0156006c00a403b89e2358401d82130cfe02ac00d83f2802b00541f9401389e235dc009404f81ba187c0ce817b009e08cc70384dd0a620b4c6cf40d593a20c92060c6910cfe07bc0b9810280c3377c4ec8df31a46274c68780c3057a018c6bf853109ba04c4027812900c2066c0eb40679a1e348c6ef89d91be6274c6b189d5002202ac0b9858d0c3e019c05b84150282037c060406780ce187c70180b7036900f60c6803c818f0acc4e74041808207fa041c5a9068501fe4ec80c706160352009c07f0106004a07ac32113a502363028601061d011e4e98047095902164ec828f090601bc1b781e3040100ee4ea808d010a096400a8d61042600ec33f40978a8a025a06cc9d311de276c4bf89cf014208741b4867b062a185421785b308da0362079cb831886182403e80f501e504062988d7f013f19fc00a809e802735dc6b089d509760594009813880ff358409f84f11ac2275425d816500fe0962067c06d181214d406740f5852a11ca076cb85028630240db80cf8342145433440cb98121a540088295034502ee4ee847b03520ad2000c2250001022e045812881670ca409240b19aee08f433b40ab8652054203ac1ed01622e1403a8b6e812b000c4e988ef003e20144e4809b012a165c30a40038006277a047c62108120564047804e813f018c33f813b0c35023e0a5808b833a051405a84dc80e735840318d7f0111016e621808f1399001e6bf81790b1a001a011c4bb0cfe16346bf8007838614c40ca86210369000e4e68003000e2742001c9cd000601cc10b89ce803b04a42c6861f0339000e4ee8003139e27244e684830372094a001c01f139e19ec4e489dd139a120c03989d312fe007419a89d10bca1eec380802309fa13bc14e80bb0116276426c828f0bc607ac0f1804b0d461a7c180858f001a09a409981d1085e000c40080b28047007419a809f003e01cc4e789d101a227344e4801d16da03d4621810100da072c0ab82c318b212ac06681c9034a348c6048bf701020894642804b0c12033c07689dd0046377c35086a3003e096c11e8335090601cc6bb830106f60b4c26b81f51b3e358c1ff8119026e16340c481410dce04a40ce861f035e37c429881271afe078402d409f84be2762045c7bb13921e9400f897f0cf6089414f88010ff610bc25685970ac202ac04f405b877e018a00ec9cd139e0b0c5b680f51886040403681cb18b212ac06689d3003e19ec4e489dd18122fdc040807313aa358447185a313a217943d287bb0e020344089810505b615f46f08b8501161abc02d84fd09de02ec6f8815f003a367c169405b939a273c1618c4316da01b462c84ab18122fdc040801f00e627544e88105170a022c35789dd13a6044c4ec8de10e02272447187a50b4617942be82db01a2358407a81010396033424180cb02fa012c4d989b50d461a8434f82d300b60c0408682d91b3e1acc00e837b0bb607ec0168306819715e406586b2824f277400f848f03a5044e4e6870113aa007c4e481131332079c0e78855085d04164e98291045209aa068c7bb13a625fc06840c1833a06fa047c531020a023a00ec0f5020201b40e58157039206945fb8c091aee)))) (q (q (ReplayFast.packedGroup 6 0x1d41e5802b05260c7c20b80431886024a016c9db002e27444ee82d313ae2a1400a80270066273c10b80371b3e0b443808c09190a012c0628b6f00da05a402489d1139e1eec4ee82d313ae1c0407b89db002e2a1416889d3009a0f4c08e810b0146155c016831e809b00544ee82d313ae274400b8a85057e348c6878c85006630244e7804b16de05a40ed869b06ae04b41f68217006e1c0406289db004e35842868bf71b3e0b6416882c318b22e1407681230c12035c026817f030e0fbc0fe404d93a200cc4e7821717ee348c6878c85181205a40ed869b06ae3584091806d006e02ec6ef8c4307fe006a024c31f00860fbc621803b0402061c31c8dde805726d44d98a8513a6273c3dd870111de097423787ff01ea026c35e8052804f27744ef89d1139e0b4c4eb821700321b8435186a10d3e065c0fa8292803327440ee806f06de0804174802d0aad00564e889dd05a6275c00b89b513662a1401989cf042e00dc6cf8a5305a2099c6f989db1a46274c380812d1a1e302464289d51ac600540138d77047a0a34149831f1bbe09bc0218c43027a13c40c981db0d360fb409f818f026e0ffc2c6861f081205043738129033a05147018e0509ba115404880b0802b358c4ea89d113ba0b4c4eb80170a1a00cc4e78217006e2fdc6cf8df313b6348c4e9870118b204b46878c09190a2e140b0869503b61a6c1f683570056348c6878c8513a200cc6048b8502c2076c34d8357025a0fb40a18d6313aa277416989d7002e26d44d9850d139e085c5fb8d9f04ce37cc4e987010586316447780a100321a8c350869f0eee065c2b6811b188612ac30484f1027e07bc00a8b6f011a15d40a7846f008e158407a402b9aee08f41468293063e063c6ef826f0086310c09e801507fe13c409f801916de04dc3bb807b0b1a05ac30f867f0182102405880df021e00fa013c9d311ee27442b489dd139e02841e9811d0092009c35186a10d3e065c08d850108ea03d405687f900f1009e6b189d513a200cc4e78217006e277469189d30f761c041618c591a1e3024642804b01ee03145b781dd021601b40b48c4300de028c0ed84ab00be061c31c869b0c1201146ef835709e2149406040159a1e348c278816103b61a6c1ab8d63024627544e989cf05863164132801502ea05cc2c681c30c4210240a0808b0dcd00666918d0f190a27440198c09170a05840ed869b06ae04b41f68d6313aa27744ed850d139e0b4c4eb8217006e367c52982d11be6274c3dd87010586316402580f7018a2dbc0ee80ed00de1824100818709e2155c31c8197008a11346ef85250852380c060401780320f844ea8d0f13a232140198c0913ba0b4c4eb89cf02fa2dbc0b481db0d36348c1ab8d6105da34e434882c318b2143413389d3031603b430484f107c6009c33f8d771afe0f844ea89cf13ae274401989d307c6009c687812d190a30240be8b6f02d2076c34d83ed1a460d5c1618c590a1a062c076860909e203c40098d9f0b1a070c6bb8b851ac201b410b8bf71be6310c02d8621081200ec05a8016804f275c477884b04ad00664e789dd05a6275c4e8870102fa085c01b826713b6274c3dd80190be6062c22185c913be275415b854300de13bc22682008033348c6878c8513a200cc60489dd05a6275c4e7817d16de05a40ed869b06ae04b41f687010a82143410b803717ee367c52982d104ce37cc4e987bb058631645c280ed0c1213c401586a30d3e01344cc810d003201344cc8d0f1a46273c1618c8513a200cc4ee82d313ae05f45b78c590a1a03b430484f1170a30240b481db0d360d5c09683ed042e00dc5fb8d9f05a2099c6f989db13a61eec3808c43027a032c13280b30c3603a407881730b1a070c01380a9142e028c2218349030607542ab802d0162056c0474027809a343c4e8812d190a00cc60489dd05a6275c4e7817d16de05a40ed869b07da348c1ab82c318b21434076860909e2085c5fb8b851886032c05980f10c36274c3808037133204f413280e902e6367c2c681c30a8200ac34f810d0d46294c1338df313b61eec01389d10066273c4ee82d313ae085c0be8249009a343c0968c8518122dbc0b481db0d360fb469183570586316428680ed0c1213c45fb8b851886032c05980f10c36274c3808037133204f413280e902e6367c2c681c3005637cc3ba82c902d60f5c2398405038205043738129033a014431040278886060c11680e7008a02c4070808e8033358409180f1004e02a405180a703be110c1a481830c7201143d38d770026377c621813d0a8a00642c683ff0c3e02dc00a804e804f343c4e8812d190a00cc60489dd05a6275c4e7817d16de05a40ed869b07da348c1ab84f1042e2fdc2868d61024603c435180371b3e294c1338df313a61eec3808c43002a009c68789d1025a32140198c0913ba0b4c4eb89cf02fa2dbc0b481db0d360fb4691835709e2085c5fb850d1ac2048c07880371886005416189d318b21c044cc813d04ca10540bc8d9f0b1a070c2a0869f021a099c6f989db0aa200246bb805b0c42102400b822100c1009e221818301ce13240138d770d320ea4003404f9afe013a004c9d30646275c4e787bb11de002412b898512f21afc47080ae8013275c4e989cf0f761c0447780f50012095c2b086bd11c2014e023805680a3045c058404d93a2) (ReplayFast.packedGroup 6 0x1c0400b8d611a46343c6428c09020a2e140b081db0d360d5c09683ed13ba143410b8bf71bc2274c4bf87bb0586316404c804b01ee2dbc3d380cf0246182427880f10042273c4e880330f760054380800f1a1e04b46428c09020a2e140b081db0d360fb46918357042e002c06880171ac214345fb804b16de048c1618c59019e182427880f101ee1e9c4e9897f013227644ee8de10442099c1698d9f07fe310c008861b003235dc0098073003900866f8826705a600646cf8d7700260ffc2c68c430c3e0044204861b028201cc010402393ba275c169400980560022010c0d30dcd00762c681af004100664e9897f139e19ec3dd870100ae011c4da80da802f27644ee89d1139e085c23c87bb0e020a3c042800d03ba03dc3518300801f002c4ee82d1002e277a005c9dd003a002c4ee89d10066273c10b8483006e274c00a800f0002215438087bb018e166c4ef80d1133225fc33d80230d460c3403b8019013a065c09580350ff60a7c1bd402393a200cc4e78701002a03444ee87bb01ee0062005c9d10066273c00a89dd01a21c0400789df042e0b4c6cf89d3000205dc0438483006e04145c288550f76031c2cd821d026614342c0899904b625fc33d8d23025a343c604802313ba273c10b848313a6274400088550e021eec063859b043a1604068899912fe19ec233800b0d460c340cb8077039a003409588a70079002e00589d312fe19ec4e887bb0132058c22e812b0ff603fc07e894f115e22cc20540239be2008c351830d00ee099c0cb8467001a04ac0c687fb01fa09f414f88a70a95008e4ee89cf042e2fdc4e887bb0e02321402580f7018a058c5b787a7136a018c6ef80bb02fe080200ec9d705a5003e4ee8015139e2744019802513ba09044ea801504b6274401989dd139e0b0c62c812d1a1e321410b89df17ee0b4c6cf801d001e37c4013804b13ba27446428033181204b400a89d51ac60f844e7821713be0b4c6cf801d04b6003c6f8823d1aee2fdc33d8701058631646878c430326076c34d83ed031e008c5b787a500f600a402186090956050c11b8b8509fa0554114402993aa08f46bb8d631a46274c68784f1027e12ec2c681c3080a05043738129033a187c3108ddf016200a405e402793aa08f46bb8d6318122dbc0368169188612ac0e580cd026a063c011402581a20b4c4eb402393aa08f46bb8d631a463024036808109561824278813f013e12ec0c280b103861884010c195004d003e4ea89dd13a2273c10b8483006e003c00a867b13a60c2416880210d460c040e68495091e0324126806b035500864e88033042e120c01b87bb0e02060407b80c503ba01bc03881870896011428e401d939e277c11289d312fe19ec3dd870105ea03640b888ef043a20144d3800b0ada048430a809b08d60d3200acdf313b6348c4e989cf13a204b46878033181232144ee82d313ae367c10b801513b237841108021005a00844ed801513b208846f089d10066273c4ee82d313ae085c5fb8d9f04ce37cc69189d3058631646878c09190a008c6b080410d461a8434f810d188601d40c981cb0956017c34d860906ae13c409f80f107fe101401282c1028200ac3738013003901066918d0f190a27440198c09139e277416989d700962dbc0b481db0d360d5c09683ed042e2fdc040806d0046358401089db002a27641108de11b3e37cc1618c59188612ac30484f1027e03c41ff840502821b9c094819d0c3e163400982bf013e084a016c9cb1706098c0b085bb03b61a6c146831f07da0d5c6b0804309e204fc078801307fe1634202861f004f050405540259b3e27440198c09139e275c10b8bf713a61a8434f810d00ea064c0e58c8500be348c687869b06ae35841618c590956182409f84f101e20ffc202817d03162dbc5c280cb0c3600246bb801300e60092004c6a113ae1a7c08689d3030600242a840258b1a188406e40238042277400a89d913a2273c16989d7042e1eec380828f010a00340ee80f70d46065a010c01513ba0b444ef801793aa27640b684d9021100564e88033139e277416989d7042e00dc6cf8a5305b20b444ed89d30f761c046048c85002a272c5c182630ad217cc47b814302c216bc2dd82e1002e277c149831f09de010c6218021139e085c4ee89d10e020dac0068197043605fc0118186804300ec6ef84910832103c006805d032e054c10d81870302012c0628025004205bc0d3812f0545005e4ea8d231a1e32144e88033181200545c1816103b61a6c1ab812d07da272c4e789dd05a6275c4e988f70be615a43dd80591b3e294c13389db0e02005c35186a10d3e11bc149828d04de0c0408d850108ea02fc3f980ef0eee01fc0d9401793aa0f846b189cb13a200cc4e982630ad223dc2f982e10b5e302410b8bf717061a540a180371be6276c69187010586343c642804b018a2dbc034828d01e6181c1eb8ddf09e2030200ac9d10066273c4ee82d313ae085c01b8d9f14a60b4413389db13a61c046048c85002e2a144ef801507c20bcc1f189d5001a177c180821b02fe061c149831f09de012c06280a30042010c5b7816f0a5a310c0368169022a00ec6ef810708320bdc18281a70542010200ac9dd13b6274416989d7002e2a1401989cf042e2fdc6cf826713a630246428015004e00b435186a10d3e065c086811b001a)) (q (ReplayFast.packedGroup 5 0x5844e5850d006e2fdc3dd87010586348c4e9812d1a1e32144cc825b0b020004285817705ca166c5b7808706860c341ef80e500ee064434d83ed06ae048c0b3826705d634e4621813d00ca096409586090ff6229c07e84f1043e19fc11788af03ca001c21a8df0802b27646f0858f028e310c17581ad0396017c69c80770d360d5c348816707fe00545b785730a1600742e889b3136a264c47680430702316400986870b1a186c0398096802b35844e88033170a050c60481610396321402f8d771a46343c34d83570d22059c1ff80650c1213c4009867f0b1a35fc04b8531011203ec09c401193a200cc4e78217001e27740058421090600241a38345030e065c01c83351ac20d046cf8d7718122fdc5c2869502c2050c01b82c31a4604b46878c8513b6125417582011a720fc462181cb0d360d5c3488167004a002c00483351ac227440968d230066273c10b800f13ba10842418347068a061c0cb803913b60bac69c83f11aee343c6428c09170a05840a180371886072c34d83570d22059c24a848f031a0d046cf89cb0a1a2fdc16189990a162dbc0328609002616340e1801b1bbe105c1f38c59001a004430d80148037002c00483351ac227440968d230066273c10b800f13ba10841a38345030e065c01c82eb1a720fc46bb8d0f190a30245c281610286310c0e5869b06ae1a440b382c317ee06344cc850b16de019430480130682367c2c681c31396143400d402593b237840a3863707fe06b41278c59037612ac05286090b1a025c2788100801327744e88033139e085c01b8701001e274c005814906820d1c1a28187032e046c012800113b2163c31b8267018a0022012c9d10066273c10b800f13ba002c2108347068a061c0cb803902360cd46b083411b3e0afc4e988ef18122e140b081431396143401b8bf70586348c0968d0f190a007413382eb04022dbc69c80e507e2310c34d806506ae182409184f101ae19fc109858d0386008c4ec8ddf0035008e10b89d10e0218dc00480c480430cf41aa833b021100764e885e5003900164ee8353067a0cec002401d91c6109a00bc2d313b900566f98d611a46274c68780730c4210240a0803f0dce1074094841301720672007c00b066a2752006c6410759002e1f280230016274401989cf002a034400780171ac2348c6878c85181204145c2816103b61a6c1ab812d07da085c5fb8695028627644ee84791bc2274c4bf82c318b20074351811f0602367c1338c43001a12ac17586091a7213c409f867f01e20ffc0048d77002635fc2c6809700e614c430d8d8b1b1a139c34388ad08e5007600589d10066273c00a80d1001e) (q (ReplayFast.packedGroup 4 0x277c00589dd068e0d140c380010906094a000c00b00020d044eb400193ba274401989cf042e120c01b8bf70586003c00584211a46274c0968d0f18123214000810511ee276c00b801d1b3e2dbc0368169010200144ec8de100423584003800b13ba003c4e7800513b2005c01b8347068a08040c382670582008a003cd77068e0d14100818718b2076c31b81970d36310c127824d091e12541f6835709560034018818f0c121a441ff84f10026027c2c680c2800b274401989cf042e2fdc60489dd0016108400789d3000223dc08289db003a2dbc040816900da03544da89b3002e367c2b485f3190a266400280070016003c4e88033139e085c000810513b6274c47b82910ad217cc1e9842113ba00144cc87bb068e0d140c3819704ce00e4108850108ea063433780f9015a21f40414007868e0d145308201030e099c213819708ea237462180390a0203ac0c680f9000e01f401d8ddf082e10440178578800f0d6c0f8815c800327744e88033139e085c241803717ee1eec161800f0016108469189d31a1e30246428b850286058434a80091aee0d0419a8347068a367c6b08187032e046c01c818d002219ec00a89cf13a200cc008867b042e003c4ee800b0842120c0048347068a061c0cb8039031a046c19a8d610682367c6bb8c09170a) (ReplayFast.packedGroup 1 0x139a00044ee82411392000c2f289d0800700144e9801f12fe000c4e489d10f4a273c370817d0d3e26cc04a8267003100164ee82ca8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000000080000000000004000004008028000450200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000000080000000000004000004008028000450200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000000080000000000004000004008028000450200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 54, 58, 75, 77, 87, 98, 122, 175, 204, 234, 242] 0x4040000001000000080000000000004000004008028000450200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
