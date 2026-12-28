import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3)) (.fork (leaf 0x2023045e8a1) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c4578ad) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xb6565234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11318f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d452895) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb255d2b8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c457831) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xba56d236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x17a2e45a895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec39833) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc758e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346588d)) (.fork (leaf 0x10a16f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x19222424809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x2022043c841) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17626c4581b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1822844f89d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb8569236)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1161bd) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1111f7)) (.fork (leaf 0x1822c4568a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11518d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c48821) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x6604c)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61ec39863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a25449815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1de3ac738e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x10d1cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1da2c45682d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11b806)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10e1bd) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x10e195) (leaf 0x106605262))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb355f2bc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc48831) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x87)) (.fork (leaf 0x1141b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1111a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb155b2b4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434831) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc54831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x10d197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f460881)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb956b236)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110a1f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3b47586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xb5563234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1101ef)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x2023045f8a1) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5702e)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11d80a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5d03a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac728e3)) (.fork (leaf 0x2023045c8b1) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622b44682d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762dc59893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xb6d66234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a472869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb2d5e2ba)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc29833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c457891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x10f1b3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbbd702de)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10d18f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x73066)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb0d5a2b2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c437851) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x20220438841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578a9) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd219c32863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb4d62234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61dc39833) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10d1ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x112a23) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x11718d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5602c)) (.fork (leaf 0x1722d459895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f821) (leaf 0x125643484))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xbdd742e6)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6704e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a859) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122814))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619431843) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1181cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf61cc2d853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xb7d68236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394568a5)) (.fork (leaf 0x10f1bd) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11a804)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1e22c457831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x118a2f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11218f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x105159) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb1d5c2b6)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc5789f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da39471865)) (.fork (leaf 0x110197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x5)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132834))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xb5d64234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2023045e8b1) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x17a2d459895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844e899) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11d88a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6669d8d5085af2a9444482d58fea0b4e4698b8911990b4645a8b0885770f2c58b40c78c7e269a061c0c3018e177a159cf6b028a3db2158cf371e72271c4e48130855f04c43f288b4855b24ec12442ab8ad22be2154ce7f1d290a9e77a81431ded0a5e7c68296854b2d9422d429d8e6e2c0214dc34108a909d613a8f96852f09d47ca427d84fa2c22143c9b513662c62142caa115322c62141c5df17021782140c5870a7109fe36a861884e32ac4138427d85722d6415d427b9e6e0edc79c42779f0211c47c142759f2205247c942738dda1bac09042718c861cb212ec88b04b909a637486e70241099e581877c84bb222409040cd819a04c212cca9b15462c6212bc39116b20e4a12ac8d1177e232a0e1cd8b03863632089c1131611094e22b8b0c811302242a88b08807f0e341ca803f076604ba128c8c90202233a127cb0115521cb2126cafd0c7e1a4a125c13d0c421862124c8d11762233a0b7c16f15f9090e4b28967024108ee1a5823788f6114a119c8d9046508d614f82a1023d044e08988b10467237409842318c7e259c30c422f952e2a1422d422d90e621dc0904113961222b408988b084570a5c149811e845302140654227853a0a6c08f42259f663f0a0dec1bd1be1088e0de8dee844306f46f6421f837a37aa10ec1bd1bd1053e0a78cfe8437053c67e4219829e33ea10bc14f19f108560a78cf682bf057c678421382be33ba108c15f19d9080e0af8cea8403057c674416582ca334a0fec16519a107ee0b28cce83ef059466641f582ca332a0f7c00b198507ae0c58c7083d3062c63741e7831631b20f1c18b18d507860b38c4e82ef05dc61f41df82ee30f20c1c183186106a60c18c2e82c330840d48161182507760d48c0e83b717d42fb8b1883ab1f9c4db881283a738143fc8e06837b37940008de6837333543178cd6836f1cec39e873f0e8204c40d8c86710d62c620b5c16b15f9069e042807e830f25a44b5812082eb311c62481698a9e2bfa0b2ccc7027a33220afcce519ce04463238afd02222c04324415d99aa2cfc66b414f99e6050467a414d8b322c0a04bccb51966322c59d8c8c8017002c6508cb0801706c404b818b18e60624632818718aa05dc622815d029e057c0b28169029a002c7e08fbf17a9002e0058be2829b05345f8416982d22fea0b2c1651811057e0af8c18829f053c614415d82ea30da04bc18b0312059c0bb8183190e322463b8c7118c2318c62c8c51187e30c40d3816102ba30446098c0d1802025c5ff41a79842069c60e41b1831606240b38c9d193e322c64681ad190631c46318c4f188e2cd462441ad991a322c63a8b3918ed06a60d48bfd026e2ffa0d4c15d1801069e2e88af88317319c09f8c688313059c0c38c5282cf06240c5816702c205746118c25183a30446098c0d180202545ff418b830630ca0c4c1771881061e0c3818302ea30d20c3c1771885060e6158003185905de61c813b187505d60a78167184d053e0af814f182d057e0b2815f180d05960b4816517f105a60b481751f7e3ef45e9417580162f820b4c14d17dd059e0a781611829053e0af814f1809057e0b2815f17ed05960b281671f7a3eec5e8416780162f7a0b2c14d17d905860a7815d1805053e0af814f17e9057e0af81611f763ee45e7416180162f720afc14d17d505760a78bf302ba057c7db8fb51795057e0058bd882bb05345f3414f829e05747dc8fb7179905760058bda829f2fa40a6caf317c9002e5778bd6801300245bc800a829700245bb800a829300245ba800a828b00245b9800a828700245b4800a800f00245aa800a800b00145948006828300145938006827f00145928006800700145918006800300045908002827b000458f80028277000458e8002826f000458d800282632bd45788b14825f2bcc5778b1282432bc457a8b10823f2bbc5798b0e823b2b04005411b9286002a08cc811000d045e4078006822b203400341139012001a086c805000d0406401800681f3200400340f58f8a002a079c7c3001503c6330800681df197c00340ed8cba001a075c655000d0356329800681a7194400340cd8b02001a064c57d000d031e2bc8006818b15cc00340c38ae2001a05ec527000d02ee2928006816f148c00340a58a42001a051c51b000d028628c8006813f145c003409d89a6000a04dc4d1000502662678002812f132c00140958992000a049c007098e0012048c007098a0012046c00709860012045c00709820012041c007097e001203ec007097a001203dc0030972000203cc003096e000203bc003096a000203ac00309660002039c00309620002037c003095e0002036c0090956002a035c0090952002a034c48b0011019e244800880cb0cd4004406386620022030c2250009017e110800480af087c0024053843a0012028c21b0009013e10b8004809b084c002404983ce0002023c1e30011011609080048083047c002403f8236001201dc119000900e6075800080630294002402f81460012016c09f000900ae04c8004805301bc002402780ce0012012c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x397c1b2ce4906af074c71942199c06086210bce01042d08466fe821086ab37e410141d3843a0d541ab8df703a638221abc3571c2d0d561aa8e24837b371c0de41f79b8a07da0f1cdc103c50d666de81de843b108c10e83591b760d946e6435986b2376a211cda50843363c20ecd790837358c20bcd4f082334e4207cd25042b07d46884201997206a20fac34b081e08541008cd9196e07d2207cd011a050d2e652833798f2323a0bacc0d02e90896605817483d708940f583371f5107ae0f58fb0844b08941a583371f4d0d2e0f58fae85670acc7b4834b1ebd0ace1598f7286b70d6c7b3834b1eb90d6e1598f70866b0cd47b2834b1eb50cd61598f6e8447088c1a78ef284470a9c780422184420d3c7784221854e3bfa10fc21f069e3bb210fc2a71df5086610c821f03a6384210fc3571c3d08661aa8e2c842f085c10c81d31c1d08661ab8e1c842f0d5471542118422085c0e98e0c842f0d5c70d421186aa38a2101c2030422074c705421186ae3862101c3551c4d06f60de820306ca3752101c3591bc507de11181f706ca374a0fbc3591bc1078e11081e306ca37420f1c3591bbd077e10f81df06ca373a0efc3591bb907760ee82190306337410841dd9a02341a0d4c1a9042e080c0fb8cda83533404682417583c60cd40ba81df035207741ad43b5927e2be2178c8db11ae0bc4119433f827614f429c427996061e9c13c40f7827a0cfc07d80f685d70ed417541d5800a0752118c13d046108ee11d8b0c82471ab40c88cb5196617cc2f6837501b62bda004c41700120c9424a84a6820b05041da810502f203f4091440d8a9604fc3a688f50b091026586845b16ce115a061c0c315f1101e34a8afc880b114c586440188ba2c321ffc73516010fee3998b0087f31cbc58043f78d322bf215ac2b516110fd600087d88293052456143f1800a204a0a5c14b093d033e0678af687df04fc2c243ed91662c221efc8af161107b600081ec87bb22c458443db800614a20a1c14312910f6642e8b0487af04f407b42b7856e2c2215cc2b916110af615e8b0880ff04ec03f40cb81962bda068c0d115ed00ce09b803282e305c457e43d18282048a0a2c145085d05b60b68afc82b7056c57d415582aa2bea038c00300e105460a88afa82af055c57d415982b22bea1e5c13d0c31079600381e4837706ec58043c790aa2c121e1ca7316190f060048aea877f29ac58643bb94ea2c321dbca6d16190ece22a8b0c8757177c57c43a9827614e21d3c5e315f10e962ec8af88747176c57c41fb8bba2be20f3c7611605012e0258b0509de2bea0c1c1fb03ce32f465f80970746079c65e8097196632d465f85ed1946329c648818318ea053463b43a395ee32846538c91030631d40558c7683cf32840f343a19d5a0b94757415382a62bea18acb0d154e1b9418a439d9a6a1a9c69b4399868a047a1cbca2f071727fc5d989f686b70d6c60f41e783ce32aa13bc2771f0d0e2613b8f8482eb05d46254335866a316a1c0ca2713fd0dfe7b08a311ec50df66c587431b190dee75688df1d5d0de6115830f05fd0dd635a819902620dbe002812e86cb372c0c58dc886c736646cd8d8b1b1a35fc5a98d7686bb1cb458042f785ee2cdc18042918f4e1d8213cc5a30ec105ce0b98afc849f29fc53d8b18846f236c46b8b1883df21d443c81e9846e2c320f0cb010ace093a0d6c41902520fa20c5cb030f5a2be20c4c5670bb1059e57e864305d1059616288df1611057e13c8b0682bb04dc26a414f9cb60a4472e400b82ba0d740a7815f02ee338c0b281e903c2002c0b381890316330c66281ad03de31dc63a8cb51966311c62480ad0b562bda0f7cc4f18c607bc63b8cb518b2170457c41ef98e2317c6378c851932328465641e183c231fc0f78097192907a60f7809703d23264657800b19890d766808d0a82bb347c68e835d1a1a0574687435d82ee337c109821b03fb3404684417783fa0d740f38caf02ee07a464d435d9982079c6508caa83cf05dc64b8c95035a060e0b08c7a82ef05840f08c8082c3079c1ae836302ee060c1ad816086c705d4626435d866a31721adcb0706b62be460e850518350d6e57e8c1d00ba306a1accdd7000e37621abce13000a38521aacb071c420904711434f95f23b9c49f8ee886973d5c1768f5884ef09dc7c1846b1f0109de13b8b0c866f3e8c0a58fa483d73eac0048fac83d3078464281eb066a062463041e183d20cdc0ba81e0866f0cd462f4175988e2bfc624817501122bda19acc5705563162199c13f025d0cc65868a830da629ca197c925123e2c62196cf37078e3ce20dac11105561cac0da432b941a27f2194c24d02410c9e57e869501a602f4098431d91562c220cdc19b162d034e57e82e901a61a5218dcd8b1b1a1d4457f4315961a29ac5dd8a728627116458643118f4e1762186cb0d154a2574535430b92aa255c090430787e60d0c1c6430587660ed4097430386b20d5c08f42fb90ca21bc09840c595f2177406285d885eb22b458442f39e6e26ec79c42f18d5e2c62176ca1716090bae07e825685d31a4c57e4267876a03f41c941cb9b16072c6c640378d861afc58c4035806a00dc57b8afb04cd09de7c08f8304ee2a1c58442e78d322e0434b42e591da239c09842e3968205c2170c9bd13822c6216fc25d14d50b764b0895f0241)) (q (ReplayFast.packedGroup 6 0xf9c7a440d181a22cac06743dd87be2eb41ee454780a604ba044c08915fd1516584830f04f9150665a85ed196514fe0ba81b904020b6410a839d1a4514f67238e6b0a77393c7178e388a7308942798f131c8e38ec7278e6b1cfa3a447528ebb1d9e08847878f1d0a6a3c6478682a71d963adc7508e8d1cf614de7338e2f084d14d61bf8f310a36122421c834f0a6309d421a82970a610fe61fc8ba106b914ce24c81e68a5f0c0426782390985146624c8b0d15a22c0a27aca0d140111063ba8afe801706e422084f51a4213b4297800a89eb077400544ed83023432112cf0312c63c120dcccd519ae08940dc8afe844b03fc57d4175960a05d428c8af709da08921d8c3b109ea2c22279ced91dae14842798b048a43148457b45319f4207aa297c18302ed0fb61f68b088a5b104c1f4452b873a343a294ce471c9d12c60bc84b0821b04344d744d989b22bf2293cacf12a629da019c03d00650e8e05080b707450eae1d5809f07490bd65828863140e0f6202acb09093a153417a4035806a0154019452583f2148a270c1210c621382291c20d03d914864988b04821b04344d3451f8be217bc58c42898ace1ce2047c289025d01fe047807e8a3b3cc424484d30a373d047a1827b1e4a3caa0c6cd35031a34da237c39d1a460d920d4c46f029505867508eb6812f058404b81a88a33089402581748a2f38e47274025819e009406541819a6a060469b451595f604bc251804301c90bc617881431631092611982d304921fcc2ae813089c3061c270451395fa18e44d780ef07ed144646e855d119d143e78c8f2a8a1b1fcc09844e989d22bf2272cafd02ce190c272450b9a6a1ad469b45099ac235a227dc96909f503561fd80d506b9141e50a89f881930b4406482f489f71f7c1fa44f9847e08e408f44f79a6a1ab469b44f59be608146fa44f39dae0c8476c43b19be612746fa43af87620eba278c7eb12f513be6c5874b1b1913ae30d83ca89d3190c517816709cb02841fb43278e760c9a0adcb010e7a056a070c043025d036e65a8cb301b6038409744e387960482270c1210c3a0f2a193c741163102067528eba80ff020403f40a3811601f4051832689bf016c259420f841e07b226ec30f05f11366517816689af3cbc7a044d58ace2be20b2c165025d134e219834f04ea10d40fe829704350ebe1d78b168177028c05d83a289a31cfc09844cf85fa2d7c17c42519ad235fa066caf90ace233c12880cd0755133627081208997136c0ae44c981e203ac1ff44c7874e2e240fd42af960a28343f580a5878e02941ec41139612044c119854b055d0fb611981310fca0fb20d6c3f303590ea62b183a88817102c1f444c59602190c2b38ab106b911c654b8471161112e625c8b008987029c054811e86d30da41c2840089830574090415b8c760ffa0aaca071401039657d8155167a056a071c0e501c62c5a25fc4df02b912f6095811e8977253c4a881208973156c39f84b7853a2e7c1fd433f936e26e409842e38aae0cfa0b4c16915ed05be57e82e302dd0e661a18398896b075c0ec8b16896700f40548127006512c607e8158895f1e8c58044ad880a12ae0cf819d023d12a60fc81ec894f062c0f3410982120f5a1a9c35306a2047a252c151168e054a251c17902fa04ba22fc46908bd12862cd83a886430c844948b08893f0914123811e893b1fb4582449b96061dd2248c8651609122e04380ce890b3c54796443f9e2a3ca210fcf091dba087a217ceb31d8d10b67448ea288573a2474e44299cc239da0e9c1d31c95109e71a8e4a86b338d4728435586b20d52211cd911b4d10866c88dac883b089c6bd441b9aca35ea20bcd651b01085610a8d5083eb07d469644119a2634b2207c1f51a4d0d966898d2686af08742178ec8843b08742168eb4843b080c2158e9e8407080c2148e8a8407077c2138e7883bf077c1b28e6283bf074c1ab8e4c83a7074c0ef8203043a37ea0e9c1d31c6d077e20781df084636fa207c375084236a21bac34b083a364a1a5c227083635f2113c227082e359a113c2150822354a10ac201081e34f2100c1f5042a34a20d3c13b0026089c0d341f5840207d468a43378d5a06441ba42cf96061e9c2cf876084ff254409e863f0c4a09fa140c88b0a7e04ec36f856305010ace24282ce82c3058421f41a982c2329c0d4834b197508060b08201066e32a213bc2b304ed10e61598438886710cc21c44899e6a3d1a243cf331e8d120e79a8f4488ff3ccc7a2447d9e223c8a23bcf111e4111ce769822288db3aac760446b9d523b02233ceab1d7d118e7548ebe88bb39fc74b445b9cae39b222cce591cdd115e10c8e40837b36cc0de44559b6a06f2229cd891b3911366c38d9c889736246cf44439ab635c2005c00b1a9111060058d46887f329c1004161887e058463e443f98f2324a0f5cf9b03d5086e7cc81ea84273e6c7cf41fd9f323e7a0bbc1771a6107760bb8d2e801705dc0058d328307077468b4177887e07f410d8213030605dc670443f83ba346a21dc1dd1a3107ae7ce81ea84eb3e3c13a42779efe09da21ccf7d04ed0e267bd8388886b3de41c442b39eaa0aca219cf5305650d6e7a8835a869f3d3c1ad43359e960cd2111cee5044508867718220854f3b84153834f1ddd0a9e1538efc885f3ac4216ce9b08573a1c214ce75084f) (ReplayFast.packedGroup 6 0x14c630d84390a61188627e84ca884310840f1431592ba0c5230fca0d12a627e2022c061008a04ba30dcf8915663e2a14cce71053239c443c8e7285332c2414c8e72865b36141964619961a2b444ae83c283931d0c0e48b00821303ec084461796121f9430346159a9616c46a64549960235dc6c185488c272c3423482950765180e5868603080912f62b78f2e88472b5c1cb4169825a12f208bc42306a903e607c811702d1071e6c581c71b1918460e48d5f1b1a35a40e54101820204640b4460f85fe2d8417e44d389a6183663a80ab18ed182e6b58d7f0bb916c62d88b028c13149472946079612249c2a6831c853711a41a0829b16a21002302c817103a0482301cb6d0625180636a86d7024113561da84d504a917fe517894b13f917ee4d68bb1135d17d6096812b0469131658087af098900fe09781ff007d17b60f18d951b5516a679e8334843303ec1c6402d856a00b415e41e3893a078a0fbc49d043106f624e844b1b0a06f46cc84571b5e116c0fb82a90a4a118c72982251cd211fc73e85a908e50d5624e83548bd712740fb4455893a11522f4c49d0379074e24e81d283bf12740ef45e78f4e101a2f1cf2506ae3cbc1bf84891e3211cc78982f31e810eb608783ac8bc32c3456a8883077d14266cc832d06fa14221f3c3e715fd177e69a86c51a6d13be2778afe8bbb365c6af841a8bb71ebc32187388ab73cf479f82f31e2610fa0a7cf371e7227242ad408f9cb639740a7808e8bb32a042ab40ff81fe2bfa2ebc7710efe2c622eac4130759165e28185968b9f005c00882348b971b7436f812085f7396c17d8e5c8b8719041e545c1961a22341df45bf848211a41e145bd96062b44238449d83a236da0bbc49d02ee164c695417782ee350a2c9cd351a6e348c5a78d208ab73cdc2ad8f38884b109458344bf8b2612fa2ddc4970b730a5426e45b78be617e409845b596062b44238422995ee047c2618228841308240f645b395f61dd22d8c6db15fd16be2cd859f024105fe0bf817b162d16b64648bb7119516ae48380df05f116a674885a79e823a947978ebb0b1a15ba2d2cd0f08222bec69f8d410302168669083648b3b0dec75b405d80ba2be22ccc23302621fcc469459795fa1ebc0b344538f46079a225c4530896362c6c68d831aee2d4c6ba4595904227e223ec59b0b3e061a23bce5b1cba21b45824223844611f2108c22308ed078e0f1821083bb07746a1449d82ee351223ec49d08f90d5e24e8f1e854f0a9c7598ecc8433087c1d8817503720d5a10bc217076208647214551842e38fa292c2171c790a9e153855084433b441104425945e109457e41d18a4a2bfc3c781d115ed149657d878b15fd0d4e00a8352852708e414985248ad321d42b444b189622bea2c8c33d0a4913ee40b84fa8a871dbc58144a18dae150c25041a7801a069a2a7c81d0a9d156e1e7855a87bb0f74584441188761042245c48b15ed0fe61fc8b0087772a941dd43c78fd628341e3458f860607b22c6cecf04410d4e1a985228b1318941e5454f8a06153a2c3c7f309d204c22b4ca850da615a20a6c3470692047a055c0ab029a2bda112c22508ed16161468579162d1416100821505b2060469042cb85960dec584405d80ba141457e45839d6e16062a88ecb054d15fe37186e102410b2e75682cb1d5d15f6010801f01b62bdc2a08af88af71e8c57c45799cb615e472e428d9cba396c1468b06851f0a341478b168af30a3c583442f885e087a2bbc96113ed11c658181e7171d09062388afe81a3034457b40df84822c1a06cc3af01b2037c182405f80be04ba2bacb011aea0df40e5cd7f1b29070e0e581c3162d15ce5148a33046d033658083ab01aa0332138c27116010d8e440888502410cb66cd83631aea35fa141c28315f10aee79b8f39065a0aea28ecd8b07ce36320cbc2430a39064e0c98197162d03fe07f862f15f5156e1e6812f138e156a2b8cebb1e823b3c79782210adf127478e456d961207fc15b456b8dca15a65548a76856f2c2415e8b33056d0d763d1835c82d326c45ce89aa811302240b445618db22a1453b455b800604c21fac7f507e915663f988cc8aaf253428ecaa514ed102e4a68aa504ba29da08ac30f0532133a052c3d9014a04521f5cb050fd628341ec82af022b0454098419987d6102a0c8cd351a6e06440cc812e89e70184097429b961a11a414d405d80ba2c1a269cca1012d08ae11584dc86ff0dfc28e41838372348c57e8afb1a1e06040c18d2b1a7d11ce1bf84d2844b13cc239421f844a13cc10f433586fe0cd2153c4f3054d10ee0dc843a86ab0ec41aa4211876208421bac1b902ea0dd46d642178762085a22bc3b108ad07760dc81dc8aab06e40c141f582ea06e40fa4177837205da101c175076206e41018e9c83a705d40dc83b103a510760dc817508390d2e0dc81750695077e0ba81b90762077c73b440f82ea06e4207455382ea06e41ba8da6842b06e40ba8214840306e40ba8200812f06e40ba8096844f06e40ba82271b01110e005844288670dfc219427786fe09da21cc37f08710d6e1bf835a869f0dfc1a7447d844a11f223bc22508ed08862798220844713cc76a82228aa30894786449d844a3c3a102c49d040a2c22013c153004e0562148c2911605153e2c484be8a930d8c6af8d6887cf1d3c3a5813087bf))) (q (q (ReplayFast.packedGroup 6 0x7ae10981ea8c2b2b5c2d1861488430904542840081932a5406441e388421ae40f140c98a961932052c0c9014a0b4237fceb704411b7657e87a70db91aee2a88e52874b1aec17d411b82360e920b3cafd0f42140c0b3429d97160a7225dc33f097626ba37ec4170c15142e0ce823a8437067c11d41fd83fa086a282c50b0a091b9e2ba86728d5732d42db8cb28d531aa43558b1887672dbc1d946df812e0d92364ce690c6d1a5e74c842a8c5f08d40f440e3996a038c65946118442088a2eece2f0bb9050e19781428a5314a434a41959a6a065469b45dd86b219147238426875f07341d7450b9aee2c0428586110bb9187634b8d348a4f2aa429345e9853e148a22ac9610daa187210bc455042d115e2f4821684eb17a422b421384ea084a0fec27503f91176317845c8d8f18bc74946378c5e3a420eec1dd0c6d05de0bb86368bd736c42f546319a8218c2356c6ad16191a6e3638b028ccf1b24581465d8d362c0a2e5c65d160513862e584e08bcf1ddc581429185222c0a2b2c5e715f90d4e008835289ff1ddc5814109869204220a5c48d02950cf64a8866685270cf41494045806201121aac6df06a9136616e86e689971e8426c427196021b8c2b287a104e10d76320835c84cb13fc265425b84b6099417b46b7996a32cc35b80da8df70a5418784ce893b127479c435d9602159c1ae46f990ce050a37bc42708523a3a37acab10c820a22379ce8d0db5081e10381ec87571e8c1d546db9eee1b6a378c127024a047a2a9c55306a91a263448f368ddf368433946ed854208d40a681088dd31e8436681e68da33654210460b8da2182a36dcea71d761634111821d0b023adc335ce991d410dd6119833f0db604c20f1c37503c5198675d866a8c2b24ec330431b9b16363418d86148ab32ac426882330ab1135e23f84d68dcf181432981208dc3053420042d985b2105a340cea11d761a0236fcd5f0aa51b7628182e8852f0d3c14b46db8fe61fa41f843f996022ac42b387af0c860fe20b0ce8d02c2088236bc999132a0fe20abc1591656055a0c1c1830c6109e656b82788b4b169431846459cce1912369c7a108e11b4635c8d948d272bf4691818103bd184616c80050c220642091c2d9024634da1c4ccb519661a4c06d429784ee0cd413a838904260a5c0f5438f872a2cf41c7414b8806119418b81cf02951b2e1a4814d09f212ca364c6cd0d8f16bc22946c585ba0e2a360c4b902b604c235eca8516191aee0a0808e8d730df46bb41239a1e048c57d43339e6e3ce415883cf079a0cca2ffca0d0bfd1ade00285b68a83322c57b8d0f15f62be4650854103ed042609281088a1735dc6ca85dd0a161472336cf2f0a6a122478c8f1305e619b235ac58d0ade14d2358c3571e5d1ab60a686128d4f156c1a546678d9e199a285c50b05b11a966878afb15fa348c0c0868c8af715ec351c0ab03cd1a8605581e681bb037406c412385b207dc0918d348d3f36bc2f5469b8afe1e8c238405f861627fa014c02900bd1a6669f86308d2f0cdc69b46959cca1912349c1410b6d1a3e0ed833e8d1b0d9416c468b941a252c4fe46898cd23ce22dec6e50b791a062c68eb70d011a162368ebb044a19ae2c6866a88e739a4231862f044a3a4423f8ea508e51a0e16c8d6a8d03160410e467f85b2106a23bce5b1cba11dc4348b18862b0c54586467d87120a5a33dce3b1c9d19e675086779cca191474645378a6e19122adcd351a6e064409f855a88e715c4239466f8ade3ddc33746759d42160a339cdab03c519c616c8d6b1afd19be797866d9e820d3c29844f5929613d2335c47f0ade135e26b84728cd30f341e7812e8ccf19042c4462b8fd62834315461d8c3a18d41e54109833a0422332cf37079e3ce2331c77515fd198648888191215197e5498a8d163119762d782908cb70484250c56309410a461488ba28cb3077c717465792ba2b4455285608c5718ac4bd4655884e10a2329c7df07e9194628082488c9f0314098464d91ba0f72325c7e912f50a6e5868295053507266c581c91b19092e31f824a8c531fcc3144435954e10d2324c63d0795191e1da893b05ed18a64e389a88c371fcc16946158e8e2c62306c7eb063914ae6908afd081e14aa2f1cb0315a20a422ecc8750bb114ae16c852b03ed14de7238e3b1c9e14da1e0c93d0781156e35686b5026114166c58d94880f027c05b840689f721d43fa84fa83a7074c214449d937e271458c44358c5204821d8c567156216b214ccf251e56156a10fc435052d087630d85e283ef1854306850483730a64306861503ed05d614c860d0c2a127410f83b102ea06e410e8ec6837b0a6430d81bc86ff186c1bf45358c3614d229cc61b053214e229fc6150c1a14fa239c61b08e510a614c842886eb183430a837488bb0a6422e42a985320aa20fac60d03e9080e14c860d0c2a127410141d38c1a18540e9441d8c1a185420e434b8c1a18541a5440f8c1a103a2a9c60d0c2a154a10ac60d0c2a0852100c60d0401025e306809685b3185416c42278c2a183411344438c2a110a005c6150016356c6b942758c3609d214bc61b052d191614c8e7a8c6f18546ab46318c2a3552317c2991cf918a616e8641134d1006586840116a20eca313c50305d1188e31c89b90bf5134639e84d087af03ec1eb41df8c2a0a643068e4703bd) (ReplayFast.packedGroup 6 0x2b4411e8b09103a167c25f815d15ee012c0e8804d15060f0c24b86fb014e0102026cb0915ee0c3c7a483f30b7e00d40a980cf01f60e3c0fc822880532c0c57f86d91e922c1c0138b0100c6138c57e812911122b4420c8883047a21d45848bbf111a05bc0bc802916062bfc3bb402995ee0c3c01f804d0b5e129c0af8241005204bc04380dd0079057e7a48afd047a2c2425983c3092e1bec053804081bb0b1c13e404d8db22b4409e8f49047a2bdc2598b09061e04a420c85bf006a06b424b83c30e260f2c34386a307aa047c0fc8207005a04ba020c399035900a657e8f4902521cbc0b7804d057a00a402040bb96061dd457f406395f62c0c3ba8afe807b0fcc584830f010e09f4160817f039e00f2029c1ff071d013e75782cb02c90106027815e807f1254192830080772be4281859f062100d67a483e1068a0d0c38e4027804e2be45818ad10dca02ac229402783a23d24441887516122efc013895316062b4457c87a3007e2bdc583823d0b760cc457f4027804e2bdc581803f0f462be2013cf4901760fcc01d87f9110621d4584888b177e223418782090c1e009c7a4823d160d009e17c85bb0a32125424783e109522bfc01a8f4907e62bfc58186e516120c3c0208b030086009c1bb8373056e018c033819301ca1dd2013c02709350106067805316120c3c0678f4907e60184020802f010e2c2418780d109fd014e13e8087008215b41208618806b095c07f80fb00a60374042811f026e00d412e81870d9e2bf206ec02509fd014e5848f4907e6095c07e80fb16061b9418780d901ba2c0c7a483f300a60e54120870481bb04bc043802f01a213fa06ccb0904fa0214043811f025e04dc2b681870b7d0106581812f008205643ba40cf86ee03f41b982b7005a13ca065c0d901ba035c18240bb96062bec3ba8afe807f16f4581403b80762bdc58186e515a211c43d18af8807710d423e8889110621d45df888d007500f624781a880772c0c01d877715fd00ee0e88b0916062b44372857b04120f4c7a4830f0c1e2bf401e803b010a021c2208aff15f62be434d813d12d6127c26e85bb07c20f0c198824104ce145401f403b83a23d2457e8415004a032c067804b01fe0ed458186e515a22c2457c85670f461a6c4b583cb022218cc13e803b058a095201dcaf9076a00bc12a812f05ca00ec2fc80bb07460f6c02e8170807b07445818afd007a1dd457f42099e920f941ef84dc807b2c245818ad10dca15ec1e98f49061e2bec094802702ae054c0bc803d15f21a6c09e896b0b7e0f5408f849f069a0824097848b010e00bc15c43d596120c3c042865d01a20ae4017854687a73d241ea83d309b911f6583888d11062c0c56888890dca1b4c57b857b1e9221d4584830f0c1e1e840f38bbf047a13542dd8af911761a6c23e863d0c920f0c39c870f15fd1976584830f010a0ad2104c1f1041112fe40e84be886b222421a807316062b44372869b15f110d64ae8bbf04ba19047a48889111610d413483cb110627ac43a8b091606197424b86190e262bfa32ecb03160e1d6457b865d15f11d662bd81148c2b21c430a475596061dda3a8cba303cd1c9639289fa8e9b1a1c3a5cb4702d911be23785a4805300b401482bc8b1f163c08f47498e322c0a193cb01064e1b3425b47479d4e11b4112847f086607ac10f834f1e823cbc2b7858d0e6f19ac75e468d9a422bf457d8d0d073a1a32063c961145e031a1fac8e311d62c62101c7e107e905d6101842f02ea0dec742471b8dd608c219ac67d052e121438d83348e6b120c79782968e67047c0fc838c8e6310bc14b44b1825212c2397c179020605ca396c3f304311cae04280d08e4707340f244e395fa04a420c8726853318fc27142979e4a3c6c79582991e860a5a201c72316190c7e18f84028e4b2f144fc41b78e4a21840db46cf8d9e1922237c43b15fa348c695846e8c1735a42a48d850a1112c61f984b085fb0ed449d82fc844f134c21d8d2b0d3235ac113860b15fd0c661a78318814b24a418780a485c70b8c09841e38696078a298cd770aa5127624e8f3682af055c57d452183fe128a18cc4390a62087c38c81fc83230c64290418d8d9a079a0c2cd351a6e064457d839d15fa06340c24729961a2b3c441830c8bc32c3455285e08e4f05f402c816e8807100c0d44725864e218c0db472388f6094a26cc22d09b11c8612185c28d0f062c343471f8552118a264c103025d03c6078829d09911c7626182f8846f1e6c11b4679950a044a30dc2330c3604c20fdc1fb018a1a3a0c2c185025d12062c086791d6d076626182fe801312040ec80088e3709ec79e45d98db21762361caff0ee9196e116865a8d0f0444343816a8a530f140a2446f88de13b434c405184be396c294404d809a01440af468f936626d4347463588f60eb20e5cd69039619ca237c4110d3211bc31841898f460622275c24307e902f631a84ea806f1b0c01b80b7017a050e11b81428dfb357c6b486fd15fd1c6624c8ad116191c5e6ca85ea8e2b2074362435d96022ac41ae470d876a16b225bc4b716011c1658686e5154e1862303cbb70c0d145600c801d0a291c0e734845c8e03045c1be8afe8d732bfc20e837d022d165e2cb8afc8c9b023c09f82fa8aeb35a42ba432b8c0a0caa2f4c2330d6608da109c2390bd1048e57c8ca10245)) (q (ReplayFast.packedGroup 6 0x2bea259c0d915fd11f6224845105ee2bdc06c8afe88b3206458243e7839e12a458443c78ace232a1dbc24316190e8e2d880ab0bc50db61d185010d390d9605581e684af024c1f342379c8e08da0b5c74b02d509160578e2f0a4908de2a88e530a79080e1e38b0483ef2bf4690839d098d07ce305869e8347205c10141658322133a0b1c4ab03d1048e58081650f4a08da01ac035083500f601e804e818311f475640bf861e1c72057c4591c8e394a00bcaff1942025c2d284b30a822be468782451942025c2d284b30d4a15046878afb0bce323409183651a422c1c0af8b071942025c2d2801709aa005427c8ca1012e169426a80af053e328404b85a5096615046878afb0bce32340fb8cb3017e058a057cd0f15f612cc58186a50a82179c64681f7160e03040d18af919661e9c2d881f30a66133c0578162848b2c0427984ef038e0a7435b84c083e716c412b41a39942025c2d2829f09a9058e65080970b4a12cc3528afb0a8207445838d0f09be179c646812306ca34840fb857d15f216c40f9820706a6036c1c484a301fa03943218a2f098a2ac40b181a30c520f42060cb071942025c68785a509661a9457d84df1606005c2a082450bce323409183651a4207dc6598cb515f202ac2d1859b0b3e17140af84d5046a08e4582836d061e02fc0608b0903e6083c1d8436d899e126416e839683e715f457d81f301b6128c07e80e500b6058c1b68da107a20edc33942459942025c2d284b30d4a343c28a84971942025c2d28afb09be2c1c12281ac8a2b34841b28123191a0a72285cd5f0c15141e2cd82dc876f068c1db450589a60d92271c48d09262c5a00bc00f002e1352122c245048e135226fc4df030612cc3528ca1012d11ce292845b1ca60aa423944df89be12cc2d28ca1012d137e26f8d0f15f6134c57f8541053a3234583815f09c513d655884a089e735dc6af8da1039513ae282867289bf0d1c26f44e38b42048a26fc4d509a6169226ac6ef09560eda263cd2b0d3113066468344897f368434f44b38dfa3684339435f86be3cda05cc0210046007423480b889632b444ae8396895f2a9443a8a76895b26ac5e289a8894b360c6cc4435847a10d20fdc6050c3d075640c84f4820307ec57c40f98fe6040407c81d482a7054c58644a1826213442af873881ab2c043d1856701a9127e57e86390db90a263d1828883532c3423d81a8892b18bc58641f183e2081a21ac0df0869123e40c8a0d0e49078e6af81e28917131c57c43c1955a1eac51683c0871b0e34586447d87ea3aba238ca2f0c45117e0e386b686df071c1b7851c8753222c1d44453848211a40b940cd895e0332220c1f3040d022e048808b01262ac430d424b8daa258412544358d162c1220ccafb0ee910565598aa5095a2c3219bcd371a6a362c6c681c90e9e0cda1ffc003022d0f966af841707c3134c35240038392000a1efc775160505be247816e87ab2acc552860287a70a5422f400386fa14745808003038e04ba08ac875022a2c22104c54b07dd02c64af8208815b02c405682b4877f2c0c33143bb92ba28bc4ff43b795fe357c2ba438d92a60e321d9ca950e8223c44e7814887330e84001804e872b09742b5438d950605ca1bbc2eb00a50c1e0fc830684d32c34234833b080503365808269155203320a9caa502a62e941df41418d2e3ae2073c01f0036050457c85b701cd0c4e58683b3062502e619d8053825e0c1402940b3816602e415a435195a2061c283434d8d862bea0bccafb01fa05e40ab403589a600d21a2c53f03ee2bea1a1c091011a1aac57c43318242140c260402980e600a20eec1dd1a6a05dc2aa8d0f1a1a2d3469b429987aa2bda01bc6bf006d06363d1818c83c7078c57f422780e60a6210ac215044d0c7e0398720862301e427543019106149a172ca950c550b7e3938afc8407253c10140f181d603c2162c775160506260c48af8854b1ddc581429d8eee2c0a10dc21b161909e62858b0c84cf1de458140c981922c2212bc2791605084e3748b02841321cc32941cf90ea195a0d4cb0d054a10120b9cb0d07862efc1db41718ea22c0a0b7c1cf063d0596580829d07fd057e11f84de82bb0d4410941598e321a820aac8770941013e0278eac82a70eec586414780ea01ec5868aa505bd038600e801903090376011801f030903665818776818b03143ab40cf944e055205dc4a302ad00960e887770049018e57b80fb01fa0384114405b894a2bea026c77515fd01063ba8b02807b05041d040358a561a32014c63f053225cc4d74027960600a401a80270f4e2be201ac5b50db22bfa014caf9110621d458480271e922bdc5df895d160600a456887a70d460b3c12e80351e9208f458340358b760f0c57f87130e3500a636c8afe804f257457c8f49160e009c580806309c62bf4094888b16062b4420c8883047a2c1443a8b09177e223405d8aff0db200a402d804104ba04f406e83f30b7e054c1e18035092a0f843aa81d10e262bdc02684b107960c3c08880cf16120c3c7a483f3028e0e340ff81f9025e0364163803c819f05640b980cf03160e3c35181f907aa047a01acaff1e922bf45838883047a018c4468875161206b40ae830f006905763aa8af682a7125c02540dd8db22b447a4823d15fa2a0c1e1849700970d040d6404180b6017436c8f490252) (ReplayFast.packedGroup 6 0x65a0fac13503e90c7e7358636860f39ac36342f19cd6117216fce690d8d02be2a880ae85af154472a42cd8a4a02ba164c5251ca90b0e6cb85ea8573365c33941dd83ba35b215bc1dd1add002e0ee800a82ef05dc6b642b382ee35ba14cc177001509ce1a2841684df0d1420d4267868a35aa12bc4d308210956269843a812f025c208407b95fa01cc03d8077145e0ca20d6ca1f035908561b68af883c708540f142438e7a1562103c015040d058e0b18b0c846f16bc198422780f6089a10bc2f116110456441811480cf049403341f38eea2c0a0f0c55f03c1076e56683c08163205c05840f181e22c020ddc08304ad06de49d8363121506b6316833f0fd62a544bd41a3845e044a05ecafb0ee902766d08d2303ba2c046ba809d09a6115c23780bc8217060c69181dd0216134c35240e79a4607740c180e71b42115c34f83e10215055e2258156832f1a7c22b415783e6115a05ec0bd0d3d04d604b843a821735bc6b5832c81ff2c046ba837d094903de0e480e10bbe0dba074c5671562176a073c00b1ade112a05ecd6f1b06142204ecd751602002c226844b06fa35846b640698526130a033c10b01ed00ae1a5802a805332d42fe8cb2800f001c57b858b15f1009657e818b02221d32003c007092e0d045838af90b4608f405586fb1612018c57e81150b36167c1218b91154a00942128413005213ec58240298a2616bc12685d30ca1009657c8007092e0d0458385a3047a02ac0318afd022a166c2cf8025154a1b0c57d8a2f00ce015c568802880af0fcc0b483e8806f015c1c94029848600040908273044e00a40cb803701fe0c1c5848a8515fd019e1f98341092e14b40b485cf041a0f9c57f406589220fc2031c1ad0699001e0038af8806f09042df84af161100ae3808530800f2c142cf859b0056048416b800104ba168c56883c112ba009455280ab09b218141cb81a316120d44067826f15fa0a541878afb040a11a415b802d0586238c1648aff0db229dc1278007160e1bec0af844509c6047c1fe815680572c14650813d12ba2b441c58b07072e2bf451386eb07822a94031888d052a08d453b8b0902be29e453e8afb017a00ac01b89370bad018e03182c515fd018e2d1813d004a2574568838b160e13e4055806316120c3c17f83b51b421bac37d8431088a3a142c58c8d09a610ec0bb800b072e11bc6b7844b1c8e348c57e8a2706ba3b0c1e08f491d322a9457d8d0f0d4a057c0c08d6b023e0cb434f8217048a0aa457f8d5f0dfa099c3b781f90ce603041078353056e07b47178e39046e118c79283f504be014431b83c71cb63a347528d771d421cdc20d8eb70b1a09642c08223084e0d5c2148f2f085612243984063839e2bfa01bc5110b32139c0ed803707b6219c2eb402b954a174c2e8802a808f011c57e4025804a2c240e78afe808f28bc1264025804a02ac57c85a30df62c1a012c0250b162be2022ca2d036d00960128afb15fe0f7a015c875119e236c46b85d6804b2bfc0e7848d092e2574218843d088a111c38c844902760054009800d01562c2432e830f034e02141038aff03fe0ae4155802b00ca1b64582839715fa128c07480df013a20643028bb305fe1b141c083b5145a2be4022835d04ce0744012876f00c60a641fa810307a2095402380690fe6039c03382cc81d303a42cf8af881d32574584865d160a0e5c57f86d9010a0c3c15c802b03fe081409d8015001a02ac13781210d8a27e430f8425160e0bb4022839301fe03f4031831f053204d416f8b0080cf0acc07440459612021418782b915fa2bfc36c8013002a081c03280ab00ce2be45c8835d004a0a640228103078a12d40dd86f50e0e170a10cc98712f5055e57d80fb024a0864290815682f32bec2348179024e053439943ab81f6055a19acf131e32146c1a78277066a07aa1d1c42d0b3900a603d86eb005229da1b2caf90b5e0eaa188cd2303ba002c0c18d6f0896134c3528d6b065a1a7c10b845b08ba39a472985510dfa19ca178ca950c190b5611682d2850321cc16a426f80f609741884259822e154c277845e82833a142168140840f2bdc261872a83c3152c39f88dd07dd061e58086cd0f4612e20b6c18115f903364468b0c81471914723842681130d5c39a404d95f22c0c026808915ee0a0457f4089809a166c03c806f08b2112422880df05ee0ed42b1888b019a16c42cd845108920ea4044844f086e067457f815516120c3c05f82b500920f9a026c459089211442d880df01462c0c568804d02da2c245828817103a18140c3813d15f20e2c23e84b3076a2bdc43a871d032207841df84ab15fe2bec54285610ede1de40af8afd09c215cc514811304b217dc37c41e196021e8c32081e082db013422c8b050892114406f8605027a02fc2598af6809b028c06f82f112ba11645828bb315fe2c0c5688b05071610942248451089e10dc2d881f90776073c2608af7009a0bdc26e830f0af60d94580818b15fa081c0f680ad005a02cc137825f09460e8c0b6404d809a2bea260cb030eed0e8e03884c885e32c0c5848aff039d028e57c84c115fa27cc4f68b0315a2116422484510b62037c23e84b307461e9c16783b515ee059426e8b09022a2bfc5428b050ac21dbc3bc881715362a8c2708113080e028c28085650d660bc2260c449089e037c57f82c5035a)))) (q (q (q (ReplayFast.packedGroup 6 0xcf401285b103b607ec0aa8ab10ace0fbc0ad83750c0a1b041d984b7012a218c39d845081d72c1c0258b0515ae1de457c8b010b46252c40c87a3141a0cf40ea8595019e28b42b381b7121e0c9a06ec5370d2a03742be83a481bb10746d08116817b0cfc17240a58566142c25f40a19b42323412a8d2b0d322bdc2798271013f071c27786b7081d026e36f8d0f0ee901be06e86b680cf32342828af70cfe0962012cb0502463b0c0128067014a391c5838f49191a2bdc1bd81cf00de020c03e809f01420bec65a8d370eea2bec687815f04ae2be4650850103f60804691833d03d235dc07b8e831d3236840f1831106aa1aec231853705aa1bca037caf915ee019c0528b07024600940e780eb026e07a44a58a0d013627e4563807300de0cac5138a2d084a02f40c084451a463d2402e820302121bb41ea86031b4203c46508e83191a0954695869906520d3434f8245055235dc516837b1d862a547238b0712962bdc74c8463035a252c65a83430b9a171c34785ad05ca14320d6c40f04e21aec16a86db1d1a14dc1aa8d0f0c5a06b41a9854b11ba15744c2821711960c840f942039602061c3668ab10f46159c06a86c1064e21841ba41fb89fa0fba0f9c3b50a5d07a635680a70df503ae57c80b10c021fac54a894b141a0fbc31283cb08aa25ec4c38989131a08cc1c982d3086a157443c80ea8247029456b848e804b07cc57b81e91612029458386fb014e0c3c14a815f1296017409186ad0212053436c8a8315a213e408f852f072e155c254888b03f609b431283cb004a1a8a0f9cafb03e5048e580833d0d5a110c037812283d3029421b41b38e8a0822091c6cd15a20cf41f840f1835e06cc0b540a5960e1dd40258afa80cf2bdc05280f102462c040338b0682472bec3ba406780ce0cec0af849515a21762078c0a5160211ec584833b07a5029657b80a501e2019c11a815f160d03c657d8774814b080c168833b01e2048c0f48313070a184c03380a5160d080e57d877481d71c3417b40a595ee05740af84c3023e04ec18084cf02ca0cf43f58a95141a18141018095045a029407582e48603185457c42d181e22bdc583812305a20c4c1c2844f02ba255c033815f0986047c0b2813b0616181404a820285a32bec3ba412395a2254c2b440f186761b3457b8b09052a184c1878ad1060215ec2678b0681d703ac4e889cb0e7a1fac54a86cd01e21e6c3d2832f05a21de40914451865e080a227c61515f10f661e68ea51d76163412e856f0b023cbc75b84891d420c647468f410d2a0a3415d404593fa01141ec41c1838207921efce8d07bd11263f3897a85b30b6415c40b7816e0e5a223c0a31d190db6695836c82b72c04558815a888b1a4413f832a88872b440fd438d95a20e3221dcf2507420ac4330443795ae123a218c6d9161909c66bb82708587057c37640f7826a0d34161818115f6343413380f6885b0d34194869f08e50b0e34182c2809708f424b804a80c301841c740559612249c102860700a910a634a8306884f1d1c332836e81eb2c2443a80f48837130c37d4417961a11a4370427d805e09f2209c1370cb62be2161cd771afe0f9c161430195060c02208c6bb05a90f3671c83c280073c947418f131d3218243648ea51d760c7c2c686950ade393c26b8e391e6e3ce42f683cd138e000a138c68304e1102e34182d887e32a0c20543ef82aa1362087c10f083e05aa18ac31516190f0e16b83c2877f19fc1df40f79aee35fc5808717058603dc1f3cd5f0cfd0b2623f86c905910e7e4a8858887370e6c1cf816a87c33ddc0038f7487bf3a9c10a4097812e343c24d43a39d320dec7508ebb1d6e184218fcb091d060dec74686808537125c14d42d58a760c7a164cea50ae20c62138cd7f0571085678983a3085a160475e8f190d6904764b185e082332c0c2d18290821b368457e8afb0302060c34183e5057103d633c8b0880e305f402c807081e738e416440b7945e190c55883df07c202dc08683df01ea02dc38c8ad107c22be416e827112c62ac4321811d161a1fcc256811905a603cc06382d481e70a8c0798b08823b134457f410d821a134457f40f388d2100205bcacd07be03d41f08ac70c8628bc3d08af90ace140410a869d126e03cc05b86b3074e2c642cd811d05ba17ea1f0c0e915f103d6582881d07be2ac432187a1158e2b3457c856701d2167c31085030076122c57f893701ea13443f982e109590f7e3668afe87b7170c09043d195f61dd21e3ce3b06b10e8e1d18140878b125c38e426f84de19fc2be861c831f063c29442fb85f62c12047c08f160d0f061e082f08457029c11541f784ae07dc68743319a420cc21e1c31f0783391c72743bf8da2145a1ddc2571ad10c56568831484af095c34c86310b2614120b5c16b15f90ae66af8aff0bda0ae41be8d770cfd0e4e098833f0c950dbe752846d044a1cdc75087470b1a3cdc79c825d139216041cc8eb686db1a64276834484bb0d5c336415384ba054a142c935121e242a127c24f050a0f0a162c2c515fd0d8e33f84ed04dd0d4e50f84f086a3236c35485e8869b0acc2a44149829223a447281308697141433f4345812e1a6431885930dbd0cc609a8d2b0c6207dc68786de82db099c3418d0f073a05b468641578886055a0cbc2990566112c07f819686530a64159844b0a92) (ReplayFast.packedGroup 6 0x3a9c39b846d0b1a08442b781231e3216040a08693196a32cc35b85f9020a10ea020cafb0ee90096152818b00a201140128b05152a252c50680b10fd62074300804d00ee18941cf82190e2900960c5804500822c1c0af80510136368464681810a322b1c5668ad713c2009402f8b04811307d434c405f81be026c0e78f77152a252c7a480b10fd620747238601009a04f413f862508aa0cf41cf82351a4625ec4c4898d05ee26dc4d989b5131e0ed42d6805f01562be4080855d0f3e17241c982870362050a02fc2551a561a6415985490d3e002c74c8ec306f61bec74181fb017a38bc57c8ca104ea1aac22d840f055209c42318e39079a393c752869501d5013632d8af8808b01145068b04808b2c147178e850316026c02080451296027c02f8af90eea039c6d08c8d04aa06046918d2b0d320acc68785050d060cb434f82450552014440b881d10323b0c723804d194202ac0ed8b09052a2c1c0af82f31e920424234811b09863a640c68f2503f20e046bb8271040602b42088e3908ce357c6598ea500ce043c75d85dd1d1e0504044404d809a2c1202fca2f13fd01360c5809b0082011404f8af90eea343c0c08051102e20743008b09052a328404b8699160e037c187881905fe3a641da894b072e348c26e8ec31c8e076c0af8da11e9211a40268051102e2be419e85af013e063457c404d82363c940598f7707c22a0c21e8aa50aae013406a8543111618941e5805f133e261c253838112f61de40da820511960fd415e411b8c02026c14a894b03c62a0c2ab80d5111618941e589a100bd02ce742825505320acc2258e2f04ea1414341832d0d3e0b341548d7704e238e41e68ea508da00f46af8066807b38bc74285dd1d1a3a8439b858d044600f204fc09b16120a541878041160e057c02880450a322b442d580a7082d01460c5805115ae027c58240518316252c02889f9141a2c1204fc94b141a27e2028cb0502363a0c0c5809b0a3200947618041160e057c05981cf1eee0dec0228da1191a09540c08f490bfe348c6958699056606dc0538b3701562be465082c302120534261852f09f23a646af8401076a055c3058d69070a062434f815d03da35dc1228d7f0552027c2318e2f1c720f3402841b78a32026c02081fb036e0b0c0b241b78fd6283454a894b055e0cfc172897b07d60c74388411b813614640208b0702be02cc0e78045052a1bec05384168167062c05981b7160902ce08d8b048143029c0af8b09052a0c3c0848469029a130c27c81f103f202cc01682b50946028208dc18b1296046c50689f88237046c0538b070082026c0228b0902be0a5428c8ad1082d046e582818b01362c2458386fb1296126450689f881ab1b641f8404596020cf406a8af902aa01143028b04808b2c0436685670f4612dc0c581db059e252c5828a0d0fd627e45638b050e821cec197804481ab046c06a88191609035657c811b05a22c1458086cd0ace1e8c25b80ab01362c2414a80df156203540c381f3076a0bdc24c818c85a32be404d8b09052a046c06f8b010d9a159c3d184b7156203540c3830f05fe0ed458281f3867a252c506881706ca1c2c383833f089204c208dcb0515f2062c04d8b09023612644a58a0d13f1046e0c582cf1602159c3d181db0136009408d809b004a2c045838295061e1bec17e81f2859f252c5028a2713f9046e05587790235027e2f6809f057109a615484668443081c08f421d830238ec1f38116842f343c12b42038ede1de4060404195f601020f4c6fb015207a20c5c20303162c1a101cafb0d8507ee46e854b0192085c43c8164804b1ddc01241cb83960ee406d41bb837638e201ec25d0b02050401e80190ca900f60a08eb70caa020c01e41f395f2168c0c4418b8096026a087cd230d260d546c58d8d01ba19543a782fa80b30164087818b02e1078e5868293095609a20eac4db046d072e06d83bd01c5002e005844b1abe07720ddcd5f0395046656b8118836f2b5c24740bb86ce0d8405d41ad84020d8a05ec94b010602f417d417580e601d43334151872e0a44167850681e303c41aa41238a6a12641bf408988560884044411b864e046c1d340f7839a0542037cd7f04ce01bc34140f1812602d41c440dd9b1a06ec6c540b580460084047408380fa020c17d40938122024c17d40198032006c04740a1816a039204dcb0d0db20e3204ace2f0bba0d641834089854e10bc1118088804b16cc583804b004a02540ce819f160e2bdc582815f046a026c5848417009a2b4430f409b95ee2c1c0128095033e067406e84f902be08d417b83b50956000474c8ca115f23b0c7238f4904aa357c0bb8da116a2060402e81cf06f6026c7bb8d231a561a6430581570d3e091420b86cb06d23a0c0ae81ed041e38bc15483b10c12118c05082d51c720146752805101d73a341d1831e81bb2c1456b848e813709fc281865a812b2c1c02580eb1d862c0457c87a3030e38bc5828c8d04aa0a646ba837d089a0cf45838181004a16c457b8f491c8e02545848e850df602ac6d08ca104ea1dd4687801704ae38e405282d71c9e0f0c16682f1098a159c0ad8d23096e0bec04d80dd0e861c246af867f1d1a045c75387370caa11b42c68141044616041ab80f10752110a078cf77043a0dfc0828f1b0d6e3a640ba409596022be43d18187160a)) (q (ReplayFast.packedGroup 6 0xaa4041805a80073c4c7618e9906f604240af82c3014a3a0c6d08e2f0aaa0a6417b8ca1068a0acc2258275069a1a7c16682a908c608946bb8323064a012c7a4814b1eee357c6b48d7f1c8e000c2bc8083038601c204fc065004a01043ba8afb160e38bc0258f490586057c6d08d0f0aaa042474c80531e4a00f40e78f7706f63b0c789823909f2106c26184ab00fe3a0c0a783a50136391c12b842c81373a647238d5f00d5019601280410eea2bec5838e2f00963d24161815f1a1e155414c8da10212014c01e81cf1eee2be41bd8ec3011a01f4048851d00ca2be401e80410eea2bec5838e2f00963d24161815f1b4204240a58d0f00a6073c7bb837b1d8608e45af841b095614bc301830908ea11e40bf8e47013e027412b85550532024403e851d1aee113413a8e83004a026a04fce471d06024403e851d0aaa0a646d08e991e4a073c7bb837b004a3c4c1f782570566112c13a809f08f211d40e78f7703b60dec0ba81e1035e06ac56385ef0be217cc0e8849d03ca357c2c2806a813f35dc04d406585ee0ed46508065068a0acc225832d04ea1a7c16680ad012201f404681550162076c36687a31562078439f84a1013a0ec42f785f10c0a199c4cf898d132e2b1c4fe8a07013e147a056cd771afe17b471c82d707820294723805a814b08ac20b409f8cbe052204ec6d50f461cfc37a409b869a1a7c16682a90136357c6b4409b9afe01c62f6805a80cb1aac650834504ce32343bb405b9e263a6423182251e4a3a0c001841100323a94199868480a72c1474c80410eea2bec08480710932125c5b3849300b62bec57c8041007a2c1c0298e83083e36840e780251abe343c2aa817700da182c34f81571e92052c0c0847b06763ddc1bd8ec31e2608e41068523088238bc1d682cd06e2072c15484030eee118c2d88017191a08940a88e391a460b5c650802b0a71016e261849915f62be4020803d092e2c1c0298e8302be107c6d081cf004a357c687855502ee01b4305869f02ae35a47a4849316ce04240a5818108f60cec7bb81db06f63b0c78984ab023e102403f84611c5e0b341548463044a016c31a87f904161dbc5d187790eee05446468d2307ca141465082b91c720f347528ebb0b1a15bc0918f190b023adc7508e8d0bba00ac01480db01c60e2417083fd031e2364032407180821dd457d847b067600f40e78b07083e0b0c0af840102c608e404d40658fca019202dcafb06d60dcc18280cb008601c402d828b075d026e106852306e20eb204bc17f096a1c8a036cd0f04ad01ae2aa817705320df46d083bb0379010658086cd15f2159c3d184b70e86061c0ad82fb007a073c7bb83f91a460d74020818106fa35d40aa837b1d8600947898e99160e391c0258f4900d602ac6d085e704aa32843ba8311191a357c687818308c605dc3058d690a0a089434f86e70cfe1aec08b853705be3a9475d858d0ade048c78c85811d6e3a847478b050cb20fbc30286b70c4204140ac843a80d72c04366835d00d612640ba83ef160901ae5808b070d9a159c3d184b715620d740ed8155160a02c41f786050b5e188436082430fe61f9443c83b102ca24dc17a83270ef1014618782930441010657d8774807b2c145d18025160e2c240208af90eea2bec6878051194200f40298e99009606047618f131b4215541a282b30a921a7c7178e8502a2348c36f8271079a0a642258275059a0aa4752846d044a38e46bb8f2503b63d243bb806b1eee25741c58a271c8e080c75d858d0ade3cbc24480610bba3a347508eb70b023c6414b851b1e5610bc1a7842b04ee19540f58019010619f419985a880d71ddc1a28f491c8e02ca034cf13084d01866af8066807b2c1c0208af90eea2bec0258d0f0d9a05446918505021a01045848b0715f200943ba8afb00a2014c7928ca11d32012c0c08f130079017e0ff80ba807b3b0c5848da10eea343c2aa834505661b340a88d2309fe32342828683065a1a7c7178e85079a0a642258275059a0aa4752846d044a38e40ba87a303b63d2457d814b0af605c437d83e10b36124c16e838b1c8e289c727803d04060f64036806b01c6357c0154053804a0424025815f029611a414a830f0676107c14981e300d212ac20d811f0db2001c249807f034e054402c8053060a0ddc08281c5037e18d41fe81a5162e0e6c191826b05fd01460128b0700822be43ba8afb1c5e012c7a48d0f0aaa06046d08e851d863c4c5808d7507f2017c7428b09160e3684012804115f21dd468785551602085c15980ff0d3e0fe404e8afb0302348c28286830dce02bc15486cd0f46159c25b874309fe32340ad835d02ea0df46ba804b1e923b0c78980b90dae041410e80db07320f0c7178ca10d72119c2ee82251d1a3a9c6af8693042a3ddc028405f80be2c0436687a30ace12dc1ae81751eee2574028405f86fa085c691809d1e4a0acc28280ff0d061a7c37382cd079a38e415480451d1a177457d8181022e357c33f40458e8e3cdc79c83cf008901461ca870a809b01842b640459d320dba020cb07008206045688f770a322c2414a8e851d860094789815f009607a437d8f490b62029c6d08af91942105c3ba87770ea60fe40c38135160235d46878217002e32340ad8d2306fa159c71786df032e02940578e39096e0f3415487431abe19fc08b85dd1d1a) (ReplayFast.packedGroup 6 0x2c0a00ac29b16190026139825704cd000e76180251e26000c58686d915a2073c552895d16123a142e0830f0012038400c8b071c8e2c141628afb1a1e057c0be804303a2039409481251b4201b406c8397062208a4691810b1abe141471782390b221a7c6b482d91e4a38e41e68014801303640018b0d15a21b644ae8147154a186457c8713001208c42e5400980062c340e78e850db2009458282c51a1e095c12a82b31b422a9430c8af91abe055c305869f1c5e0b341548a7f03b629ec3b7847700123c947618f131a4614140868e39079a005658686d915a20c3401381cf1d0a3dd47238e4f0d2a3a34022400980062c3456886d912ba32345838025039e2c2400b8b05058a06042298aa50b822be400a8ec30052057c584812907e6002419c816f06ee021c2a282c1058e00bc0bf83ab00a100a66508d0f161a2b444ae83971a4614140868b0d039e3a146d0825504ae0acc36c8aa50c322b44186895d028e357c305869f02ae02bc154870b1b1a29fc0ed8a7b0ede11dc38980271eea3c4c1c58e47144e26842088203049e0f2c23380290cce08940158d770a6e074c1ef40178eea2bea00ac003161a1b645808aa915f21e8c2b383fb0c321c2a001cb051d32005457c8003092e12643ba8d0f0aaa01b46d0803d02aa02c40388329069a1a7c1228e471aee3a647a480531e4a073c7bb837b1d860094789807d012214747178609002e3a640358e2f15f200f40aa80030932125c05880410eea2bec7238071004a01b46878da11e92014c79281cf1eee076c18787770ef2016a00bce830552118c112801700320ccc23f83191e823cbc2b7858d1d763a9416a85ed1afe357c6b440179eee1b247528ebb0b1a09742c08eb71d423a3434a8e4f1c7217b46bf8d5f1ad100560128f131d8600f41bd8af90006125c24c87751a1e15540368da102aa02c40388329069a1a7c0208b0715f6091400a8e830552118c1128e471aee3d24249848d00a63c940e78f771c5e182400b81c91abe35a46bf85ed1c72393c1ec817b039a075c06b81c0802f3c4c0a783a50591005657c8003092e12643ba8d0f0aaa01b46d0803d02aa02c40388329069a1a7c0208b0715f609147238065004a04240c08f4916ce014c79281cf1eee0dec7618f13061e328400b8015014e067c03f81a703b20e941558e2f076a18243818463044a02547278e3904e21b7c6918a2f00761b1200bc02500822be4001849709321dd457d810916ce00f45838ca108d20c3c687855500da36840aa80b100e20ca41a6869f02be0914723806503023d24249848d00a63c940e78f7706f63b0c789814d023e12a40fc87f91c5e18240188d0f1b42005c13882530dbe2acc69180c70b9500c671c8e4f0782118c11280950afa07240438069057e396c72e828d0af20b1c0178031012e0a3a04acf13029e0e9423f869506320b7c2d3406b80fa024428e8af90006125c24c87751a1e15540368da1007a0554058807106520d3434f82451c8e3a646bb80251e92014c79281cf1eee0dec7618f1300d600f457c804100062c1c3ba8afb02be0094084811f029a01f4048851d068604fc03280b116ce014c0e78f7702aa11a425481f919420e3c04a8af90082000c24c8b0702be04242468e5b051a15e4047825f04c2098c08183c906f212d4055829102d50256717806880d73a0c1548463044a38bc304806b00320ccc23f83191e823cbc2b7858d1d763a9416a85ed1afe357c6b4406b80fa024428e877500da3a646d08f49039e3ddc1bd86c91d4a3aec2c6825d0b023adc7508e8d0d2a393c71c85ed1afe357c6b440699c8e36843ba8d0f0aaa01b4038834d0d3e182419482450e06368424b84990eea343c2aa806d069a1a7c3048d7715f606047a48f251d861ddc64682011abe09c433f8e39022e177432a80951d1e01a2032c0031b422be424b84990eea343c2aa806d007a05540588071069a1a7c14c82b3089601045838afb02be009408481811e922d9c0298f25039e3ddc0ed837b1d863c4c06f823905b60bbc27c87251c5e12ac03f8a11140e09d47238777013636842aa82990566112c13a837b1d860094789807d012223742a5855d0a3a0194366809d0d3501966bb834d0d3e0b34304805b1d060aa4231822500ca396c72e8869107220d418e8a8d00d5026e0a783a508b618243818463044a11fc18c8f411e5e15bc2c68ebb1d4a0b7c34a8e4f194238e413886df1a4628bc2bb85ca80e3126436687a302ea1a6c16e83db0e0e1bd2035c65f0a3e06ca032c6c91d4a3aec2c6825d0b023adc7508e8d0d2a06ec727405b8aaa0d3434f860905320acc2258275059a35dc03e80910a3a157446e8343191a04240c08ec3040e32842f98201081a082413887451c7211dc72783c11abe1a540d682df022e1bdc0344003960a0094020877515f62c1c6878053007a073c04f8003004a010401e81cf0eea2bec0848b0702be0b0c04f80a51d060194717804b1e92343c0298f251eee0dec7618f1300b6029c0cf807f029e0e9404d405b804a1dd457d8041160e0b0c17b83b515f200f41d887f30ff2179c6468e4706fa36847178d0f0aaa0a6465083450566112c13a81cf0212057c0528e8300963d2474c80531e4a3ddc1bd8ec31e26053408f8d5f080211040f6860b1ad20e241b8869f04e63cdc16685ed00d6))) (q (q (ReplayFast.packedGroup 6 0x4660038404821f001c11d40bf8cee004674c837b0ce9003e0078011048e02fa003c00700062bfa003caf91606001c57e8ad105222bfa00bc0170141043609680a90065030e061831c82171814266823681a728bc069410992220592001c003014104165818ad103cd0026687800915f5000e0018b02818312f40604093945e0412014c655012600a200bcb0300062bf400b8af8814719ec05140d79c8e1042051ce2f0145031e29d80c68183035c28780c081e32be457e8501080e122a075c7a70d9a190c04584f48173343c58180031b4202e2072c0d70183039406040b99abe02e2060c051016b07f43a481ea80df2c0c0018d211a1e328436f833115f62bf46d0806e803f1b7c00f85170cee03ac05a80930d4d01be6bb806e8177189c57e409f813e38ba02ccf13015e1c7c02c40839612152c46e831c80e30204041807080c3328457c8d770cee03c422340098bda018400485ec806b35dc01a8b011a422bf405d825880130404060800880b30894789841100b102e66908afd006a02e2037c06f09d503061a1861c806b348436f803506860302037c06f09ee19c2043c94b010d004e78982fb0562004a075c67701d6027a037cca1068a01bc57c41058dba12ea081c2f31e25038607082b68203102c15c40e795fa28bc2cb4071810201c41bd80e680d702040358ead1d5e0b2c75088f70c3a0efc33b40ff867606a206ac2e715f9012e57c85e50095027e1e3844680b3145c040858d003612f42c1809f1d42016433b81fd0032014419980d480373c4c03e809f00b207f402880d5003609ec792850e81eb0cec11740eb816a024c1ff403184661abc01840e79d0a19da072cf3d01b1004e364847f010201642c681fd097a0354028400d801a004a070c331026a0db2032cf4300c9014e7a1805280373d0c00d40d99e860d6a06bcf4100a503567a0801a81a33c6c79540cf9e32121202ccf4900b1032e3818462818f0bc423140a381460c1a044c6951d1d00a60448692803f00a400f40ad8d9a02b2060c26f018100f62bf803c817b2ac405e406d80da2c32014c02902d9027669a8d37032a066a044c09d03bd00a60448028805b00b458640c195fa348c060405f960a017a060c1810695027604e8654817b1b3439e863b051102ee19b81168173045c19b8354816f2c2419d847b03de068a00fc2d9073a0cdc687801e8107020c1d040b39612249c07a40ad9562190c3d084a0814b2c2411989270a9a0fb409882a30842185a050caf715fe2c0c3bb409d816a156a043c9b905c901c63358070810b08f4296406d892e0d0420040618afa002202fc2dd016d013616e83968097157414140418a9e1362016cad1061900a612a81f6804b0adc2a4401f801217b200dcf49069d000e00d800315f21854582401b8006006c00f8029068210c200fcb09000602943ba8afb052a007c00d8349068e0c3c26180870eed007e0018b09014a006c3ba8afb160e0a5400f8af900062b5c3ba8afb0b4605c43cf801b12c62c240128b051032033c0ed872514220304742842301ce029414a83470de238bc0858da10d3e0b341548183030206346918d0f005a328436f8271079a119c0428127095635dc19d8f25069211a47a48f13098619742a281a71d320d7c1fa82ab01020ab4108888308fe01640f58051069e3d0425e86ff1d423a3429b80610eed007e00f8b0908d2057c32e814c805b000c57c85a315ae0634580401f80be2bea00dc77515f6000c583801b0096029200dc02d00362c24001877515f62c1c0528295003e0c3c05080870eed00b63ba801f0006029457d801b16120a540938109161211a4187802d03f212ac261807f0de1006e7428025000602943ba8afb1c5e343c2aa8ca1068a0acc034801f1b4209d40c08af9002e348c36f8683065a1a7c16682a916123a6423485a315ae2c1440c8295009a076c7a48f13031a05c43928d7704e21e7c1768a11140e38e41e680c100da0204108801b011e04bc01280030eea2bec5848b07160a206456b872505da357c57c80a5003e005c2d180411e4a11a414a804d1e92076c6878d230dbe06346bb81710f3e28445038e2f068a06046d082711c72030474c8e850aaa0acc341832d0d3e0f340408f1300d209d416682a900da084400d80db1e2638bc2aa8345056601a413a81811a461b7c341832d0d3e0b341548ad70b46063413883cd00da20643928a11140e076c0b8879f018202041088e391aee3d241528c8d00ce17747238e8d021e3a8421586ff013a12f478c84870a360cd41a781b904ee0c6c0f582851106014200dc0c11d322bec6d0810903023a1458480fd038e05e40538085033e15146af81a707ea19fc15582ad022e220c2ee81610035029658686d90e51007e5808af900062b5c056401b9e26006c00f82eb0d120292026cb0903fe0132043c087161102b600185a30319021e043827d01a102261a284ed0111029679280950cdd027e243809504f63c9203ecf1900f9027675b82a6813710fc79f409786ae120a04ac56f090501f62b78f3080e33a9c75e406d9d4a11aa035cea51d7901a614c844a80cb3dd421c405b9eea087a02ccf770865014e7bb843880a33ddc10f404583f62c22020c05915f900f616e83da8063235c1a84013802608aa017c153161900a61a0811c804f01dc11340178232) (ReplayFast.packedGroup 6 0x25438e81910c8e0fe458481550f4e0904086813110e6157401d8e470242145c023807500ba030407681291e49015e57e87a70176196a020cafd0f4e02f427280ac806f003c5828341004a2bf40208aff006e2be4019806d07f100ce57e8b030f4e0d0424b823d01420a54150829f0bea08d45848057098604dc0198155084a017412684d8806f0fcc39680fb006d01360ce83d680832c0c1e88afe801f003c57f403d95f22bf428087a7145e02c403d85af01e1003e581800f052a2c2457c8155019a0324582802515fa001413f80870162136430281d5026100c6058803c801f009457e8b0301422c1c00d823d092e0bdc1da8b05000a013401881250246003c57f8b09016200f657e827f15f21e9c02085af0a0600f4069864e809b2be41fc8afe808309fc32d4031804a0284583801b047a125c17b83b5160a2bf4018819f033a003c5848b0315fe2be40aa827f000a0162018c0a1006202a40268041048201b2018c05f092e028405580a7060600c40978b0880bf017c120806c80bf0134020405995f21e9c4a584710162136430285af0a061884327400f801e106c18181f0809b006c24b80a1160e009411e85b916122be45828afd1606167c2cd8aff04fe1362020c01b092e02845838025047a16e45828b090fd6059457e8b0315f21e9c17b83b5000a00c44b18a2f08e203c40988233018500c624b811915660284583801b15f208f417b83b5004a2bf40028b0315fe09fc1488155007a00c40468639012500f657e8af90f4e28bc078403195f21e9c1248131045a140c06240278a2e163405a402580062bfa00dc01715fd001e0038afd00062bfa006c3cd04d1001e0398af915fe2c1458180b102aa009c3a48013000e01cc1bd8e9900be348401e8ca10662009457f8da10d3e04d41948af916061e9c02680171d862c1c5828b01145e028406f8435047e08e471784ab00ca1d24006813d08aa0934261823508360a74723850102123a0c05b8c8d1e4a01bc02c400d81be01943a4805f1a4200f46508331004a2bfc6d0869f026a0ca4583804d002e38bc1668a2f086a3c4c6878afb160601cc57c8155160a02c41bd8e991d86196c2d782370082099436e849f191a01bc079800d01be01943a4804d007a2c0457f8017160e08fc11c84ab1c5e28bc21a807306f63a6402f8d2119420cc40128da10d3e04d41948ec312c6266408e8f251d06391c02c400d93fa20fc72e80cb1c8e089428b842900e2163400d8011011219546af8034800f2bfc581807315f2055458280b106f63a6402f8d21007a328419880251b421a7c09a8329009a005c7618a2f0142001c32d80410c0a04dc646868b00de3c4c0578e470d76031c01882251d06003404c811e80632bfc5818b05145e01cc57c8155000e18143458f13009a005c7618ca1026a00f402f83311b420ca469080250d3e0104646806f015e0dec74c871f044a343c57d84110102163400d8011013e357c01a402795fe2c0c0398af902aa2c14517871500c9004e125810a800f2be457f8b0300e60dec74c805f1a4200f46508331004a368434f81350652013400b8ec304fe3c4c14e8e47048a323403786bb018e089404c8aff160609fc789804d002e3b0c74c8af900be391c6508135007a0cc46d083291a42009434f82450daa0a74646806f0d7601cc1bd80c7044a258401384550ef2076c517863f01aa00c43d3824d0a0204f457d8b071aee2c0405080071e4a01dc74180d7002602041a1858d003602e404540999a1e2bec039837b1d32005c7618da1160e2c04050819f1abe00d405180810b1a006c008809f1d060a5404d86fa8117027c0084077823a0d1c20d4007960a0cec23d8077000e03fa03bc0f503de0f74388406595fe2c1403980b115f228bc2bb85ca80bf000c57f404d960604fc582403d80e600f418a8b02807b2bfc02f804d16061e842d88b0500ee01cc05884d9007a1c1c37a8af880bf000c0738af8809b2c1403b8aff00062c0c032804d0e922bfc58180030f4213a4039805f06762be41fc80bd03de03aa026c04d0132084a02fcaff00062c0c03b805f01ce2be203cc3b5076101de57c80a500e621dc03c807716061b8c2cd808b017d02960018afe8017000c690800a801332840018d211a1e14146d08afd00de0df4004409b815204ba03ac64d07321202039cb0315fe000c57e809b0e922c140398af90522166c026407395fe000c04d874915fa01cc03a85cb15f1026e57f8b0701362c2414a80a1061e000c00b8afd099e029c054812f15f20fe204dcaff16062c140018afd027d01962658afc80a3034407280510206026c06c4053960a029405940358142000c01a405180a2014c03240d381a62bf2022c045160904360898b0481eb03d435e40b3960a02cc58640ed848e0432037c06f0141021e0438b0480ab015458240c981922c12074c14b014102fe3d18afd01d2190c517816707ee13a409080ed05c502d605f80c080a3014405a40cd8546033202dcd5f15fe000c69081dc80a3016c00380508183001c0604105820a2c32072c00701c9016600380588027001c0094053800e014a00dc007003504fe2588b0c80db001c036412f800e105a00ac007002904a60038162822b045458641278e362c32092c0070435048e0038278823f001c356411d800e184a08dc0070801)) (q (ReplayFast.packedGroup 6 0x2ac008400380062bfa008c0010209003e000802c801b000408a400b800205ca004c001024d001e00083b6800b10c4000c007160e006c00a800115f62be400e8afd16062c2457f8b0502aa092c058810a8003002c1f18017003a028400585f519420cc457e8b0315f208f424b82f706460c94690801b1b42046c004800115fe357c582801501d21184584809d02aa391c00281010dbe004c68740059606028400b800b0bea2be457f801b002a2c240aa801d15fa2c140048001092e046c00683851e260dc479b8ec306f63a646d08ca1066234840708d5f0c161a7c7418e2f079a02042c68157015e1c7c11280950026343c1208055191a0124074823d05ee0c8c1928461013a28bc28b800f01220104002400f801200347178517003600547418b0906f63a646d08017003a028400585f519420cc469080e11abe182c34f8157015e1c7c761849702360e14789822506e23cdc1e680810b1a025457f824100aa32340248b0315f20554074823d05ee0c8c1928461013a2c140008afd0f4e004c687800500f202f42c340059e6e0dec050800b0bea328457c801d1a423b0c74c801b000a125c6d08d77006a0184008807d0182039479280cf08f6043c2ea842f0342041c2158d8b01b600a2006c01b002a3a0c584837b1d32368400b801d0142002c2fa8ca1066234840708d5f0c161a7c0ab80af0e3e2c0c57c8aff02aa03a411e849705ee0c8c192811b08c20274582800900020ed40968afd1d86008c10781ed1e4a0ec412f8d771cb6391c01e80131c5e1044687851701021b7c33b858d0cfe004411186b1090e0144217842b0caa045c03380dd0b16012c02940098036002c2fa84970236005c00e8afd0142328409a8d2101c201a41988b03025a04ac7618e991b42106c25584c3025205a45848e8302ca3c945828e2f027601fc1bd82751c8e008434f8609001a091438f820516120dec741824115f23a6457f8d5f00aa020c1c28c8d074a053c78986c9044a020423f858d0182004433b85170162004c004400d9b42006c00585f50142328400e8d2101c20cc40b4812d0956008434f80050256130c03f8185001a357c08086df1a1e003a006c497001604ac050801708362c24761801b0bea38bc581801d15fa08f40968b051c8e145c74180190cee00446d08ca1026a3484070806904ea0dec0948f25082a0bdc1da8e99059a0f3400680810b1a088c01e80250036002c2fa8497025a12ac08c8475014208f40958017078a0c5c17b8323064a2d2400f83330576003c021819301ed009604b80c11e262bfc4a580f9006100866af860a8033002c09580a1098617d400d812d095605a403f813b002e125c582841b16121054094801d15fa08f45178af905ee0ed45a4801f160600641d288dd0aba0a0401d812105ba18fc2fd8aff008a19a41c8401f802e00746908ec31d32002c00d8da1014200e457f8d5f00b60d0400a8b091d060dec00f8f13004217d409c812d026603f40368d0f194234d41b9838306621b7c79b81570c16040434f80af0e3e08940118f2508fe009400b801d15fa2bfc00f8f131d86006c00a8b0906f63a0c74c8da11abe016c005802119420cc4305869f02ae04cc69a81391a1e348436f8101015e1c7c11285f500da0dcc79b8341025a0e0c0118f2508fe102c050823d092e0bdc1918325076a2be407483f3041e07b41d8826d04be35dc72d81451c8e38bc0e1841100d6009a012c4ab098605a4717807f079a023c040858d0182004433b8e470a2d008e00d849702ba04a2010cafb15fe2c0c3ba401f80360d04005849716060e1c08d85f5083100760018afe802f005c57f400b86822c1c57c823d003a2c241bd8e831d32006c24b8da116060284031819915fa3484517800b15fe2c1400b8155004202c4761803f0026328408d842105ee0be457d8d0f0662038423084650646357c05480a707e6027436f81570c16038c04283e902021a7c792826d015e391c38f841101021634111801f027a06741eb811100ad007e2c78371070a01547178f371e26323423f80c1003e0042005caff003a2c2458280b1047a2c0c24b806315fa2be40aa8ca10042004c00e8b0906f63a0c74c8da1014238bc00582751abe016c11e8b03092e018c198860b0d3e0b3438f801b06120c5c0cc8b050c2a0bdc192811b08c2038c7618d2115f6343c1f9809d0dbe02141f481011e4a096c1e68e5b1c8e020428b858d0cee088c00886b1090e0144217842b0caa00ac64685e680432bf45818021027a092c0198afa80432c0c0aa80b115fa1e9c00d865b0216140c57d8afd068228bc00a8b090bea2c0c02382e9022201342098234803b005400dc01b15fa000c57f401b95f22bfc1fc4005960e2c0c57f800507a1003e5818aff0ee9001601b846916122bfc5828341004a2bf45818af90f4e055451783f9000a04f4095804d09b2044405d4005804a2c0c01b846916122c1401e8497014200dc2348025047a0d045828aff15f200cc2208b0315fa28bc1fc8b0902aa1e9c00280d30c72127c02e83f701da03bc09482dd0bf500160078f1300363b0c24b80a11d320074011804f006e11a4741805b1abe36840128ca10662055c305869f047a0d045828aff15f200cc2208e2f059a1c7c11280210d122c0c0028afd145e01046bb82510a3a17b41e680810b1a) (ReplayFast.packedGroup 1 0x2c1c5818aff000a004c006874915f2000c57e87a70022167c2cd800700160004389800880030004017400d814200340074013800a000c57e8af90f4e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000804000200004000000000000000020084010000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000804000200004000000000000000020084010000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000804000200004000000000000000020084010000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 76, 86, 91, 101, 170, 189, 206, 215, 231, 235] 0x88000804000200004000000000000000020084010000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
