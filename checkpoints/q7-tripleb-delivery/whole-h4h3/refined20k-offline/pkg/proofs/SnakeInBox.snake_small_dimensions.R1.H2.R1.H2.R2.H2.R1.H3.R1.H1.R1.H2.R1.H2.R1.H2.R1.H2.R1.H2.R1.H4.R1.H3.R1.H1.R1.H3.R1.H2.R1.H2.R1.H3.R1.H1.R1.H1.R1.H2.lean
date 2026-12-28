import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21842c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1c5)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0xea1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x14227448821) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xea19431825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe618c29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e43b869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1b432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d44e895)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f470881)) (.fork (leaf 0x115197) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (leaf 0x34c3985b0ae15029c43026)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232462889)) (.fork (leaf 0x101163) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1121ef)) (.fork (leaf 0x15a2744680d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11318f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2d4568a5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1161b9)) (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c54869)) (.fork (leaf 0x10117b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c63897)) (.fork (leaf 0xf21a432829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1111c5)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394668c5)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbc5712e0)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e440879)) (leaf 0x1ca2d452825)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x73066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f43683d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101c7)) (.fork (leaf 0x1c61cc35863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c6284d)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3545a895)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x1722644b889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d80a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c436831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba3344e88d)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf616c2581b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d236464889)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb155b2b4)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101df)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xf21642a849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10d197) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbbd702de)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10e18d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x108a0f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c440871)) (leaf 0x16a2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x72064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43a83d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a815) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3544e895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x121892))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10817b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2b81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e470881)) (.fork (leaf 0x1422644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10e1dd)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2b44e88d)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1111f5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1422744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2644b893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11518f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x120810)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21e434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1141a1) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11a804)) (leaf 0x1da2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f44087d)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1de3ac738e3)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x111195) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x107169) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0xd219c32849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5a034)) (.fork (leaf 0x1ba2744a88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1141df)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1be2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9442f543c395b61e3a1e0cad712ba1b921dfc30b060a08321d7cadd0336153c13b4377862a0dda1d6c19b09c10e9e1f483e504290e960f48adc87472a1c54483b4873b1ba456b43998baa16a21cbc955129a2bc21c6c39f074208321bec6ed15ad0dde187820c86d3175404b823286b7050c0a2821486b3175c04d823286af175c2d4435590ee27d44e043459196233c107433387360e6410643318b821f9a197cad708760cb603f811686570e441c7820c864b115c23283119192251a180c36b06e2085217fcf511ec109ee13d8db285fb09ec6d842fb84f636ba17cc27b1b590bde13d8daa84af095c66642f584ae332a179c25719910bc612b8cc685df095c662425f84be32fa174c25f19790b8e12f8cba858b097c65c42c184be32da131c26319410afe1318c9e857b098c64e42bb84c6326a15cc26319310ade0058c9084df09bc61f42b584de30f2159c26f18750ac61378c3884c3098460f426784ce303a157c267181909a61348c0084bb09a45ff425997e2096412e8be2855b09645ef42ab95a221f2154cad50ce10a9e56a866e854b2b54336429b95a2198214ccad10cb9060e5678182810b2b3c042429795b2027422d8134852b0e5c10642938a9a0a46175835c851b1cb43978af08517086c35388d50d350a2609c8ad884fb37141768dc684f7369c0008da884f3328c3b18ca484ef079456e402995b204d4014813a84eb015456e427380fe01e2138c9ad135e083a021c33700860cfa135cc17183209963598ade84c732541108c9684bf32cc65a819d833a2b7212dcca31656329212bccc10456330a12acc8118fe31545928c568017310c005826d04de31ec12a8c2f187e313c005826f04c231ec12a8c7d18c6319462a8c57189630f41388c2c84ab31b46358c251632309a005c27304ea09bc620826d186609ac6118267182a099412b825b04be098c12a800b1ebe3d745d2400b80162eca12ac2551781098e1318bca84bf097c5ec425b84b62fa212bc25717f109961328c0684eb310c629427384de09b41308c6718d2315462b8c43189e30fc6188271983e305c5898c1884b309645e68219179d096612c8bd084df30d41118c3684db09841358c2084c309b4137826104ba09645f98bf517da2f845f18bdd17a2054c5e7426f84d2300a136c267182109ae135826904ca3012135c267182509a65fd800317f9099e604821b1815099612b826117ed095e12d825717cd096e12f825b17ad097e131825f1791098e13182651eba3d6c5d1426580162ec2131c255177d098612b825d17c9095e12d825717a9096e12f825b178d097e12f82611eb63d645d0426180162eba12fc2551779097612b825917a5095e12d82571789096e12d825d1eb23d5c5cf425d80162eb212dc2551775096612b8bc304b2096c7aa8f531735096e0058ba884b309545db425784ae09647ab8f55173909660058baa84af2ee412acad31769002e5678ba6801300245b4800a84a700245b3800a84a300245b2800a848300245b1800a847f00245ac800a800f002459e800a800b001458080068457001457f80068447001457e80068007001457d80068003000457c80028443000457b80028437000457a8002843300045798002842f2b545688aec842b2b4c5678aea841f2b4456a8ae8841b2b3c5698ae68417002c5638008840b2b0c00541e7957e002a0f0cabd0015077655b800a839f2abc00541cd955a002a0e5caab00150726554800a838f262400541c3930e002a0e0c983001506fe44e8006837b226c00341bb90be000a0dcc85b000506c642b800a835f214c00541ad8f0a001a0d5c77f000d06a63be8006834f1de400341a58e96000a0d1c6d3000d06863688006833f1b3c00341938d9a001a0c5c6cb000d0606342800682df1a0c003416d8d02001a0b5c67f000d05a633e800682cf190c001415b8c82000a0acc63f0005054e31d8002829b001c31b80048293001c31a8004828f001c3188004825f001c3178004825b000c31680008257000c31580008253000c3148000824f000c3138000824b000c31180008247187400441218c32002208fc6150011043e3098008820b184400440ff8c1e002207bc60d001103ce2f4800881df179c00440ed8bca0022075c5e30011039e2b6800881c715ac00440e18ace002206fc56500110376236800881b711a400440d98602001206bc2ff0009035617e800481a70bec00240d185f20012066c2f70009032617a8004818f0bcc00240c385e2001205fc2ef000902ee156800881670aa400440b1854e0022057c2a5001102b60d88004815706bc00240a9835a0012053c1ab000902960d480048147069c00240a1834a0012047c1a10009022e0cf800480ef05ac000407582d20002039c167000101c6059800480df02c4002406d815e0012034c0ad0009019e055800480cb02a40024063814e0012030c0a50009017e051800480bb0284002405b80de000202cc06d0001011e0348004808b019c002404380c6001201ac05d000900b602d800480530164002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b7a2bbc659007e2b5a0b8c221032a05c2129c2531571132e5428ae315120b5c26544eb95ca174c275456d800215da1cfc39f0ad901e610d80b7012e01e22f0ca850bc115a610d85688d0f086c04d8078870b086c03f838500f111a610d869a80130024234468585462122341c7c905151a061ef8b1707b104f656b86e716e60df209cc13902790f2e1e58ae2816b088c05a44e189c22b9233fc7eb15bd19f63f78ade8cef0004432424184822982338c9c115c519be4f28ae48cdb27b4572466393ce2b92128c251156119864f18ae48cbf27ac572461784a6185a08dc11b15ad19763728ad68caf1b9c56b465390362b82328c19d15aa1daa161c0010585193604f8ad50d81130e2618ae288e308840b8423f847e11c2325c21b00f1045608a8ad6822f045c56b411982322b5a08ec11d15ad192610c802a83d707ac56e4303800a0c0a323c4cb15c513062608ae2898f131c57144c5898a2b8a271c4e315c913a62748ae489cf139c57241b3845606ca2b7c2410add07660ec8ada83a7074c56d406b800601aa0eac1d515b5075e0eb8ada8c8b270c5714643938a2b8a320c7ab15b518fe4e38ae28c7b094c55c463b80122b1231cc7e715bd18de4de8ae2826f04dc56c4135826a2b6231ac71715b118ce10d869a8c631c6c56c462f8e262b6230fc71915b113e638a8ad889eb002430f42bd89ea13e457742b395c6293429a84e484d30af41598c891916320463f82550c5e0acc644825518fe3204645872518da31c462d8c4304d118be56b814b18d631c462d8c4304d10ace159862f0c620acc621826918ba3114158857904d60abc12e859b055a2f6c5838bdc8c630acc62b8c5b188609a2317cc5518b6310c13441d183a22b6a316c319063e0832315cae50bb62b940cd82628c53033c065820c8c4f2b5c41486b1073918964a08b8b128d188e56e818f03e607ba09dc13b15b1166e2cd8bee886b10d47924621886a3c8a159c2b318ed09ae1358c1a8af315e4614461d8076011c19c461b813a0a7411946199e02295478146159c2e0dcc70c46139cca247473344618546118438881368c2325cc56c460f866e033419c460d915e0c6c4a14609800a0852300cd8d0546362a2ffcd611a7e351a2fec95912a60c2419b44eb85d613aa2fcc19b09d117de19f8b05067517c603982768bd70b5c1da45e9874e179e1bf8429077907b60f68adc8bcb065c56e45e3950229f457845e195c62a2416b84c28bbb0e5c4a345c195c60b5c2df84c28b631554291453d9566198a151cae10a7a0a8c56e453d908e2b6215bc7930f2a083a136cae308f614ac26142638ab214f2130cadf0fde2df43f5425f91aa2344107413f95b20a2458b813e84b70f9c1f18aee84af25145c789408017096c2d8825704be099c65882630016310c1308c4b056e095462f400b856e09541368c6318f2002c64945b1999e336212dcced19d616c466d825b19b916c61338cad05d20bd415fcccf19ad099e15f85b1056631e4133826d18c916c664782b318ea31ac6368c8d19022c9c63f42b384ce3184621826984b2311a133c25904c2313212cc2b30b62170413382690b3609622e0c26b183916c62bc8c2a8b372b745f6805717d516566cc80071b3516466e980051ba9163e6f088af1bc5162e749845d1d2916162c5858515c63bdc5278ef88b172b6c77b85471df1161677b85431df110d621a8f210a6a3c7a21ac43515c50ad67a082531e8509be7a480091e9509b61308c5104de15e41368c2e84c30ad42c2826b04c116162bc8c2c84d7305c60c826b01062b5a2bccc25013e309a0f4c38105960ef20f2cadd03ca023c0f4457785ca0c64161456d8d461a9c3548ad70b7e10ac16783b48ad71fb456f45019db6140476e456991b61a9434d45678de60e722b2cadf150e1fa22adcedb09ee3b722abcae313862e1c4e24553812a08522a8cd511aa6200456f429587260a522a4c3d5018e0f6a29ec2eb09c114de4cb8999041d14d654b8ade8a5f2b6438a85130a4f1c7c10b40d7867e010c57184cb0986035c05382148a4b1bac56b44f1817a2b62277c4ef09e2085228bc4930922083228ac45d06cd144e56c871503161c4a283c3010671140e2df847b0b6913964df8ae289bf3b6c4fc8edc88cf0e0c233424f9aa2093c6a9448795ba121c2aa845106ba0794061808f04290f2647583c889bb2a8c1d78ae489b3228410744d191d2134226acf270bbe3ca2268c8a11285133659681ea899326944d1820e8977342468f413d827a2b6225ccadd03de2cbc1d244b18ab20d8a256cf0b04823c321f5ce6507d6399a255cedb1dba280c5028216894f04fc56c44a5870616ba09ccad9162a04e2251ce3b1c9d127e74f823f1d4111fe795847e893b21e4571449b96a216c224ac47b0b55122640d8ae0890f15541b043ff87fe3cd223fc3ff1e6511e64f989f115e111de5508a9d15e111be2df85b288db27a4572446b95ba136426981ea88d32a844228ac488cf16fc2d6446587722d0c1dd445195ba15541d244419db613cc76e44359e3e171c79043ff9e5e094479843f992ba25dc1e943f18a9a2b921ebc7d50fa6083a1e9c8a512890f3e47383ce87a3268451743cf91ca083a0f7c1ef15b906a60d081a9042d0f2e2638b43099109166a882451aa50f26474820e878f0d945a38360878b) (ReplayFast.packedGroup 6 0x200656c809d02691ff615f82f48ff30bb41ef47f590da19da3f9c31d062e08323f8c09101691fbe6a887fb1aa51f8e36b871b0db239fc36d82fb0fc51fb61ad81408fd7320463f815d02c208520d5c1ab0ad501ee03d864a8fd336d416c8db68fcf086c10647e580a601da3f1c6e31d661f4c76087e19da63b8a202c40504291f56780855d1e051f4e34e858b07fe1a8415f847f05e91f3e35386328f8b1a8c31947c38caa1c7c29247c195c628ec4c6877a8f7f2b6438e86bd0c691eee29685b08f731afc31947b78e3e06a23dac61b0f66067433047b38bb6066c30d419f8c72067c2b5477b95c61dcc3bd47b18bae16a2062c0c1018a08323d7c95112be11e23d6c06d00ce04723d5c533007a0cda3d3c237165a08e23d0c0c1018a1d223cfc76903d91e7651a8a2e8397072c578479995b6074c59481d88f2f0b541f283bc8f232b6c307874503a5159e0b2816315dd11a656b86a50ace11a23c5cb7f0ca51e2604f809d0c5d1e1e22980bd08491e163c68789041d123e24789a715c91e0e19c8b4106791e0604a82368eff2b5c414871d0d5625741ce477d949e2b6a39fc6290e7d1ab656b86ad0e3a0e723bdcae30c7e190c43a87798ebe085a0dec643037a13923bbc94f12b611e23bac9911326083a101c86f0ced07f60fe8203074d1dce4fa89f7042d1dc61328ad68edf0a8c329476d84762c6c11e44cd95ba13341d2476b847608cc03082148ed30a3c14f8aee8ecf1d443a2808108c91d9616582c280ef00bc062864880eb01dc03a85a88ebb20b44148ad701820cba3adc5d70b521d5e10f821d04191d56019873c8ea7210c41086528ea307cc0fb83a68e9f0a0c329474d841a05dc241821d0e9706542384749891a122c106474583e607dc10a473f88a6109239ec2d70a820cda2e3c8bd1186139229ac5350b8e2b8a39cc18f049208da39bcadb007607dc0ea472f82e60852396c0310c911ca64ce899f041d1c9e4ac895312ae2b5c299803d06711c6e1f58e6e8e333aec76847179d763b3217cceaf1d160be238ace691cf10b161628e5a8e27390c72d47119c863952386ce1d1c6509f613e8e068dff37cc70345959be638322c7c5950b1d1a6e6ab8d6a8d33355c6b8468b8d16350a34bcd2f1a851a566978d488d131a2468f42b9857233ea349cce119f5180615c8cf48b23338467a42f7858a1a6c72b42c5858a1a6472242c5855e1a5c71a42af855e180470f42af84fa1644704427d84fa0abc16282f71b7909f613e8df4855f1a4415786951b051a4634786931ad91a3e34686911ab11a36345868f1a891a2e345868d1a611a2e344868b1a411a2617786891a150bbe15c82ef19ed09ce10d8013065609ca15cc2c10572338a015c00f001a086402883bf00551bf622e897a8d932604364467b930219ea376ca5b0ee119e652d86788d672a9c54d4675956a25f2303cab50ed9161655a86748ac72acc440450f95661d12256cab312d50bfe2b1850e830f158c0c341858c0e0612043c607010d096612c86b284d70964638826b0b0a321a160c25905820bfc6394435895a10d2354c4ad0d511a7634e86a88dd73b6477446e99dae3ba2373ced91dcd1b8e76b8ee68dc33ad476346db9d6a3b1236cce8305f91b5e7318e748dab398c73946d39cc239ca368ce3b1ca11b3e7098e288d9b385471546cb85e637fa13dcd7704f51b166bc827a8d83353c6b146b79a5234f2005c00b1a2d1ad60058d148d6731c416042598d66096462446b3988a3172137cf3904dd0bd679b826e85d33ce479e42bf9e6e3cf2133c26719fd0ab61338cfc8017099c0058d0084d30ab467242678d660afc17a82e904d2099c65746b3855a33a2357c2ad19cd09be79d826e87ff3cb41ff44359e3a10d2354cf1b0869188678c86208d433c5c31044ad9dea12b234ecef30959166e778859a8b173bbc2cd45799dda15e217ece9105f90bee74782fa893f3a3424f858b1d31127e24f8ea48d37390434cce310d2f386c300ce050b2309f46f842f39b860bca178cdc105e10b8e6df82e28b1f36ec162427d85ee163c2c88db904fa37222c8c5911bad163e2c78de484f7362413d42bb9b0e0aea158cd85056116566c082ae85ef1a5417b85951afe18046c745958b2a367234acd690d273554348cd410d1f34b4346cd1d0d17341c344ccf305df0ae466f42c1990a09aa15cc5850d120bbc1608ca719060ae2344cccf19a1161663782ff988a316212ecbdd04b90ad65ed825c84df0bfc13782b51e8d09be1378f4e85ff0bfc2c282b51e8916161378f4c895b12b478485851dfd12b62568f128b37166c78385851df9166e2568f108af315e478285851df515e62568f0e85fb0bf42c58e9c85fb127c75442fb85f6162c74d42fb893e3a9a17cc2f90b163a5a17cc49f1d450bce17982f904fa374217cc5911bbd0bce2c78dec85e30bc4179827d1b9d0bce2c88ddc85e3163c6f542e385c60bc413e8dcc85e316446ed42e38b1e37a2162c2c505c609f46e542e38b223762162c58f1bcd09ee13d82c50c02365a162c5951b490aee17e82bb0c02365215dc5951b450ac617d82b10c02364a158c5951b410abe17c82af0c023642157c5951b3d0ab615682f304d232ac17142ad999e3352135c26b05e20b1415d8ca884d7333c669425d856215e413582af04ba0ab42cd46598eca))) (q (ReplayFast.packedGroup 6 0x39c2be859d102a2a1c56f45e1911a1fe21e5cae315b614b40bb83cb08e2028410a803703aa1d1456e41678b32059c09381250bfa2b6c29985e102ee23ba2f0c5e115bd20564b882d7102a2b8a477c8ef15bd17f6570878482cf039c2fd8ae10afa16642cf859d15be1f2c4b58adb02ce20a456b891b02ee05e457186710c862e1429982d9007a25c446985fd1291059e4bb8167024e234c48d8943123e05e44b688f092ef246c0bb817911e219c404182d9076d25264a188af129125c621d83bc92db23cc338496b824e04943c28ae0923711c448d8adc92cf10f44a14927924e2b8a4b2c09d07b5144656c8add0a22258656e804d0aaa0d8402384508097012c09c40a580e6029411d494982e600f4180833a927b20a456f491f95c2247c0bb8adf0d4e1e1456d477190521ac432e408381061dc249acadb0a66248a499c003042924c648d8adc92571f2c5438a78924f19c45bd863e924b17942384923807a0742283c3090a0d065e0cb84e0923f05ec0bb8adb15be209c3e58a870c712476001821681cf039c2aa8adc9233223433b41b7950a29e2073c0e70bda17cc2cc859f036d084644682109207015456c488f92ba250a288c055090d084e21d87aa840722841014211911e13820dbc1b715c211c41088ae10f1d084656d890315be1f2c28882110426096a288cae11246194c414891911cd06de039817115b9039e57085ed0be616642cf8511036e2b6c48e80e7123e24943c540e795c2096c07389230f161f2c56f4925924607f456e4923854607b248fc7cb15bd038e06e80e315dd1e3657083c90f19247648d8adc836f24740db807302e22b720dbc471036e2b7402681ea923b240c23883a703122b7248dc07302e1246601b8ad6922f09fc12d4915853a09da489c17115b9240e0b983a69203263c5518a7891ff263c1e748fd8ca60a8c0f748f195be05e40bb88f091f700b40f648f795b6194c56e82a303ee075403981ec91e318e4477ca8515c523b656d817f03a9239e413882d03a5239604e813691c70a2402f813482ff05fc32c8ae2823323c404183b880530464014854904290f3e55183cf14f1236e01e853b066d046656c8143012604ea08bc11700ca046246cc45b013a0f52293c71d0a4d0e8e54283a305ae2b8a460c2d70a560cda45dc1d10146074a3bec5330ef922ce4ae894491630b4419f485981b208521c2c09b070912562df84948fa70954160884718d50ace571886f056518661d98b4f07690ad656e819103e607aa13cc22b042d023615a88590c32389c71c8e21011909a613c8cf115ba2b6c66e81fb04d233e468646d9856a1f4a357c8590db10be630c885905f115e615a8578893f216424f468f84f21aba2c7c7e90b1d0b8e3f482e284bb09e412e868f1ae10bc63f482f08d971fa436542ad84f20ab244fc27904d10ae612e82790571099e13c826684fb097413c87e904f91a2e13c825d0d151a3613c825d0d190bde12e87e904f20bda157c25d04f21fa41578e328c03097413c86008d2309e412e8690913b097413c868f1ad51a2613c825d0d110bbe13c825d05dd0b0613c825d0581095613c825d04a91ade00586b6858b09e43f4825d05891a7615a869c886b0ad421a46a9856a1aa22cdc2b50b35162e15a858a8dc3186437046db8c321b6a17dc85905f50bf642c8e8505f9226e30c8eb091331864759489792ce18f20ccc19908e1225616b842906fe0ed2449c19b047522462ff8d2b1a651ffe5198a3915e11fee3ff87fb042d0476434823f15dd046e08e8b030235222e46c88db041d22162a7819704ed0fde1f780d104290fbe1f783f715dd220e1b88039067922061868313041921fe640872518fd096671f83eb04b121f62ed819b04691ca64c787730c851ad639486b5041d21ee7718ee509be3b2c767487384ba09e4678868890d30db41b78aee90cf254c4a148658c2a3892431c61910b23ae45718e031bf2382c7138e391c9639747378e7f05f63acc760881f1d7a3ac424f8e7b1cd639647238e3710c31854710481f856a3b5440f86eb0d52162c42fc3ff0d4211fc42b44ff93f213fc572485d88ba0d7242dc5550ac2229442aca3b145d1ad65718a8310e21392005c2790d6a216c67787d510aa002a42dc2ad00151f560fd8cda8c333aac2478eac84f3328c30c8ca3194a1f5413c8ade8fab05fc56d461995c6196465242b58c322b943ea8adc84bb216c12e85770569216e56d82b50082097242cce89087a3a1a42bcf3f04dd215613482668a9b1534291485395ca0bac2a684e084c7098c57244b185d612c2426c80b0f2e0852425c45d12e60f7a2aec55d0a9e28ba424c867111219da423cc81029631fa420c42b08490146028802e9073265453c402f805e192241bc63502d618ba132c2650d620eea3e1cad70e3e19543e1883596e2195a419c7210e462bc23e1c7c315ad119613286b108c920c62a7852284a728fc129482f859e208e17382c28fc700cc324408d9c6e393472e87e280f7023403d481f9dc63b942208ec91d9d207643486768413340c1048d04903333c42c848178b860f12135c5c50c2d09667238e591cd5095612c825504d520565428ade902702043a248119c42203e6fb8e0a901702041f4846483f7340c0fd8d0487f739941fd8e6690132b6c10a8745006e1e62403cebd1d9d) (q (ReplayFast.packedGroup 6 0x1f4e02a8adc8f1b255c4a5473b95b6076458481d68297052c39d8ad68f1717c410788ab1281046e08d8ad68efb0d143e7476381aa0852340cd471ab5196656b8c570fa5192e5718a850c7d09c613888ab0ced1876127824515dd18361ad87f089d3138406484e88be32374470820e8bd722ac46e8942871f0e3c16583051045179601883368a070e0c2eb850289fb1dcc32f44f386c62d141b043cf91a6219a0bfc4fb15dd05ee4ab894282f335443fd8d5282eb0cec59f8338823310f44ab85ea81cf05fc3b18ada816f026432540a5816e02e4106403995c215f42cc859d01ce00e4052811915c614ac1e784f302ea05dc0bd8adf15b605e4413819f0ad606b421b82d70c8d13ce2cc811915c614ac2e0443789e614245728215140624721e7c7cb15bd0f2e21b8aee82f32a1c40a41198b3a16342cc857d0bf6039c01c80a502f20f2c08c83ce87af183c2f843cf80e6214a08ccb930cb20f3c1108ae1061213f453b83c911a60f5c4988add08760b6408c84e50efa2b7c31c878d105a179456d44fd95ba0c242aa84fd15c21e3a27ecadb02e614cc01e83010a0e13f42e345f18c3a08522f2c03d0f21171e21e894689fb117428a836105be013410a449d9cde3b8c73f8ed305f6119644c8ec08797167c2cc817115b906e604e84ca82f3029407385fb15c215f42ce846502f20f2c24e83cf15c206e432c84fd0b8e17942728adf15b622dc2a38173007a250c469893108760b4408c82150c72239c0fb8adc8bcb196452684e5150a2b7a27ec4bf123e24c2268c55504ed12d64158a490c7912762cc859f02e22b721e5c59d0b3e16342cc857d0bf62b8407380a508ca05e4539862508ba127445785f115c201cc1e5898f10a50f2e5718175123e17f41e5821512c20a8c3c5449d8bf62b845398a650b3a16342cc857d01ce11944a184b5010617c4039849d15c6263c42941798b3a16342cc857d0bf62b8407380a508ca23a445084d10c4a254c25a893101060b640bc8a65133a2b8c24e85f082f319dc0bc8ad905da212a0bcc45d0cee05e42f085e515c911963e58ade879f2a0c40a40a58072039c2fd8ae10afa16642c6859f0b3a02943e58ade82cf2cfc1dc40a595c20294571816702ee1e3c56d40a5814a059e0b88adc814b02945428ade814b2b8456b893d0ca60a8c0b383cf014a2b8456b893d0ca60a8c039800308ca2b9432c8ad7127a067c3b940a5814a0852232cadd0a9e23ec44243cf95c224f432982a315ba01cc110800504da11944fb82df09fa05641e483cf14f20f7c34081e708ba2b64306894689fb1fe446f83df0d0213f41ec47f994f22a8c11983df0d0213f2306c8430f5d13f604f845d15b2149c30f446595ca153c274426d89fa27e4572416795c22b5c5328a7504da01cc49e84650ca62b8c56e82a3131e2b942a7888509d207b427e80a70c1900e60738ae10afa16642c6859f0b3a059c5328a7500722b5c1368073127a194c56e82a308ca2b8c4c78ae50a9e221427484e103da029c064860d805a0852232cad715c22b7c24e80830d62119459f83b684db183457182d704d91836238898f0bca2b922fec2d5126117c62cc859f02e22b72288c135163a04da25ac43d12a60ee224ecadf02ee05ec56d88270c710fc657186590c6d06e616c8931123e127201cc16714ea039c2be85990b1a16740dc80391352263c571891f05ae25c201ccadd00e62b84572854f09d2138405380c9042a00e41f8878b054623ec2f843f195c22b6c3a2853315be239c47b43d782ee25ac56d41b982ce16642cf892513422b920bcc179042222341f8417985da1a020b3c0e7044217ec57085990b1a167c2ce8167079217f456b8179122601cc49e8adf0f9612241518add0aaa17c40f68055009a028c56c82150466027c3e2820f0372250416f884a82f317f456b82210bf6059c1e480e70afa16741eb85fd01ce16642cf859d0a2205e430684b515c62a1456f460d95c22b5c49e892702f62b7c3e58639167e11920bccadb02ee23bc0bc451182e22b721ebc7f912ae250c4a3822107922b5c4ab860d15c224f428883d715c11446288862715bd1fe6570822107922b5c1de83b7087a020c4a189470c1a24f41ce851107af22ac1eb451188ba122415186fb0a21132e1ed8b4507b112d625784b509962b7a2fec16701ce17ec2be85990b1a16742fe88f1123625b416c8adf15c21f2c11083c90ff205e456d88270ec61e2c49382a311e618e404182d50772085421e8949128525b62cc859f02e22b724a4c8af12c105e60bb81790ce1246e2cc859f123616742be80e7126217f411085fb02ce0f244a488f10bfa17ec0b380e70afa16642c6859d12e223cc56f494995b605dc0bc8ae30ce221e42998949087a0c243d54931877a2c441db48f395ba2b843e58763104e08841e480730c721a9c10788ab128623cc33b85e104c523c62fe82210bf6059c1e480e715c215f42cc859f0b3a11743128941128e22bc21e88f112e21eac56d891b15be1f2c41387630c721a9c455820e923724c423848f18bfa16642cf82d911e21fe40b88adc91e317ec11081670792189416c8947087a250445785fd11e217ec1108167079217f431282d9128e10f4493852b05a6085401c850691e32b6c01e85330c1e085430e81d511da05dc33847f982e605d44938ada8bfb) (ReplayFast.packedGroup 6 0x310c510868884ab310c12a44bb944212ea005ca210016349c69e42c5870e2884621898305890ffe26a83fe88ff135423f4a69870e38da533ca211a4929965108d2294c70e1c71c49fb8cb627ec19f465b92c6196c32e4a618d6220a452a81810cb92956414862714aa04f252fc5b3166e16aa52ec5270ddd27ee21e89fa94b7255c4a14a59812204da52bc6b11052149c1be862714ab15dc527c43d066d292e01989b2945720a44ab8a2a855f28841c38c431c060aba42fc4d50d52217a003c00715dd0fc60738671172a0fc2524c54303a5248e2a18a3d12462b6a523ca211886180425d87d50d111a6634c82b0948b06442764a4396960cd20bbcadb02ee29062a081d081b3036451bc0ad042911c622c84f4815702ac05381d8831b06340b984709463150419a46b79442349435b45ff9a9a17fa516ca29035907fe151865283fb07f40ff825a835b0e745b6837c835706b40d54a2b8fba189c32e8181035128a631c81a90cfd289e0bb874a944334643e68d1a912334fc6a58890943316fc1c585aa94230e542eb892d925a16a2503c155026d151e2a38a06941f00ec1b88174941711947694a0988f6175c23345e588761792503c54114032b8c4fa863e93ff1a6c2c749fd95c60b5c4fe45778aee010456d49fd8b7e191a4fdc0410cb90f761ee8b1b07bd1e062eb878093ef35441248d5293df09346958d531a661a024f6cad7010210ec08d49eb8e8a27a60be81d493cf083c2f8867693cb175c30d49e38aaa0c241ae42ef98862b64635887f05dd0b0662182c10cb1278669a8d47134d1f363e68ae0894b175c25249df84be250a4eec83b1c1d12562df847b092a2cdc2d948a9914622a410749db841a276604d83d493ab2b8c51d863e925b2d742d7465f8f8e1f2410742c18582095443f8c6c832f2b943a482eb032d0fd62368b890cbd09e61fa892d04f1273e17585db11b1272e073867c93930ac46ad8d6e815302a410a49c784b21f4a4e2cebd0c423b3c76f857891f3255c47c4069876a01a41de48f98d6223e2158c9830561163e4c1858e8577260c15d46c593061b1213dc98304f509f64c1827c855f260c15749c3842a0e9c16883ba93831d7c29349bf8bb60f6604a83d884f309e410a476d8ff61db216ec38105ba0b0a4dec08f0116075a4d9c0cf009e1922409c3bd07720b4440944eb8b7216f44b644e195ca0bac27580a109c126c62de8616935f117442589ab0ec526b60cd84ec93570f7c03183d4935309b427f82148a3b16bc28e85ac8f7b340c3de8d048fdf1fbc56f49a79aba34ac34b49a59dbe3b8426f8eb90e2d267e541890081cf039c56f47d195be1a9c3e88638933b10f44a987aa93371b842c84999814e191a09dc0910275264e00b80110665262e2ac805506b9262645283ce930f2b942ac83ac8a87150c2a38ae3147a2b6a4c2c09d08a60f524c1cd7d050635ea133c26719e233e21c3ce2f070e38b24c0cadf150a18e231bc637172613924bfc2df07be03541b2472b8e561cc410b497d8856259a4bdc0bf018e0eea069c0d901a60eea196cad7041a031419643ad95ca17541d64273814a09ca4bbcae30ce22e1432147cd8f9a2b7a4b8c05508ae0d724b6c1f903ea2bba4b5c6a50c65098e57282630ab20bac5ad84e292c310a416b80428faf357c6a987d71a36348c448494999ba1a4c56d8d0d1a1e07ec677859082f7097c0bd492590da097c33b489b9cd639b43098e530e21226613a82768b373b7c2cd42078456149a0ffc1ff040e0e9a08cc05b0231094654582508d831b0469f8d4a8fd32b7c542819e839707840e5479f8022005c14a82e5089e0f52370cc6b1886095236dcadd07ce0f8c3a8879e85fb0bf437042e385fa1b6a158c2b105c50ab61568d1084cf099c68946e191321b8224fc8991d850bce24f8e691cf90bc617887e905e6380241fc2f11bf920ee1788dfa893f127c44d42fb9d020bea2b0c56115b90a0e41d8adf107e0a0c56b483b95b620ec56f448792c2121a45bc147116d208e4448822902b04ac40a477d82521df2306c0210c191ca63948ae28d6b1ad4571482f889e117448d4389862e0e2441748fb92c623ea453c12b114d014605c80508e43210c39084f88f631f2c3e687b08ea71d4c570491f8f921a9c319472d862a1cb2237c9a1131a269c2378ae28bf32b942ea85f886ab0d545714273801a09ca48ec535153100be027802e871f122c1c7455b91c21ee20bfcedb1dba156c0bf44378a1610da23ec47d07020b3c2b646b98f921ae434f863285570b64155408581060212349c68f0d25246e4ab8946922722b4455820e91f71ac443c8a9511f123de2428ae491e739fc17d48b7916e2b8a478c0530c9123be2a28616916f1dcc3af8670914f049c465888d1029221624084830419215e22b84248623255c18846af8d5e1b6a017c0b9005d129e26f8ae480af015c56e413b95b204ec58684a68e333adc57187191dca1aa41ff885708fe1a842cd8edf1dc2137c76587168fa7226c73d849e829f053c3928ad888c31f4c230487b8042007c6408c7f0fd6053c56b887f15b1219e5718eb71d7a3b54375869d07fe215c23f86a110f6162a416ca8f0c790dee70b837b1c31208e3ba886b0ced205629b871590e219da1bcce1906f2385a17cc71505f11fe645582b68fe3223c26cc8a709b1)))) (q (q (ReplayFast.packedGroup 6 0x1f2c53c8aa1153a175c2b08193129a1ffc23c83d101f2155a0c9cae315b62bdc56f89a10b3e167401e8a870f96175c4a188ab01f20d542b286750f96175c2a18a6b056e18cc56e809f03261e9c39c8549042e2bec499467588760cd2213c8af084e2c1c51740f98f962b6c3ac89130c66027c1ea834708762aaa014cadf0f962a1c56d882914b6255c24488af11562bdc4a382a315ba0adc58786fd0ad2188c07c809f0e0e00a20dfc0f515ca2b8456d867515be2a1c4d087cb15ae1ac4414867f0c722b5c3588829060e255c515865d008210a439e83370a8606fa4bcc03b146109266a88d53049225e2213c8af128503d656d89ef084e00f42178abb0a820cd203ac0c500ea03d23bcc7790aad2aee4f78427085e2b6c01e839515c2175c56f8561089e0c1c19a8aab0a860d1c1ea809f123e2b94571898d145e1fe2554c29d0269109e4f78ae1084e2b6a216c58f0c3a1a6a213cae5072a2b74587844f0bae0c1c4bf855f15be2b5c358882912ae189c32e818100822aec2a083350676107c213842d068e284455483d50f9a08bc47e4abb8ac22b8c4c68abb15be2b8c54a87950d6220a44558a130cbe06fc5144abb945e150c214833493df37bc5708d6519ba227c1338a671a5634dc1348a65112235cc15d883b0d6e1b0413d86cb15b619d401e8e771e2a34fc7758e030c2a383c3678e2514c61b4455d8def19ba227c13386b714ce34ac69b86c115c2359413d86cb1c061854367826914ca22446b982bb1076383c7128a630da22b745878d3f1a66351c56d8675007a39dc78a8adf1dd622bc50f8a1315ee2b144f7854108760cd255dca5b0cb22bf44f08d6f056220445348abb0a822c2a593c09d0a230a7428849ef95ca2b8c55d8a9514d2280440882b11ade356c6a88d5302f227bc1248932964b2b743b78adf0ac2263454a86fd0ff22c8e5178943160f150c58346fd95be1a9c3418639013e039c11981df0e7519d656f8adb15ae20a43588a5b12ae0e7432e88ad1156251c02081810532197c33286750ca6070c10286fb0df92c86019833a956f35446a98179049a092430443879da60e1c3758ebd1d72137c55b4b1f9aa2354c126824906012a6e0fa8a9a963b127c769441f883e104453e8337143315dc32e42a980ae0aa2263c885143113062638b5d09812c6e6f78e030c2a29fa537ca6f0cb910de502843695fb337456d8add19e207ec57e4b199c162bfa0b2cc8102ca31fa58bc7450f312c564a988a51285290656d803d14812c4e1bf825b07bd2c466b982ba961b3b6c4d48edc9617250c583c43d06692c1624f881e905f0d2c41785f715ad29f601e8a7c960326ac023c0470ec5276e6868a64866b0cd419b4295852a276a4ecc36b11610e6e1cd89d895ff38845344297853a0a5a1a1c22b0e550cd61a18334851b0a343b9496794fa259c19b4afd8b2212ea57dc06100e2132a57cc077114a254c4a14aa98e8a2aa44b643cb90d20f2a57bc45d0696251c21e8aaa87970f2c5554af5832a186a284c5091db92bce7078e2514c52bb625d8d3495d702543d34ae989761a5a573c37f15a70e9c2a94ad1814208da567cecf08fe3b7c2bc862084f3399473383fb04f12aee7648ae515c63adc26f8aba925f188423f4279925e09e2566ce21159729a47234229844e08a41ea486190c229a2564c47714f12b1e43c89d4958b0b7c1b583648fcf1f9c3fc4abb9ca6393455d455387be0f6c16f8552958735bc1584ac187be26ac42c4abf85ca0f5255ec03b06e20cea345cc5515ae2b64635887f0d152aee72e86d70e361abc47986e3157311947698ab79dc6162c42f40dd868e0f7c07680dc956b0b9416140dd81ba2bba076c5c901da0f7a559c98d10a92ac64d58300955f104c19b4aad902229a2555c33f16120cf2554c5c913551a46348858e8fc31b8c232850b8fc21b62284c5090a160852553c7610c852a8e7248e5907d639aa54dc27f03a51cb602780b90e59094e4158252952f2a5c5714a99843a289a54bca950f8115b62c28664806315b4106402b806200aa549c09d0a212a3e4a988a512952a365468af09513083c541c6bf123d1c3643c8a3b152a139213ec27d0c2a1c3253fc6ff0e1921b6436891894fb10bc19b4a7b8a222b6253bcd51049a354a53acae10f1d2076444881c94e70e54217878686af0e541ab47f78fee2bc2538ca9f15e11f3e04f87ce91f32b843c748778aaa2b720dfcae3152a21dc0df88f894df06041ce48119c0637bc30a881094db255c32e499f8dc6119453646a58d4a1afc3194979849a08520dfc1bf0c7d03d607c80f4919b23344cf48619c0637e470588608c7725e431d40f581ea0742536ced31d7a166e7718ecf0b36217a535cae3028e05243af872894032b8c43b8a00949f244c4b9894a944306b4527839c934b0d1c4d5498387de085248dc64f0cb915b6199856c90cf2b947648ecf13491a86350847e8b6f16dc2dd8aee8e3323244b9891a8cb3310c32c44d589aa1c6240fc4d510cd0e1e26a881e811b0e1c26a808c90c713541c3886290e7288462188728db3135436c470d870e1c3212ecc4314420972368c3870da1128e1c384a28573310c15c427d9886288413e468b98862884345468d9886288434642f7870e2884621898305ed180662186008d23310c5108690913b310c510889c8d13) (q (ReplayFast.packedGroup 6 0xac615886830ff10ac648282b087430e843fa47f78466018411d47f5871a221454c47e193f60cea3edcd5b0d311f5e69f89e085632424336425d84ba0ac23b8c77115ad1f4647183008eb706841be474d8cf2213a210c421155d1ce6180821505b60d92391c973151d15466a88d530aa21fda37ec8f30ddb3b245728ae31d6e137c3f0450b8dc6142a34ac8a910da083a25dc4bb0d291b86695889c8d933b2457284df13721b8c75b8ab88d8f255c52746c388ca3af47698ecf1dc63b7c114c58b04511ade58d87128d6b2634571469b9156229a0ebc1d716060752134c26914c919d64a48a648cb3388c534465585da0a52328c74503a91936217834082cb163c44e869b02ca1872323cb0107bd188651f883d112d185e18083408b772044565456585d62ac2262c301155511fe5ab88fa884f32040aa8c7e883b0ffc75e8acf0ff90d0e6408c7f06861faa114c4350af20ffc31082e908fe09ba014c0290ab22b72105c44515dd02be0578ae2831704a40bd40af8c8e2ca4262402995ca00a457080af031608a456f8adb072a22942b08add0bae2acc5718b0f083a2be4105848f1342109a218c8430ca5109e55a875a852f14fc2dd84310502185a057cae5015e268c5708adb005208a40c5848f131a2b745718b0f052d107622785d706a20e6c07c4297872a0adc54c821b0fe62ad457c820c815f08a456f8ae115ca00a40c58adb0bae2b742b08793015e2acc571820b961e082c10d891f01f2027c57c879f0e99082e22782b7069e0004176839b01f22be43a640f9863a03e43f940af8bde0e5409088af1152086c48f854b161e027c57c84cb0f3e083410e81950f4e08cc057825a834705140fb806a831708a40148ae515be2b6c56b89630d622b8441481a313460e54313865d0caa193c264865f0c66194c04f818b054606c43798ad908a6175c2a4864d0d861b2456e850f10a21a14105874302aa053c10a8b0f0c45068e56f8ad715c220a4358802912c608a457286270cba19540d1842715be00a456b8ae112c620a4358865d04522b6c2b08793052e1f2445488c5145d0a5e56f8ae515ba158456b89630c4e20a4358865d0caa068c329876f052e2b64229809d0aca0e5456c8add083a033c065888515322ad43144565961e04d2213c4270f9a1f2c508442795be2b5c4b1862710521ac432e83950ac2175c329842715ca0a5a213cad9130a0bb44528a2f117e19dc0d88793056e18cc0c5864d0d8e1b2437688510d0a079c0d3866c869f1e4c15b88a90fe9069e33081a70ca10a5e56f8ad712c6189c0d8879310521ac432e86550e4611a442282b7115221245178a2d147e28d4546424f92d6083a122c395125908a658a802883b30a5c56c41a395c62a5c0d188fa816f01fc05b41bf8f32037454a8ae281eb001439540dd8f32076407384e480532b7c56d80f515c2175c0df80dd005103e64428a9881bb10bc1ca803d089e0c1c19a88db1556150c2a08545068e0dac1a787930f2a0f544d58add013e0c043a2855f123e188c0c786b5051e08a407380dd036500a656d81bf007a03d457289a10ac200a44578a2f0a862c2a014cadf01ea2b8456d81bf007a1f2c122824f048a1854701802915ca2b7c07a8ae11342359473b81bf0f962a1c66e889f04ce299c6958d371a7e352c6f78e5315b615842a18a2f0ff22b7413486830fa22c3c3b78af70ca61f5c0c98d730e120aec370883b15e603e2127c335067620bc4ac834f15b600f43b7865312ce251c0c9824f0ff10f465938ad8849f1c1c34142459bde337444f826714ce34ac69b8adf15c235947018615005239dc56d81bf007a34fc72988290cb2252453288911ae60aec41d8e0f1c4a298c07c843b0669064e5498ad881f337bc66e889f04ce1adc5338d370d8209ec3658e030c2a1b3c368894914ca34cc6a38ec915ca2b6c775854101be15145718eb709be2b7457e855f0d2e269c6b782b1102229a47268e5d0dae1c6c35788f30dc611947698ee30b1610d41ff87fd08fe18842bc8edf1d9e3af43e98aa31636163c34d8245049e0f2a014c0f515ca268456d81bf007a158421380f915be03d4570859d15b606fc01e87cb0bae2bdc3298add05462c3c3118ac50052150455e833b134a0852014cdef19ba227c13386b714ce34ac69b86c115ca2b7c07a8ae11aca09ec3658e030c2a1b3c3e585d7037e16742cf80290cb2252453288911ae60aec41d8e0f1c4a298c3688d3f1a66351c07c8afd134e35bc158881114d239347298e5d0dae1c6c73b88f305fa1a5c56e854b02422b6c01e8ec91dd62b8c75b84df164a1194371810504fe3b4c1e58ee3049e162c34d84350b1e0ffc58d82e9154609bc3e989c508fd03e607a8ae513422b6c0df803d0ac2109c5708adf01ea167456d81bf007a175c57b80f90a820cec4b3834711560f5404f8683056d03e66f78cdd113e099c35b8a671a5634dc3608ae515be03d45708d6504f61b2c70186150d9e175c0df859d0b3e00a432c894914ca22446b982bb1076383c7128a630da234fc6998d471cee3b247298eeb15c63adc26f80f90fb6354c6ad8d6f056220445348e4d1cba1b5c38d86af11e61b8c2328ed31dc6162c21a83ff05d209bc23f86210af23b7c7678ebd0fa62a8c58d858f0d362bf434b40f995c62b6c57b8adf105620844d0859d150e) (ReplayFast.packedGroup 6 0xe82206c34508192666050808b01f1130e4cc84c2949f0d84061835c94970bb41ae49e185462782482c05304190e4e1c98904946b026c35245d986d61762516c44f072a1092515c18f042927ee3a281f093e701441064733853e224a308c0550c21176616f836685eb264417a451399021ccc63f44718bb211c2146c4f90a260a324b3cad90562259a4d6c5db05d626b227dc447078d0806100821489ef13ec27b8aee884b03142178424919b1f2c46649ef92e618924f5c345151127860ce8276938b20644dcc7d513b5064e56c8055053a064a1b1c9131295033605f80cd06c5173e2e78aee828b392475b8aa31cb21f4c73888f305c60512429cae50ba6214a0cbc45d0aaa2b940cb8292851b27c44f9828c9127173c238462f80ae015431746a58baa066c11944e18baa224a0cbcae500a601342e982eb032e138428a83330d4926ce6998681158526be29985b090331a4c40c86e083cb008c4d7418195b207940c0414395ca174c0cb413b95b2050c09d49b1817e03341af419395b2116c0c946c39ca62a8c38d87d305f61b0a4d7c0d10aa5269e026837109e5269656c80550bae076404e879f0c51261622784249307356c15d46b58a86150435a8a2e8c8f07cc323496b8ada0aa24b3c15504291a5656b89630d292596224896c92b323cc3098e6e9013006c00c801d1011252671286d0924b07cc39d491b918a28ba484ca5715ad241618b8ab48d2b1a5412f490386162c82174ce030c2a2c62137c2e904dd0b161628e6a91f70a044c148bf9a7e0972326c03d0c9922de73582fa90af02f442b48a7907e383a44ece6d05f501e610f8078912f0a044d848818eea080c10748778c52215a411c2e310451bf635786fc909f175c4b2481190ee2042424c5d7043a2bd217ac87112310afe15f82f4905f23b431c482385f61bb21cdc5d707351cae640872b18fd193e56b89630c9e1dc226dc4db09a616a22d5cb5f0b55205612a85909027389439045679902159c63f48118082156456e47179d7e3b3c772858b086a0ba4137892f0af23b7c77084411d6e1c5a3fec38304b60f6a3f9ce5f1cdd0da610f829d06d10cbe1c7832f041909ce21d8812832f004c007819684e3004c00a8272825b228409689248257049c0958270831704940c546c5824e04ac41142f18d8a0bc213dc27b05e11b2e36286ca87ff09ec36542e987fe0ba215fc3ff057d1b4653186d08efb298c726472194c6392a156c2ad14cd099e1338a66857735d415d46e19a1e2992352c973135d1a5648d8ad68cd711744b9890306c1196e0a488b68c2f0fa42ed837f089e025417583e08c1b049c40a45b7824a1df22c7c01f0c190a161418284892f123c24b447589062a6214bc5ef052d00ae05c802a87e30fc457141ad835a2b5a1fac3f515c90b7616382dc871311d41c444f18e422b620c1c0e703050a9e02b82a68983015c56a866a854b015c15240d980e203620a2c465103d00de01b814503ee012403544218dc2163a206c4c90d290e86357886281f31304571404195be2b745878ae50742268c5708041162a03e401482b70f922a0c27881250819012e56c81450095107e01e842f0c2d03d66408c7f01ea1faa1d0c02915ca2b8402083a1083e1f2456f441f80522b9457080410f2a0e8456e8b0f162a03e420f8b15017a1c8c56c441f95be10363be8a83013e2b6422b8aa887431e4c3ca8694826b2b5c4b187710c9e197a07cc04115c22b94014856115ba2c3c56d88a515be2acc5718b1515ae258c41486b10ee2189c32d864f01f2123c4d184c90cbe086c3e28a83013e2b643b78a9908ae1fcc09b813502aa033c314840d07420b0a07cc82915662b8c3c98b1510da1a5432f821b0f8a2a0c04f8ad901f21dbc22b89b30c4604dc15883a1110a055454c8215041a0b0e16d82c283030d6c144404195b62b940c0898d15c615043fe8041007a0cd44ac842f128501063fe8add0a96157c5878adb03022b944d08adf131a2b8c2478ae100522b5c0208a5a881b0adc31186a502af0ac410a404195ae20a43588541060e14241a5836d14aa255c3b8841f129601044b9833508422b64206813914be055c2db47fd8302287a3fac3a10fa30c4c5254511843a087c44041a7913a163a0c0cadf15b6060401e81a7085e0cd41838aab0696150c56e8b0f15c200a42b08a2f0ff22a0c3418ad9013e14420d3cadb030200f43e881a715bd1f8645382b68fa3158459141a795b62b7458788af15ee069c56c829d0325069e570802915061fe20c0cadf15c215840d38adb15ca1e4c3fa8ae303020c1c517854315ae2b7458780290d6220a452a850906961f84095881d15b60c1c56b88290d6214244ab86c70cba1ff456c804104560a7421087d08ffb2b6c56b88290d6214241b5865d14c2010410b822313d60c023facadf0ac22b840d38a2f15ca00a4453854303020c1c56b8add161e2b6c358882914aa14241a587e190521e5415b865f15061dbc311860785620c02284c7e115ad069e56f81a7030113162848eda85632b640a78a58834f2b5c57088290d622b74587802915b624e4455839d060e0adc541868315b2027c22b829d0c4604d409b8413029e13120c0cad715c200a452d831115be22b44558ad712ae2b6c2b087710c4e01040c082990cca181c1588793056e1a0c4828909034d))) (q (q (ReplayFast.packedGroup 6 0x397c36b89bd0df91b667238e5f0dae1abc37189f30db1017e02f87a6964f391c53a4b2587d639aa2d5c5ab0b5d02be571821509de02ba591cad90bae027414e8549026e2a6c10a4b21829e02d258ccadb0f092c2e0ce89e496031f2c414876e9513176c14a4a65871629920f8c29d00aa07c2018cad706b600c410a4a838d4606b22e7c57706f917262e485ce9503175c2a9498995b605f40f981d68e5705340a488470e562b624b4c9890636234c2498491018a168c00f8abb10810ab61568d0304ce227c66e8cdb1666341214dcad7087625a214cc577053100fe56b803f053528b657188ed09ca2a5456f47158ff21c52515ca2b15b928861838a2c92cf1c944b3425d8d120972363c8c90d8d27a65108ad68d131a2454445098d1214224d7c125056d26b64f48adc827704ec56c41e183c22b7244bc991116121b62ac89ac8e2f0c244d746b58a661ad221fc43f112d06ae38b81aa8b53232c4364199891a08740cc449b893616a203cc39100f109ae140826a9497117452547e5863a1f9218fc31f00a118865408620919f233c541412d824e04b2095c8e9025510162028e64959310a43aa420b84162c4a52ac79515be0adc32f86a30661289e00e801904011c563ca82b70f26097c38a493f854608ca49ec8eb0f8924a63bf884b0f81245e23a8ae2801325d452980088f3b29443ce474b8502245a379c3a707b9178e2f18ac888371bd40d641ff95c222b445581ff0cbe2b7a0ffcae10ff222ac4568ae115ae2c0456d841b127224fc2118419115e2b7456f88290f8a1a8c0ff8653073a027c3a586f315b201543148623026e0b2c52a474b843a289c3a58ae301ce24f44944b0795c6263c542877a90473adc411492995be197c494863896072b843c74b0195c21e3a57cc30115ed208e729871b04b2208a054c1ed005a02a257bc365161e0d9a3ddc8af135d1d3623d87ba8b372b8c75b859a854b1a143a682a485ab019c02e823480c701c40318234815f0b540574af585b20ed2202ce6707f610122cdcebd0b351af656c8527042e1af430f459b95ca3b2426f859a95e70b2c1da4971863625c2575c04d074925c62aa897095ab2b6422b805511c52b3e29981748e4723243914a2b899a07b40268a2a805b07b4016827695970fa41dc4a3d947a00f456d4ac78ab20154557898a957711742278624808f01a402383bc8fd32b7c3e58adf0ec2209c3f4407980fe01e2549cad908b604da170cae50e920b844c34a759cbe1b5c35786e30d3a09bc350858b13e73b8c769846511e626f61f58e6e933b0e0416583ba8023005c00883330bae0f5228ac45d0a2a2c3c1b249298a6a2a1452f413d827a0df432b8083087a0ed2229c45d08a62512490c92112522bc24bcc37112f122c6437891890972b5c4ae87c2803f007c56d8a748a132a2456142938dc61b0a0dbc7cb036d04ee14e813a83cb020c1da401f803e2b7a0cbc5f70a1106061b582df0a2a251421e88b082270f9416f884a817f26f41d340a580ce2a4a018c0810235007e56e801f11d223ac57082b6803f007c2fd803080731d4413940319282289200fc555032e044c018845d003e25cc56c80551362029457087cb003e00e42c7847515c5029605280be81a318b44f940bf95b20a740c04099831e27ea01cc59f032e007c572897315b2015422e855502860344149401f88ba065c089859d0b1a167c2f685f3003e1554184803d0a66117457080bf03ca269c141882711ce22ec534874503f20fbc2a9401f95b200c42ce858d0b3e007c04c80390c5a02da068c0990c5902fe06880bf109507962aa8ae10f96194c11482a303ca078410a84dd95f62baa0f0c1f3158d065e0898ae10b3a16342fd8b6115ae065c47488eb056d065e16c8ae10f9620a424482a315ba26744af895105ae0c245718a23142e289454288390c7e25040f0845d032e2b6402a84dd003e121a4ceca251285065e3a98479032d044e089843d0b3a15f42f68add0aaa0c2455d811315ba10f4018859d0afa17b42f9899d076a01a41de807f007207f410680530aaa133255dcad712ae25741de8aab134e0dbc36d499d86122672089cabb11d22b8447582b68223044408981d2958f063c0f64abb8bf6250c51246db95ba1b6c1d3427181b21e9a04cc09904e128661da83370106286205bc0a5005e02dc10640d780d2035a018cb61059600c2433c2a30e9d00c600b8011002a00c22c7ca8510cd090e2c7824304962bba36dc18f0db5219e46f890084532b742aa89e883573b2475f8ecf10ce3b94114419f833e06ac10b446188c2194a55cc5d711b12ac62b0827506ba2abe5a5835e84d710fc1354aa985960efc55a4a9b80de017c1ed49df9226277a0b3c167076d2a4e0388167152527163478add19e233e44e248b3914a22ca00fc01f0032024c1d383da95332b5c358895707392a4e0388067076d26ae17589aa951b2b1c571411795b62b5c01e81170f212a26160868f19f2276c3eb4a6995362b6a533cee310bf162c42f4a658856215a531c7c90c65275e76489d71d95025e56c80971551075e0eb8ada8207040c08381d08413027c09b42019a06341456e82090401186e0c7861a8e7f0dfc39f4a61874e24c24f4c1f7009a13324aacadb074e1d444f4426b8a7e09aa416c9551059295e2ea85ac94ab0b0c4b343a18da6) (ReplayFast.packedGroup 6 0x7fc56c85a70b2616943e688af0252086c47589f1013e1afc265821d15c22b7c20d8ba910520fa43a9865315ba1d9442287070c5608344a38b57143e284c2e3864b00a62b6c47b8aaa93e323ac3e687c515bd23de311830088071564148408580d202141da41ff8b4e167c5818adb0b4a22bc0ff85a50b4e2b743f2840285cf2b94173898688071d943ab41ff915e07fc2148984848327c412043fd88060ff44b6485380aa114241ac8f710a5149641a8524963301e428b4125824e049458c48659c0621925d4c7cd05462b84414848882cf16842c08166974f380c30a86ce90cb20fc4324ba5803a0b7c5874a6790d213ca432ce0f10c90f162328a6684eb0f141fa40c38ac209d4266835d15ba0d8406187448b373b24371859a8ae301a45d1857104712e8e038806707750a46227829086330b9418c835c97430c1c5394b9d8b5e2d842d643998eae0e62492c9f702f2000c55f40a395b6028c492468d9a561a325b1cb1511aa234415b44e189c22afe2eb8abe9127157c4494ac1812a018411c4abf87062b4a4d9c4e115b9009e5b18ada804b009c012499380221d5a1d6c88d13cd032656e8ae50bf20eb4064802c8faf263c0db46cd8a821e3c56d42db8d9a380c707405180a231ac12a867515fa1f5a028c05118da095433a8afd0fad01460288c57058219d457e87d6844b08341998abe80a32b0413489b314ee35945618d2b15b609a457e8d33044a1f3459b8adf15ba0b0462a829d15c22e740f680510e8a1d5c16d8001056e264c34c88d8958309a43eb401188b6027417280108b230b042c844ed958213b25cfc19b16f52e7610e821f077d0426084813e97371f3432949f58bde17d457744af80aa115c53d44a9895212bc0eb491595ba066c48a411192622b6c4fa875102221fb2595c25f102127d6011801d14c121d6571887513ea2dc24d9cd3f1a5635944d947ed95b601a41da8745021a074a3c6c8c90f19013e56e804f16560a7404e87ec91030f5417688808d0333e44ed42259a7e08943404b9996223592340cd510d012dc65b88ae28faf1f5c5618d64972f169478a4b8d84b624c24fcc5fb06ad235e1838786804300840118b8c8e67235c1ca894289ef17d439943c595de0f144fc84f715c929b67298e3f1c8e397c4de82e304b20bec23286e70d85221e5368ad68c6f18dc571466f8bf61d5c1ab466395ca198c5cb866e82872b942ac814290d7221c43589e6972b2dbc4a388e112252e4e4528b6e815328ec054406180c201c41ed4025804a0d721eec44907c60f725c8c5170e2d1bce1bf86f2971f113c2ec4b8d889e1fc25c5c2cb0f552e264ab8b878d621bba1ecc3a707b2270a4c5c8af13152e1629384008607085416883029707095c4ab88ad04be251a5c0c4f10ffd2dfe4528ab2851b0a3456c4b75941e2b4a5b3c81915b61e3a51ec4f90c3e027c49f49d595c626343b9821710ea27523b2c2e50ec913860c781f303d902a651e854316e900b60cd802d09c21a9403080a896c700ec0fb81d2924f380c41f8e0f0d9a219425187211cba1b5c35786e31cde23cc2328ed31dc6162c21a82bf125e15e476f8ecf1d7a1f4c7358b671cb107461f889270c7e150c0e8440190522d8a003ce651cce1004003892096f72b742ac827696eb290c5ba4b798baa126a163cadf0f9615aa161c2c705852cf610784d916792dde2e884f58abe13d25a3c36b168d2dd62a18a3d066d2dce02b856104ed2dc631f8b7d0c892d9e6fb8b6696df25145c88942968b25745a24b6d92e61a643c54b6b860220ca552cd2b117d2a2e3c987950f1508ce119823b00c21d12031cadd03da018c3a2404789d6011a09ec577027920ce1688aaa8c772a944228a530c75155e5718a95140227042ab471d95c61c7438f883315161f025b4caf115161dea44cc56111312d9e1748e4680b7016c1da4af985ae17a2573c44f15cd1fc61838af881eb27dc07a460993ee18240bc441b95ae106c3f84b65874e059a20dcad7105223ac3518a63083618925b1c6ab0359281e35582168f0b2b6c3c2404995b20124503488f8792223a0aec15d01020452575c43b007a1cf24f4c1fd145514ae29585550a45028e051808b03d917de19f843d0bed173e2e789e88f4715dc3d181d08bef0cec2bb85f70cad206656e81f715d50e4e16b85e6859f0b3c1c946998d46156a164c91302f5097616482c2840321cc6958697058220643eb8adf0d32097453b8179000a08025aec2d905ae18fa2a6c4850a992d6e2b084f296b314cc1848a0e96af2b843c74acb81022b2a5a9c2d712f12d460ca89e4969f02542654b4d9a7e351a4d1ca7713452d26570859f0b4a2b7438b878f15b5192e16c82d715c61ebc3254a679da61b9c5334b4785a20cf22cdced30b352d1626c8944961f0e0c1d383e0956b22141068333059a2ad24d1c179000627dc10a45a9934616a20f6cadd03da2c3c0f74b4395c21e3a5a0c9a3115628ba087c7cd0f960e62075c0b101d6043c57740a98152064410a454d8a66153259ec5f1112d1536184854c9677020c1304b398c5a16c20edc1f302fa076a59ac38504192cce299803d0c1d2cc6640896718fd262e22d82eb13152cbe76489d11d952cb62b089ac96572b7414e804f0c45295e2df847314ad2ca604f823693e71e3c38b8ada8b8f10a42e346fd9d6e)) (q (ReplayFast.packedGroup 6 0x1b5473786af11e60f12530c2d706810aae38982ab1ce20bec17183c4948f359456e8adb03f609a45768b4d11450ede1de8931076e2b5c041843d10521972036cadb0a5a262202fc06d00bd28d64148a82882b22bc22e84151281289e2ac8adc938f22bc21e840f128526ae0fb804d00d522f64e38386909320a45c34203841e17c444682028a5711ec295450b8602142c43440d795c616fc21480d68e7f2e1456b46199bf21652273c8490e7d0aae30c850283ab23d445e82aa811f2b942718b5f09cd022e047808b03a91ede2fd89408c732b5c33f86390f6e06b24acce53154520962e989aa8da317343684431904a10c240bc81515d11c8639085cd9c06382a025cad908ae012a285c0950b9a092c11c4505848e141440b408d8d5e02342858e5312b2119219dc36b05a60cea1b3c36d08920d9a370c9c915590b0616086e119e2164250fc28311ce150c0df48a39a56228c69f8ae892f7239c41740d381a625ec27149f18a6a2a142d740fd81fa01aa4f4c5df0baa19b24ebc5cb0ba221a21f2c3e515b9272e17e87d3070d180656c8c6b10fe18021c3c49f070e207a4e2c44f003a0b7c37943e587d20f944f449af92de253c4a543a189460e82472cad9053a23924c5c307171d25c621d8b6a87e707dc0f98ae687db1d141f683f312d9240626c864a8c23184431748ef90e62242465ceb71c7e204c53f86d50a061abc72f89bd0fa623cc582485994fe0512261c9fd0986216239ac73515c9095612a86e119e220523f7c86b10e61b0444887ee89c3138456e42b98f9e0ae2390ce270e411df6713877c8da3389c368483f9c4a1df216dc83f05b522fe41f8e10907720ec16d42bb9aba0aea451cd5d15850ab61568d36911f0ab469c400b855a002a133c2671a6d21ce1338d3890d7099c005469390e634d2160c2c10d251a3e160868e84ab095434940b990d6083a027c0b9009d00b60168adc8d131a245524015802a2aa2051c0a315b914ae184852a90a70efc55a47bd8d1222fa268c4d115b91e8e4298adc82530c1c09444fd89fa2822257c4af15b113de2af84f68bcb0dfc2f2463181ce1e8a200c40115ad12d654884b489f31e3c570413380ae0a8c09984f882630a8c04f81310c6114962928ad68b53228c2d44127824e26ba17ac8cb05e91c1e4b985f1129509ee6b282c10d1e099c4e2870704f62c4444787bc91af17c44f748979142237444b483191ae35944188cf1055920c6383883091af09a43c7489b8e8a1332447ccf115ba2b646368847148d219657087d70f1d0f4e4a783d28faf33c415682690e0e359413d87d71621215e452888e85230c1c148483184f61f5c58847ef962209ea3ebcd3911211f3e12a868e8f7b34e469a85fe8ecb121441847099aca0ffc3848cf105591cd60cd82628c1329dc51387bd0c111c2600586c11a5634da383c00b1a721b020edc54103b50e061c087648dff25cc3c546c395b2024c54d8136806b00d410a46978b4a28d43a4430d86260c3233ac19503dd19be4b681d68cb3320439a8c7e861b10ac186803d0659192e4ae8b6e89eb2b6422b864a88c7020c4e540d795c60b5c1c580d685430a8423184f48c972b6402a80968bfb0f942fe46198e26226a2f2c42b11ad008e0118ba483b32b6402a81d88b4f2b8c00d817d01f203645684357891e26841ab459395c21e522c3c38314c1069e729825881eb27fc0d387ef01e9140e71f8713164913f600f8502827313f4572404595b225c402a81d905ca18a201ac035008a04e2007c017001e004c28b866e83ff196470186fe82cb21843254129885e215a017c1290b4a00bc3158adc82532b6c47c402f8b3e169401787bb15b900be30c8ae315be1f342c7812915ae22bc0b28993005e2b720b2c61915c6137c75b81ff1cee380c0948c5705821a3c133800b1a5634dc3608d65114a37bc1ff86150d9e2b8456f8b0300a219d44488b1110ca1b44556877d0f9a163c7298e5d0dae1abc38d88f308ca1b9c2c3859f15ae106c66e8eeb043a087c69f85a70b2616946358add19e22bf40fd869702ca22bc3b24165841a014c2f2853b0ff223ac0b2875109961f3c1394165899a157c2ac81651d92192a2f2c12915ae22bc3e681ff15c222946958d3f18ae0b0456f8b0315fa1a5c30c8ae309be3adc73b8e030d1e099c0058d370d8235946f783ff0c2a1b3c028867511222c4443286d1155a1df42c78e531cba1b5c357871b11e61194373803d1dd6263c54287f9142623ac3eb81750bca2c7c5ae89ff13ae192e58d86c28c3304a456b88af114a2baa221c29f1125106e221828111dd04a656e8ae10ff21f340ff8adf115e169420d85870e1223ac3e28129105222bc0298b570ca6287c5098adb005e1f8c56c80fb01e21d4c38388451706251c315864b0c311c262d385a50eca1d5a20dcc5505821a3c133800b1a5634dc36081ff15be27144488b9905e222bc3e685a515c22b745d38b5700a2219436888a5155a1df420d805517522b6c31187f911d61f1404f81fb144a3bac3518cdd19e220a46b2821d043e34fc3848c6d1cee169c22d898b07d618ac3b28a93158a3b2436a820d12ce2cc40198a99073a108421e8b1b0e7a2b8c75b8a8509be240453648f795ba01542ac89148e13106c3e68ae111ee2b7c41488eb0f8a1c24329441b883623de57087f88837) (ReplayFast.packedGroup 6 0x7dc0f989c314ee272416d84a30ea20b1c1dd82d90f2605642df8eb715c614d477583eb00ae1a8c3ee85370ff20adc33884e5147637bc6fb88bf0e421b545568e471cbe26f417180a115ca0eb409581a71e2a0bec36440b382060df419080950bae02d411c80e90fc61d5a051c083035e19741be895102d61bdc0d0844b03510286151819b16f501ce175845b158d01ae16381af054620a402b878f09720e940f78ae50ac2067403585bf15c6263403980830662039c39d810d06fa05ac37b81a10272079c1524073858e0ca4035807300ae0a8c25c8ae5074a15842df8ae316fe16e42de878f02b220a41d480a10a861ad45a088af0ff2295455586a301ce157c43480b30e7502861d4805705460e940e283a700760cd2039c057054612e457285bf15c626342dc85bd0a6a0e943c7815910520eec16c80730a862c2406f854709ca03743ee80b30abe2bbc224811d020e0282039c057054612e457285bf15c6263429a83bb05b2196c2dc85bd074a1e3c0ac81af1052071405186ab0fba19c40e78773000605ac4e1824d0abe152c05f803d14d2074c5778869020e01ca05fc6570f5e200c42288050cf61302051c535020600ec4bd40a186460df2039c449047d01ae151805703de06741d2856109722b94194878f02b20b1c41480a1131a057c035808300ae0a8c25c8ae5074a15845bf882907d20f9c1d580730a8a1ad44578aab0abe0c0443480b3014501ce1d5808300ae0a8c25c8ae5074a15845bf898d03de06740d78829017e071408683a70cba0df4001803b008625440d08139105e22bc0f381c908bd01ae1de81e905b20b5c168806b01062b944c6882904462b2c02e837d02d61dcc2eb83f5099501ae039854316120c9c5b881830106000c035877302021d6a0c1c623042901ce0418057054612e40f78829038a085401d8737004e20bc0398183021a02cc5428187030a175c1438499050a125c08285b282bf015c15184b915ca0ca416381590f1e07bc050898d08c60ee457983b505b2057c35587dd0fbe19c43b981c50745057e16c8057054612e4572898d074a1e3c0ac8829031215142a18b0901be0c9c5b8855f04b602cc0518b65000626ac3b9815f0eb5062602b82a309720e942b081ef0f1e056441480bf0166143c0ce878f01ce06ec4768737043606220ddcae5131a1e4c3c7820f0ff22d0435a81ba8a1f26040e28b650e6e01cc0c18187030a175c143860b0932125c2d985ad020a048430185110eae01dc142445f8ffe28ba1d1c00316c9071615180570c4502860d7882915c6150416b8463076e020c05f810d0cba0df44a8816b0dee068456c82a90ce6143c3a1815512aa0e9c0e280a101f10ca616380570a2a1d440a785350b7e117c3ee826505b20ca41d1445f82b214d43a881f303ee14cc0d788290662039c3cd845f0207270c12681028a2b0a8c02b845088bf109c32e837d12a205ac37b81a11452112e15480050ce61d1428780650e85109e086893487b307cc0fb8ad908962c8a1d1cae5142e18da081c09310520cc41be80e70f36040c04a80b481271bdc590809315b1053e3a882c7035e20a41dc83bd04e6020c168865d06fa1d144a8816b0dee06840a787430e8e19e40ac82a8816706bc059827f0cba0df44a8816b0dee06843a182a90cf21d1a191c16b145102fe01380be858f0c8c16382a31052015c1d181590f2617c41ec8793105212e43a8842705b2098435187f90a6e279c483878b144e0a421eccae5131a0f643a8842705b2098435187f912320ada1eccae5131a0e940f78561033a0fd41d786a30c66243c4888660875f26343fc82b7145e26d448c43a380ae19f2191c82906461d4421382d715c6117c29a82d9058e015c130856b0d461d640ac85f1041e0ca457287750ff22462194c2a3075d0c8e151805708a104fe4ae82a300ae020c1e086ef01e2040437b813e858f015c0ac83a30cfa1e3c3c9882904c2020c351820f0ff214dc19482c703ee07cc4e187510bae025426542c789be394c1f58e3f0fae35941348cf1111e34ac4488b111aa634cc5a689c905b6128c369882904c2020c2318eb71dd60a8c25c83a511fa3b242b0819d0d6a2dfc5178def1bee22fc3908e5d1cde0b8c37182c701ce06ec39b84270c460e9a163cec909be0b1c78a885f1dc63b4c5568322865320a413080830546015c57284b90ba607dc0f98751138602542654189874e00cc0c4820c825704ac2ba82ed07b10c8e23281a705f506ee47689b706520c8c23682ed03762bdc28a844f128119f63c7882915c6150416b84270ea223f42b9cae305ae118c041867d01ce03e439b80a1074d0e8e41482a30746299c5b08261010629e40fb81f303ea1d444e18b6502ce15cc2de85b91552077c3fb4aa98546015c184889310d213ca53cc0570546299c28c83a494cf015c15183a3105209840418a6700ae0a8c3a8845094cf0ee42de85b914f207d42aa8717061217cc5334a7980ae11421d1cae308f620a41d1445f96760ee2225c45f089613aa231c2d70b7e0ed21d1cae30a820b5c2df85c108c60ed2163c67d058e020c1d1442790520edc13285350cfd080663682551a5634cc6a38adf15b208043ed8427156d238e4698a78806b238c01a4aa58c2a204a24ec49d10bd2a6e6a388a294db3b2c41f8e5d07d629b2541ce5d14db))))) (q (q (q (ReplayFast.packedGroup 6 0x53e73284091ccd052e6fb80ea827f2b8c2e081b5118104e65768a9a825705b40b48640808f0db40234123950a23fa088c8cf081904264ee84a310262a0a083cae50bb61cd2082c62315ce15d42f441038336156413b410195b202743118049164503fe24082ce81f711942cd40eb917e1c82074c6e3093901ae0358adb11f1038669f8d4713060aec30480bf9a562ba2049ce3f0db101ae04988a500d602fc3858701051603a205fc06b12ae2b64229805701be0564154867b10a220a40708205017d03864ab894b11a2235415b40bf8d0a0f440d88a9881270e0c0358957012602fc37b870b0e02189c14587f9085e255c4a240bf905201ac35880570546024c05f888702a6255c06f82a90ce614f414c878e812701ac049870b0e020a2c07487f881270384049830700d6062c52d88d1056d024e035895715b2114c151805701d6024c211880081272b644ab80df0d6220a43c388f9110e056404940eb80d6062c52d88d1056d03a64ab894b11a20ada070c06b12ae037c02b815b055219cc29e80e105322d5a070cad908b6255c1e8877081bf05ac0b4884880fb00f42bb888680d70e0c035842900f9022e0a5840080fb01f40f9806b087a0a8c41480570876022c45580df0dee0e7435182b681bf22bc4148ad908b62b1447287f912ce1a8c1ce408b80d610e4219807d0ea207d40fc843d0546015c5b7894508ba1c2c2e483df0d860b7c3a2408596de251422e8ad280fb01ac21e82a31052015c042808b114a0e9425c856115ca1e4c5bf8ae300fa102c207842b0822104c06f82a300ae05641e4894b0e16200206fc5bf0546015c4008a5f14221bdc240875701be195a03ec0850116015c15183a5114a01ac21e807d01fe0484459870b15b211745b782a300ae188c4728b23109e05442a5825a80fb20a421e8057054622cc38584b915ca0e942b088a516de117415180570c46175c59183d108de01f451788c50cad037e2bb8648817f03ec08440a395ca1e74517866108da28fc0e5408b80ae0a8c228408580d610f40fd82a300ae10a42198b3f087210ec05f808b074a021402b82a30116146c1d240859dd61e3c66e80850a963c5402b82a309722b9426f8ec9074a048473b8cf10c4618740518eb71a7e38fc7018def001631543478cf913b6223c360859115da17fc36586150d9e128c6a3898313ba204c53a8e47155a27246b240a38a8216fc05140a191e6069c4e5408b99e2002c0fd806b087631543478cf913b6223c36084291cee10e459f84331bde10f471f82a300ae022c151805708a1022e77583a5097207bc3c78cdd0b222bb42ff86cb1c0618542a5855f0d9e128c042808b0546015c31180a081173c5430a8e031bde38fc30e8d2b0976260c4ee88130dfa391c55687db1a7e2ba2042c829010a056c455808b0cba1a8c15b40bf80d610ec59f8429087a0a8c02b8ae30a820e940f785bf1332028e151882900ae175c05188af141e2d941d38083076e0e742bb86f702ea0c041a582b081472dbc4a2845d0e162dd456c8351157102862df85410bae129452f8475043e08bc1df8885141e240c1d3834706960f82045c1690f1e0226153856d053102164a1879302b20f2203ec0570dee2b64229815511c901ae042808b03be158403e875103e607dc03581690aee0a8c414808715c6022429a80a11052088c29a81df0ac21d440fc816902a60a8c02b85d7012a08d4126856b04c206943af86a30dbe085c29b8913017228bc1ec83db0a8618c4385812301d611144a240a18e8a270c00280830cfe1db410e821f0ab22b945bf80a0811302143a8808b03be0a8c1dc83bd05a202243a240a1877e2d1a045c2a300ae09dc04289e10ea207cc0fb806b02d220a4043808b0a6a02843a289c3000a020c33f87fb032a02fc02c80a2817f175c3d3821f01470c041df84f2814314d4151805704ee088c571816902a6066c5728773131a1f0415386730a7a0a643d48aa6811702143a8808700d605a415183b9077a0b6416887450446029402e8ae310fa175c5728773131a2dc42658a0d07e901f6042807d05a21d1411182d90ea2021c571806b02d2022c572877315c6263450b8b708117015c050407d810a1d4403583bd077609942aa882906621e94073842702d20a8c02b807d04ed02262eb82d480fb14d433f85330bae065404485d7012a093403e87a706ee15ec2c0852281131d1400283230ff6173c187831506ee1d5c04d8238810f0b5c2df83bc810b01ac0b481530546015c05184b9074a07bc04280a300d605a40a982a300ae12e41d28ae50ac226843c780b3053219942c282a6810b2b942b0808516fe1e3c14c86650b0a0a9a042c56115ca15dc4148ae30a820b5c2df84630f2e0ef4034808307ce1e3c3cc808b022215cc4bd81cd017e123c26489fd043603840428089010e0bfc302850d14be10dc08281210c06068418385ce817f2b8c05982990e7a199c45786b3145e077448e40b39172246a051c2a300ae1142049c96b053101ae19482c7054620a403581f3029e16fc57181590126020c09f833101ce028c040810d00fe1d1449180b3091e263431540b392e222bc1df8a2f032a2dca049c06b029e1d440f981f7058e0a8c414805713860eec4ce824d012602cc71f83290f1e1f5c6b2806b029e34ac67882ad04d222445888d33169a) (q (ReplayFast.packedGroup 6 0xa7430d8629102a359462a8023166239dc0d080e102721f5c21082a91ca62e9c4538eb907410aa64548ab30ac2015c26681f3135a175c1c1895d0406021614380848117175c56c8193013a116c14e861b026e008c045805f12662752152c829140e297214cc06b1052194a143c5d707e613320e7c0750949072656d85bf0716073c4c481c8828302440a0428583fe391a132cadb0f0a1d841594251924209420e7c8c5039d080e4c68202849b228446e88b08407056410140d180f203420a3c14702921dea102c24b0f4d04e669f813883cb1a4c3ea8aec81c31f3c477801303f62b6c66d869301c1025e16c8b70811311d404b820c80eb1f34329404389d625b42e585ae800b185400283071c0605640f28f151bde2b94035882900ae01d45cd85fb0846105c2f785f51aca194c3c787d70f261f2432f8adb19ba09a404486cf12261f8c44f887311222c444ee8949008608144ab825f05ea2e244a586f903b9081657284df1bde380c44f887311222c444ee81fb12263bac1c58615060e33c469f8ec9105238fc40985d707d62b1436a8205000210a41c583070d9a16fc16b8aeb049a286449b86c4840b3adc13286151bde380c44f887311222c444ee8e3f10262b9426f81fb0992244c7758429060e33c469f8ec90be20eb405c82d913462aac102837106da0dbc6a389c9155a391c72f82ab163627fc1428561075e1ad41fa8a7d033a27943454285899a1b6c27585e684cb394c1f98e5d099a39bc2b082e30d6a1b8c5078b7510be092430d8ee318d63b4c40a846515da0bec6a386e1034d01d6002842903ca0e2c30a83071c0633c400581591a7e3c546f78ae500d620a402b87930f1e2b6c66e826903f6227c43988910d821b2c36785d709ee113c1f5898508de2b146b286531a562c443e687c90cbe277449684a5122600044a48ae31d6e139c56c8c6b102a291c5748aad107e1b5403a8ae509be16f42dc8ec9075a0bd405c82d91c7e268c5558e4713fe0db41b78e5f163613ac3b482ab08a23baa03ace5307e6397426685610aaa1ad4775807516ea208c115825f07622074484424d87160c1c3668475027a035410381ca808710a44148ae300861cf411fc6b100f908166958d32811305a404441e580d61f2c414848883ab1e4c0bd415f8e5a2c62084c7cb0b1d031e4f88642800b00142aa830900ae13cc1b7836d0bae0e0c03588290ca6031c3e687cb0f1e147456d85b90b7a1da410240c78aaa2b94035882900ae1e4c32982610f9a1f240ac8a23143a0adc13b878b111a067422e89730cc2121c56c85df00be296204cc099042902860438b53074d001603587931052001432987c902b20b22034cb8312ae1be438188490d06054c4ef40178706005c2408014800b001472983eb1c7e18547018eeb1cee37bc7648ae50f1e2b6c66e81fb113e01a414e8b0118d63c5412a8cf10fae23bc40a86cf0026128c4ee86d31026291c72e8aad1cde0282034c06b105201a43e4865280d301ac57280050f1e337444f8e5307d638fc30a8e031dd639dc6f78ec9105201a45718eb709be09a46b286530fae23bc3e586cf16223c54084401395da02fa006c3bf001a004c1998add115e087c04d83070f4e250457d845d07aa15241a88353113501a6035879312262b94002878f19ba227c56d8e5307d638fc30a8e031dd639dc6f78ec91052015c0348d650ca61f2c67882690fae3c5447786cf1622128c4ee86d31026397473788f3018e1c3c22d894509c210f45a940c785fa0e1c63587d3102a07940d340698a82175c1c1882915b2116c55c81b90ea2194c3e6861b074a0d445ba400580d62b94414878f15b6001457180690f92194a034cae5131a1e4c03489730f160562034c5d7105201ac3c9826100ae2b6404e845b1526008c32987cd02b20adc30d805f0f16223410a890b165a1ed2002c82900d61e4c1308475000a20a41c8832b077e08643aa843d0bd60932002c06b105200143e48652800b001416b85bf0f26244c5b7843d16a601a4043898d1226015c0ea8159056e11744b98623075a2b6410a89bb018e2ac45a040058f2600144b9823f0f160562002c06b105200143e48652800b0b5c2df879300ae244c5b7843d16a601a4043815f091e0012130c29d0ede2b643e481590dfd093632f8652847f1f2434c41d58f160562002c159056e130431183ad0ce608542b1800503a908e603588290f96194a11ac31b0bf61d32119cae312ba080c0a986690dde1f6435587c0840b0c2431185330bae15542288b7503d225920f3c1e714e107a62f9847080d701ac40641e5948e2ab20eecad916a226920e7c8c308520b5c0f2865c839b08340ca823303dd072e56c862909ea08320e4c2d70852118c0c483070166230c04183010c9a19720e2c31b0b6106ee57f877c836b111c27541b18ee61f040d7cb710a6a2bd20d4c4eb14bd06964ae88a50e0d00d656c85611132293c1b0818f00690686452864a8317259c10440d588520b5c0c4808712c21d8c555404388522b8c5aa808708c6062416b854101ae2b2455580430b2e162444280d500b2169c10a40bf9a7e351c05f82ba827b0e2c21482d70b7e2bac09e873c83130b5c2df8068830f2ab404941858bae16d20c1c429060e21da0afcae30a8216fc16b897900d2130a0aac43b00fe118a0a8c8a71549) (ReplayFast.packedGroup 6 0x12b4092419f80ae05a4572803915ad05a63c78ada80730e0c175855902060f7414f84cd09d600e2092c97311ee040c151876f10561e4c3fc8b950d7e0a6c0e38634821f25043c985f0821b015c57283070805010e02f8114807f05a443c810d15ca010c51d805712a61e3c5bf879302b2097c09282a70ce614f401f810f06e62d6c1838b1482d32b5c0c9878f15b604345728159131a1e4c42d8057033e05a43c7810d15ca2b6c4c6885b15ae015c143844f0f1e2b6c3f2898d0f26216c02b89730406086c35f85e5060e175c41b835d149e0a8c17281cc833f235c0cf416982d21e3c56d41b183ca351a0b4c10d15ca015c3c9815903ba315c3478043021a2b943c7826910e607ec66e8cf10b222bb42ff815916fe26344528a3b0f26216c71f8eeb15ae015c10181090be21f244be81690f92086c4c68a3b13de1ee435c87e50716131c04181b082d32b6463688470026359413d8ba7094605a473b862508ba07f413585bf165a133414e81f316ee29ec04f80910c66085404189b1037907f67018e3f03f614244538aa51e2a2b9426f8ec91d6e21d4049817910c21a344ff41dd931a216c0cfc4cd03e6067c14f8470837b0ff41d9416995b20c1c532412590f2254c092404380862b5c0b48ad700861c8c0c941698f1e2b6c2aa805702d20a1c06f41698f1e2b6c02b81d8825712f4337412582de05a451d810f914a231a021c04315b6209c5268761025604940868ae50706175c27e89f10c6e21bc32f81bd091e043a0dec5d7149a126c3f48b06821f27c4087404395ae06f4021800300ae15540c98669099a07cc55f844908b213ac0cf82210199010e0de810d15ae015c38b84930086160c066404395ca12942de85550bae0e0c4f884fd0a3e1f04266822909e6088c0f98745157e0dd402140cd8aaa175c1c184cd045207cc3a885870996025404d87450c5a03320ecc4a50b7a15541c184cd045207cc55f84490087116402141d593de238415b41bd95ae06f408681d9091e124424980d103aa2b620ecc10d15ca04242eb849a83ab2b9412689ef11c20ada0e7c777096a11e20dec0570aaa073c56b838b0aaa10ac0868ae500ae04240de41cf850e2b6c3c741bd8636113c4c2800f06320312086c10d114a28ec0cd85d500ae054c3c9878f0aba2b6c0ac8277056a2454266829f15b2235c0cfc1f7157e112455d84eb079212920a9c48f132a126a087c977037a067a086c057060e100a085c7f713f5036e2ac828680d30bac2b2835e808b20a43b7800500ae2e7a005c06b00160e0c00285d31052015c0cd8075008a1f2c08781cf09b6133c26b85bd0b721e3c56d82b504ee133414f81f703fa25b41ef89bf01b60c0a022c829000a015c3b781028017002c1c58005008a1f2c3e685ab0b7216f426d819b00ae1e3c56d8277053e0a3c2668043060e21a427d404580d620a4329400b8706002c5718109000a066c035882900ae01d43c9826109b609da005c00508e601ac414823900ea2de2002c00b000a01ac02280690bf60432034c15300d201ac022882915ca00143c78adb0016015c03a8b550ca61e4c0ac87c90cbe1034454800102162b8c5598561050d054e414806b15ca001400589630c4e193c03480750ca61e4c3e4840d03ba1be409a410d9052194c0ac87c70f9213640bd410b8bae113c56d87e508ea031414a820d05be1a1c03d810d02162c5a0a3c5d70002097c09682ed0bc20a5423f8916826b097c5474069801600140a380690326193a06fc3cf12d21eea022c00b026a1e3c56d855500d620a402b8045032601a422787e50632194c3e687cb13f2003c28b80c5070901160058135000a258c06f8ae500d620a43278627028e011435686f103922a5a022c653008a1f2c007413580d6002c09a819300d22b94002896301be20a42eb8075072a22941ab86530f9628442d78ae3152e14d45598149029a2a3415289cd02a604b432f413580d62b94002800b12c6037c4148627026a1ab437881c9152d04d603580050016193c0a38ae51052194c09a87cd03b901a63c980688393193c0a386b11052175c03a824506ae1f2c543856911a60d3c15b88890c71051e45281d4826b20a42d481350ca502fe4d686f2810b3b6c76e8085095502ee21580c506362612045c4bb114502165018a050e7d008e05d825a80170a642eb87c90f8e1f2c3e68383000a2b9402b800b0aaa28245ce8023010a17ec4808b4508ba13344d681f3157d021614c83830f62123c002800b15ca1f243e587cd1412175c5ce802310522b8c29a85550f8e015c51d8875028e022c2938233099a26b414381f307f22b4a011cae30f0a2644132400b85321f243e3800515ca076414c87c7000a1f24572878f15b60aa401182990f8e00143e488a90f96175c3e68467091e1e3c572879d07d638fc414895d010a150c51f800b141a0722005ceb919e2002c3c78cdd113e09a443986c111222b6c0fd8eeb0f963c5469f8e031cee06844598e530e1e25bc4ba8c6b0aa2205457680bf05e22e9c25186d30d5e359452388a710c627fc6958ae8810b1e3c56d85d70706015c5178561165a0564266870703e602120eccae305520f0a011c2990f8e00143e487cb0bae1f34233878f15b607ec5728cf104d2337424084831dd63c5469f8e0307d638fc02b8ad918da07640c9809d08b6))) (q (ReplayFast.packedGroup 6 0x9020afc7f90e1e057c12b4179807e37bc04981691c06315c347816d1a0a33c467c89db10e61e3c66e81c715da17fc56b807101de004c4ee861515b634fc5238aad107e20c436789491ca6397436b80671d92175c26f80030f921a0c092809f0e020e5422783070f3e1e9c3a78549084a2bec3a2821502e61cea077c0930f1e2b6c56b816b00e2015c572855911ee040c26681f905462b940cd85d50ab20bac148810d09c618d412b809f115e1e9c1b380ef0ed2151421f416983262b5a0afc30714e5056e04681bd1d6d054e3a9898d007a2a5402b878f0e9e194c0ac87930ff20adc38a882b13be097c12b887105da253422e8975021a287c4f184790052077c0f181f303ee0744169876a824b39dc6788d6515ae00f40fd8c570f9223543418b030de21c0c382870119ba320412b894718d61d3c2848421115e10f45128aad16363bac38d88f305fa0a4c75b8541148212fc19b4115889e0c1c4bf87e5007a043c15181cd00020ada087c653056e1c5443882ed143e191c57b406795ae00f403880570ba615641758291021a095c457815b115612c432f819b04ee0a8c3a78793056a097c180894700be1e0421e80670229043622e8aaf10b903363fc87e081272b5c0c98ad7007e03340de8eb703f620c430a8e030d9e10ec0388def18ae1a3c02b80931ca60e0c1f585d71aca33c467c89db00d22b9476484df1a7e23bc58889dd12921b4c05a80fb1dd602dc5a18c6b19ba04342eb8153070600f421d80570fca0c1c1f98985168e03043c984cd021e0b641d882cb143e12940e687cb0edd043e0ac8b2a821b164473b81390d5e2ab4371883f1cba04340b240b7870601e45a88011077e02da086cd651a5603d207dc19f13e502d6040805f012a0fa457d80b480d3015c0cd855905d60ad40f581590f2601a43a8825f082a26fc18084b0819b2b6c3c7409392e601c44678ad7012604743fc8256812700fc30a8ad71062380c3678def1aca315c34781fb19e233e44ed887300ae01c4467897301262b940b48b4319ba164457685ff162227744a48eeb119a3c544c681bd1d6e2324309843b152a31ac2528d2b148e0ec45568811015220fc50086d502f234fc07a8b1b1c92397c4de86fd05c639dc376898b05f60d0c1624093807a10ec02b85d5033615640a981eb02b21e4c38a82b70f1608441c587e5060e1e843a48b4700f61d12038cc570d1e043c0b6878f19ba0b044398d05038e2bb42ff8adb02d6320430a807109be38fc56b803f106237bc02b8e03037a1b3c75b8d6509462c444ee8813019a38fc0878615007e37bc7018c570d1e05b43c78cdd058221cc68281c715da17fc56b8adb1aca2c444ee881310621b3c25181bd1d6e01c426f805702123c54049807102123c5471f810f0c2a00fc6f78e0318ae1a3c0b6878f19ba0b044398d05038e2bb42ff8ad715b6359458889dd102620c436784a3037a3adc0b58c8109be015c334897319e203ec775812502be23dc08182a3053e20dc23587930d7e04343c5415f9d92057c08e8a471cee061a0afce030c2a37bc63585091a7e2ab42108e4714fe057a092c1090bae126a049cad900f2049408e8d2b02523b2473b84bb1dd6024c4518aac819b394c1f58e5d0daa39bc06682e319e200e47758ec90dc634fc09c8aad124e069c73b82fb023a11946358ed308423b8c53f858b0e2210d4179841c82bf397c36b82aa81f733c471f8def1c06315c3478cdd058221cc57685ff15ae2b6c6b28b1113ba204c41886cf094606f475b843b014a1c5c0cf815f07f629dc63586d51a7e04e42108aad14fe391c69585031cbe26f417b82fb05c60bcc07d41c798ae33c42c8410f821e071a07acc570b222b5c57480f483b3031459a41c795b61e3a087cad7021e064a094c72d1721043e09483830bae27c41f58e53021e3b2456b803f007a07ec03884df087638fc4188def18ae1a3c02b8e030c2a06f43678eb709461b4c0668eeb1aca2d0c6788cdd04d216444398aed0bfe2c444ee88131cba39bc17186e3036a34fc09c8aad124e069c73b82fb07e62e84183898508ca31ac7698ee30b1610d415f892f0af23b7c7678ebd05e61c4458d842118fe1cac07281d30e76150c0738728836b3c544118a471559033638b8493019a160c0ec412998ae2b5c6788071036a2d0c66e85911dd607ec3478cf913b635940848f15021e3b2426f8e3f007e20c46f78e030c2a1b3c2518d3f11de2c444ee8813037a3adc09c8aad07060fac72380930daa34ac72f82ab1cee2ba458d812918d603d20dec03d08760b5c5758b4b146106d656b8071007e015c0b4419f8a3e1464599889a82d314cc4c6803d08761554184852b099a084c0f983d705b2088c3b98b71142d043e087807315b1049614e819b16f2134c13b411d871604a2087cad700ae00e401f807102122b5c4b9819b00ae2de426982770f2605642f884cd053e0a9c33984ad021a1e2c4a087c9024904365bc848d09160c1c1c58425036a16aa038c16900e22b640398ae4814b121438b4071821a2b94334803f15ae015c01c8ae50ab22b5c01e843b12e617540cd88f702060a8c14f828f106e1afc5948793099a1e2c0fc838b060e2d1c3a2805f014a27b412580710b7a106408e410d821a2b940398ad8821b067c0ac810d007e2b944b98057021e22ac153865f0ce6) (q (ReplayFast.packedGroup 6 0x2b6c56b80770f2a1e4c141828104fe03bc0bc803d1342015c44585d702de0e543b782b70c4600040b6844f0fca0c1c27b8ac50eae2b040e6850b0e8a010406080fd0d0d01de077817915ae2b6c01e842f1342015c0cf807715c62a1400a85d7089e0c1c1f984cd0e76074c2b081210a96039c2a180f70d6a139416c88b5067a220c1a38105051e2c4a03bc37f15ae2b6c01e842f02ee20240ed8a41030e0c34426807709420b74196419f833e1e5456d879301de05e456b803d1342015c44585d7072a069c57180150b3e113c0138307158a1374020cadb0f9608543a2818f099a23f450f82d90081069e077839515b62b5c01e85411012076c3cc829714d207e422784f715020fbc1f6419f81de015c0b6418795b61d9c3cc417f9116247a0bccae501de015c0b6416f923e1c043a7416d8ab20a42077c0ef0f1d05ae4b783d280d301a411884ca81df05ac4d0815915b639dc56b80570f261e541e480ef0b1a05b456d87930f2a0f240b589a10f9605640048ad7037a22943128abb12861e74385896f12b61d3c2f1880910421dbc270416d95c63adc2ce857d0b3e05fc3c987950792268457181b7150a1f2c0048ad702f21d3c01e80290d72247c3818257128e284c5358a010ea6085c0af816f02da061a0bfc0b502fe189442d8113113505fe62b868f19ba0b044398adb03f633c42c88aed0bfe21ac360801305e22e9c71f84a31ca60fac36986af09be380c56b8eeb1bde18544ee88131cba39bc47984650dce067c2ac819b056a07ac4d6817e833f3b247698ee30b1610d4137892f0af23b7c7678ebd0fa609645568a4682ff0e9c139402995c60adc38a887113a60742013cadb03ee26b401380290a860b640df416b82d623a447582b682d703bc2cc862a82cb34ac348415982b201cc56c4159800a064c56b40ef8f1e05644d080ef00122b6c3e5801515c62b5c0de88a50c4a1e744a1896f12b6178c3a9415f950e238c54e839682b300540838ae281df064c56b408d811a1d12038c3fd04e500fe4dc82c0802b005456d88f8802b005401f821f15ae01c43f28b9080e300542aa803f043a087c59b8071131a1f3456b805701de08a4266806903e6024c2c7824d03aa2b6414e831f054229ec1958517089a06a2077c0ef002a00fc56b80570e2e10ec2d085811596067a092c96d09d61d140408407077103be00a803f00ae155410f8b3715ae04a456c8229099a01a40f98093119225cc467894111560ada00ac015007e2cdc038898d15ae015c5bf815910b61e4c59684cd03e601a407787e50eae113c1728b0e81df263442d8069099a07cc5968b370326235c0494069845a08bc13b4015807e087456b88311bde3bac62b868f1a56099c6b2807109be07ec3e6816b16863374028826919e216446fb8891162220ec45f86d100d238fc0de814b1d6e03bc3f2811d071a1d5c635838f1d922ab47238e5f0dae00542c78f1505562c6c69f80f4802b0e3c10e81b50b4a0052077cad700d206f475b8def007e359462b868f1a56099c3e6816b00e22d0c13488911622014471f814b1bee22fc418883b0da233c466e8eeb09be07ec02b8e77024a163c78a8aad1c8e397c4de86fd0dae0b8c47988f708ca31ac40f8d3f0fa603d407741259cee06f475b8def1c7e20c47758e5300720fac764892681df2c6c281406980e205ac03488cf019901a601f8ad7043a087c59b80690fca113c51082250002027c34182b680d300fc038816b1686014456b8aad1bde37dc6b28c570d1e34ac133826911222c4445f8615107e394c72e871b106220ec36886d719e233747758b3709be07ec73b88f31a7e0bf40de83831d6e01a42328ec90dce04940b2815f01dd05e6385870104ae1a0c489416b83262b5a0b4c95b096905761c1843b007a1504043880912a9056e35d869f14c5054e3078744822b151421f40ef98d603d2049c383074e132a038c0711c7e2b940fd803f18ae1a3c56b80571062380c30a8559014a0e3c3678eeb0946024c3c78cdd00a20b0469f88ef0eae2e646b28d2b04321f9401588a719e20ad401c89ad1cee31ac4b9840501ea1e4c43088d70be2391c6f781bd1282232c0178f1481272b940398ad8811b057456b407195ca07ec01f8c570d1e2b5c02b88311a7e087c6b28d2b00e21e3c66e805119e209a42c888ef00260b6c701861511ee229c4a48c6b02b203d404986150f1e0144430883f1c0637e47058ae502061e4c12f828f053e39dc58a8b1b1c92397c36b8ae5014a3bac10f821d077e156430a819b166e3b2c315826309e62e5c2c08eb706da106c0bf808c80e3087c5728ad9005601c2049c7e500e31d24173875680cf20ac51c882c807f01c40b480ef007e233c34d82b6807f00fc775807113e6124c248855506122b5c02b817914420adc46888ab0c1a292c12b403f82d203bc038803f119e033201fc09302de05b401f816901de061c6f78e0318ae1a3c6828cf119f2276c439878f19ba071c57685ff15ae01c400989dd0c2a2b6c69f8a47155a20fc6fb8e0b10621b3c4a48d65131a05ac64080571ca6019c2eb8e5d1d921b5c38d817902be31ac2108b1b12b20bec17e8153085e0e541838985018204543e58f1514221bb20a9c5d71062380c3678949131a137c73b815b1e2a1f2c469800912561d4c0a98a9d0e1617720c3ca511466) (ReplayFast.packedGroup 6 0x8408782a300c503ce04a80ef856e1c540008654816301dc56d801915c5025610d80ef0d0501de0ba80b1089e0c1c079817515ae1e4c03b8ae3131a20a454c89570d6229bc35687730aae150c0108a95089e221c2bb87250bae2b6c09a87cd00c21d140da88ed0456025209acad71052175c56d83f3105d03ce572862b0286122c0c340b195ae20a454c89570f262e0c37a86830f2a277a04ac3550a4d018604a80610f4d01de1838ad70d6205d441488870aee2a644ab800300ee0c1c2278ad70d6205d441488870aee2a6456d864f026a1a5437d86f5123e0724264820f084623c40a3407780ee0864478825f084628443e680750df611a41b14077860e2b6c2a0833b08ea13dc22785d710a601dc04d821f0e8a132c3d3824503a602c407985ef082221a43c1417f87da154a0bcc45d089e095a0bac19315ae20a456c809d053a116c02a8adb15320ac4024838302c32b6404e85d70a922c8c3a2818f0c361f3447e40f795ae2b8c4c68929114a28ec559895d0f8605a45be879d14a61dcc38e8645146a03da0afc71b020a39720aece5307d61b4a082c5cd0ef902be2df855905d6174c23980af09de291207fc14b155a2c9a07ecc810e8231fa01bc371006d03de43782b6817f2b6c0fd8cdd017d03a6246818c81bb37dc7058e53008a1df472e861510b1010675b8ae3190231fc43d8161008102fe09c8051102a1ecc63540b593fe31ac40b40ab99ba33c440a8a4681473b24155406785ae2b6c2a0803d0bfa10ec3f640418e622c3413c80e8803702541f484ca8007000c56d878e8007006c0018b010082113c2704023860e00ec1b8842905ae1b341a0401b803601040148ae51342000c58081f7009a07bc0ca87950f26008c1e488a50f3a229431089a10f96269400489af0bc610c2020c00310521f2c3b787930f2a215c4d980410bae008c017404195ca18ac2ac85db020a2d9c029809301361d22017c7930f2a0f244d987cb09c2024c22e809f128224f43fc402390521f2c3b781f7009a07bc0ca803b06e226ac4d6854b0abe2cb43c987950bae0f241c180ab141e151435a87f9005e24f404f84cb00461e9a014c44f0ab20bac05f401d8a7e14e425b84b3171900663f280ff08ea1d5c0ec400395ae010401480190f261e541e48ad703261f2c01480671342175c01e843b0f1e0e0c00183830f261e541e481930052019c00487cb1342175c01e843b0f1e0a8c147829f0ede1d3c3a9882b02ba2b8c54281b7153a007445788a5005e284c5a380b50e8a1e4406e853b0a8a0b645c685b9079500764d08943128207043ff819f0bc5000e4d9801d08ba2aec20a8941037a2d1c01787f914262b8c35c8a85016a0c0410a833d00061dcc5ae401d936639dc4d083eb1ca6380c30a8ad710ca1b3c71f84a30da600f462b868f04d221cc0fd8cf119ba164457685ff03263bac270801d009a26b459681f706e2068c3f584b903de31ac764819d032a004c055836505da35943a98a471a7e229c55284211cba2184737825911e61f4c17e849f1da61bac0d582f90e222c6c0b58625114a028a00cc78f01ee019c07e8193089e0c1c3e5875309ee2b8c54285d70fca268401e800900322b8c01e878f05460a3c3b7874f1056239c39d85430a76151407387fd0c8604c40af8788803326cc27081ed003226b45968371032a1fc442d817505ca1f9c35a415f838611e2055c35102f1019e3c787cb15ca1564175819b0bb6019c22783f30c2e02ac43381ec80cf18ac57282eb0f2a1e4c1e48143071e00e40bc8053030e1d2422e821b0ff22502014c7950f26222c3e58191032600a43a984f700420c1c3f285d707e6113c4d08383007a10ec3c781a7037a2b8c03387cb0706175c3ca878f0f260a8c147876f021e239c0df817e80cf26cc27081a9009a0dc401389ab110603941658385039900a63ca8793111606443e58a871342238c550819300822c540de8ae300ce00a422e845b04ae251c509894d11ea071a014c7950f26222c3e58191162a06f457189a10bae00f43c7819302be2a1c3ca879311161f2c0c88b15037a26841c188e30bae00f43c782a3051e0a7c3a7802700522b4c0bf81bf1175057e27089ad004e157c2a5828104fe1d4c3fe815f013e0a2c3fc41c796e20a344218478837f027c29d85450ff906d618089ab042906a62278757043a0b9403b87f0834f1f2c54389a111c6254c12989a1026a25bc452879d08ed008616f802082bf234c54389a111c62a745508943129a057c3ff819f94a228ba0c8cae50c56066c2ac819115ca18ac0a1848b05d6234c0bc818708ba15644d385a50b46066c2eb84e300820a8c3c482710995064613b80530d2d061e175855906ba0e6c4824179877e10541cd4177941e2be207ec42b06fe0fcc0fb81f30aea2b2c07e416f8bb60bac1bf88d881af144406b416d90ce07820a9cadb02a620ba0accec9078902ae5728adb007a1fc4055819109c500ae01588528243292406e40459bf20ba2020c045008104165808b9e808b1f2c022404180821e3a07ec9c5042903be04f822480ef025457d8225043e1e9a020cadb01de2b5c02b87cb00ee0a0c13f82810082113c3f28307158a03dc57180150bae0fcc266855f0a9616642cf87fd0ede0e0404d81cc81ef0c1c1bf842f15b61504405898905ae107a020c7cb02b2)))) (q (q (ReplayFast.packedGroup 6 0x5c0c9801d15c6263451d8169114a1e745bf8a5300561e5456d8b2d0f26216c00683eb1ca638fc6b2826919ba227c3f788ef16222e9c25186d31a7e380c43a8eb719e2000c1c185d7003607ec78a8eeb089e0c1c1438ae7124a13840618057045631ac40a813902a2397473782e3009e0a8c414852f0a4e1dbc49d81310f922202027cc570842218412c82fb08ca207c17987111a5609f2015c51315c6320463f872b0cb21cc45b4401d802e00341c185d700362b6c08381bd0b7e17f43a2802b131a2dfc42d8b2d14560854147829f003a2622015cd6519ba227c134801711de2c4456d8003001a006469f87d71cee33c41f58e3f03f63c547758e531d7200ac00b800d0b7e0e0c033402b98ae164409c82db09461b4c3578cdd113e09a44398adb03f633c42c88aed0bfe2c441c185d7003616fc2fe8745003239dc1f58e5300562b6c6408c7f0fd6058c4c489b30a7214fc14f856704b61412015c02b1cba39bc47980ab1db6140426284a9135a2024498855f0e9501064b7894f128900ae23a83831c7e07ec0758df902aa10840158c6a8047175c02a829d0022013c03c89930399005e6b28003001a0e0c1f58e3f19ba227c56d81fb1dd6394c56b8c550582005c5728ecb020e18ac0a189cf15c63adc2458ad918d60bbc43f813901c234fc3f782db09461b4c1c185591aca175c00d8f15004626b458640238706273c63582eb07d6175c0fd8e5319e210846fc80eb1cba39bc17186e310be3b8c769846511e639dc227829500a6036a00bcd6500ee005c00683eb1ca638fc6b28cdd113e31541608ad700ee23bc58887ef15b607ec678859102720b6c25186d31a7e21fc00183830bae3bac4258085013a01040068077013a2b5c41485bf15b622541c985410106008c1e0857712a9010673b88b307f2380c08988a7154a397473788f305fa0e0c2eb801b0e8a11d467881fb1e2a394c055898d10b61334515805500a601846358a5708423b2443088bc802f00341f58e5319ba227c62a82c111de2c4456d81fb19e2164409c8e3f1bde052c72e8e6f1bee18543f782db09461b4c69f8ad710fe000c1c18f151dd601041f58e53113e315416088ef162207ec6788591027238fc6f7814b1cba39bc3f782db09461b4c1c185d700363c54057801705ae15042df8475060e10a41c9817715920cfc1f383e3031e1d5c106836f06b2284414789f4815f39dc47982fd015e315416081fb0b2204e455640af84b21f4c1c380af1d9101065718eb709be0b8c05f80411ced02fe75b8e5311e6119440f86e70fa6217c12c8ee315fe3b4c2ca80b39d9210844e78c6a80833adc1f58e3f1ca62ab412c82fb08ca207c37382f310be1c447718041163502be2ac847310da26b4277404180823b4a055ceb902b215644d680ae813b1dfc07b407798aa00340018f151dd62b6463680771cee02ac56b895d15ae0e0c56c812708b6015456d884f0ea2175c04e8549053a006c0808a2b0a4a28d42b084c9016502ae6b28cdd113e21ac16088730d8237bc1ff8adb0706273c76483eb1c7e07ec7298cf10156205457685ff16220b6c0a584a31cba1b4c73788f305fa0e1c3e98aad04b101de56d838315b2116c4278751053a01544d2819503dd018e729815e80c3175c10f822d044901364d9802103d90106764842102de31aa010c1f702fd00361c18d6519ba227c0ba826911de2c443eb8cf11a7e000c2eb8adb03f63c547758e5300ee010403b8d6519ba227c13488ef16221f5c6788d3f0006175c56d81fb1e2a3bac72980211cee380c5d3800d08b605e463588af114a20546f781390c2a27745568df7129204140ae8e5d0e3623cc17e804d09be018456d88a50379018675b814508ca2c6c373885f1dc63b4c7648559134e02544fb89ff1a562ba2026c1bd15c50036010806116c618543eb8d6519ba227c13488ef16222e9c7018def13ba252426f8e7700ee000c2eb8adb1e2a3bac00681bd15b5003675b8063004e006c006404195ca3b2c083862b02861564175819b139e02fc5718eb7091e122c0478c6b05b62a540208ae3114a21545468179165a20944d440419bde18546fb88bf0da205740588e770d5e380c55680dd020a29b472e8edd008213fc13684210036315c10a8793009a04345c140b1889e1f9414a4095803625c410a400d931a0032013ccdd113e09a44778b111c0637bc4ee8cf11a7e2b6c0fd8e5313ee26cc14e8c6b102a04e45568df702ba041472e8145163627fc6958ae8801b2b6c2eb87930f2a097c006803d06022bdc17682df0e2a08540da8095004e03944784063913e23bc5888e031bde277467885d703f6394c0ca821d16a231ac40a8139155a37dc0ae81050d5e397438d88f308ca1b9c42f8ee31da63b242ac82eb091a03a44d684ec80c32b8c010807700c22b6c58a81bc80c3235446882b6804302c403b898d15b61f9422785d701e61f2407780f30f92175c22787cd00c202c403b8a95032a2b6c01e898d060e13dc22785d7056e1c5443882ed0bc200841ea87f115ee1d14031822702e6048414781b303ae047c07680e281e701dc0588adb131a1f9422785d701e6175c227821d00c20654110807715b602c401e898d0f2a097c0878683013e152449f87450e9e1cec013872e821f065403b8adb016200f44c68307089e175c15b87150bc2) (q (ReplayFast.packedGroup 6 0x2614060803f135a00a428b8185157e0a3c29185b9002e14a4172820a80572b6c296806d0aaa006c4d6821515a617f422c84490b861714095402195b614b400f847b08ea13f410f8b38803b007c4b481c501bd00460c9800c801f1e3c0018adb001e153400780030be60e0c00685ed0a9e2b6c29984850ba6148456d803d14d2269c175886d00360f7415e8745042a029c0eb400f8072337444f800315b600840068d2b04ce20c400e804915ca00ac1f58e3f1d6e3b240fd8d651ca6110c008800f18d639dc67882691a7e2054448813916220b6c25186d30d5e0102007c00d0006175c1c1844f0fca003c01480bb00c20112024c531087d00462eb8383037200443a88024808b12444fc401d99ba227c0018adb004234ac1338831007217ec73b85ed0be60fac71f8ae500563adc76481fb1aca394c6788269003a22446358b11102a291c16d84a30da61abc69f80419a5633c466e881515d2291c6b2889f04ce09a44488b1115c6263473b83eb1c7e137c75b8f151ca6380c02081511bde397451d8e6f10ea23cc4cf87d304b201144ff80f507f22492012c555004a0342020ce0307d6394c71f8d6519ba227c4358d2b04ce1b041ff883b09461b4c3578cf1102a291c5748df70296382c72e8e6f11e6267c3e9825915fe21841bc837b085900960ca81f08043000c5128615001a20c456d8021000627cc24984911442359466e889f04d22b9401588ef16222e9c7018ae3131a08a40248def13ba252422185d71cee34fc67883090aaa00f42998a6909be3adc76481790302092402087330b4215fc199843d0e4e106c02988f1004a21a407d83cd040901067018def13ba175c184855515b607ec66e8f151ca634ac6998d4700810126221830915b6155401e853314d22b8c43c88a514761c344a98a2d02f2039c39981f303f2176449a88fb150100860158ae315ca2b6c4c6861500060c242aa800d007a14cc534883109be3adc7648cdd113e35942fd85f30bda380c4d382690d9e23bc58880490bae2b8c56d8879147622944a98a2d02f21ccc0f981f9004101266f789dd129228946b28cdd113e09a44778b111a7e155418489a71cee2b6c299818104920e0c7018def13ba175c1348cf10aaa0c244d38adb03f6337478a8d651ca634ac6998b4d008327245568df702ba018c35788f3133e1f4c04a8aa3031e07cc58d81f10169008654083ef004100fe10f821d0bae01841128893045a08bc026402b800600fc1c1800d0b7e17f456d855508fa175c015801b00a61d14266403f801a2b6c00181bd15b608d458a88d511a20ada01cc193001900be03c843b06ee2e2c106402b8eae13f2014c37f089e08a44d98ad2804f2b8c54a8a010ee61de2006c00d00062b94242862a8047012410a401d8bae0e0c2aa829d037207a41f2400d8f1e000c56d855515ae20a43c98a25001a1f2c24482a30f2a20641e4801d003e14aa00ecae3150a20e42ef89b315ce00ba006cadb001a0e0c001855515ae20a4504847d092a1f343ab85f30bda1dbc02983e500d21342006c00304522b5c4148d650706003456b887f07062b8c26f898d1d6e31543478cf119f200fc4398adb03f633742c88aed0bfe2c4443586c105e204e416d8003045234fc78a88291ca61e5450b801d1c7e0fac01184a31a56117422d844f07f21b4c4a28c6b1cee37bc21e84210d5e0c242998df70b2a07fc4ec88bf00c6096412488f30fa60abc2328ebd0e221b9c76a82f909a9008e00182290bae155456b882909c22b4c151828f053e1dbc0f980750cbe133428e800100a616e42de853310d2005c04d87a70ffa02b42b7401d95c62b5c4ab8a990d5a1c7c3b98556802f083428b817302e100362eb8ad900aa116c14e86c302c1000e3c78d6519ba227c134887315b607ec6788003001a0e0c0118ae5139e31ac40a8aed0bfe2c442eb814305d6005c315848b01621f5c73b85590336023c1ee801d15c6006c71f8f151dd626b44d480270ab226b42478ae314762dc43c982d910de1e54107821b0e92014c08184cd056a0a7c2758586804f37bc01c883b00a6128c3a4809b004e024a011c26919e2005c6b28adb03f63374014801d1d6e008c73b800d07d6394c71f802b106237bc6b28cdd113e09a44778b111076128c36986af00063c54775814b1cba39bc4798465103e1f4c55682588053014409c80b71335008e0068017005610ec4188adb007a37bc00e8ae309be3adc1348cf11aca000c1f58e3f19ba227c0fd8f151dd6394c22783070fca2d1c4778023162231ac41d8815094604e4369814b1cba39bc17180291d921b8c42f8ee31da6119417d8aad04b100a622782eb00520e3c3ab80e9151100ae00683eb1ca638fc6b2826919ba227c3f7801d15c623bc5888ba709461b4c69f8e031476137c4c68eb719e2005c0c9800307062b6c0fd8f151dd622945bf81690f3a294c015804f1cee1abc033801d15c62dfc529898d114a1e740b480170326013c02085511cee1e5456d8b2d001a38fc6b2826919ba227c3f788ef16222e9c2518d3f1c0628ec26f8eb719e2000c1c185d703f63c54775882911660fe408984e100461dbc635865f102a21bc09c8b7102a22cbc6958a7515d2015a033cc570b2204e40a88e5d1cde23cc232881f0dce1f4c42f82591dc621840598ed280af391c4ff8860809f) (ReplayFast.packedGroup 6 0xbd454a804f004a01c4217803d060e01dc35a87930f2a0adc08b865f13d61a9c141813b02a501de012800d060e000c01a88cf019900d656c829d08ae015401a407180062acc3c9879502222b6414e845700aa226401a81950051015e0018015009e00946b28c570d1e003426f81fb1dd638fc21581930fca042478a878f19e2337413487d70b2221cc57685ff162201046f781bd0c2a20ec75b84a300ae02f42118c6b00ce3b2469f8139029637dc036859515fe391c72f86d716360aaa02bc0250856013c00a800d0006064c3f28041007a0c1c5a3898d0f1e015c2a180a9141e0ce408b82d905960a0c13f82810eae275c02182150f261e544d985f10ede246432f40578006005402780251aca315c347800d131a1e3c134887303f633c466e859115da17fc588842b03261f940208def1c7e291c0a58d2b0fae20ec251803d060e2d1c0de8eb702123c5426f8eeb145e2ab45968e470492397c36b80710bde17d420b80770ac200344c68025060e013c01e81bd00061f941c5842b071e17540cd89d10eae2dc416c88db15560db402b84cd03da0d2415187690c22010c59482470fe101de76482ab163627fc69f8ae880e315840278d2b037a3adc012830719e200541c5842b1c7e3594006898d09be07ec775811d022a2104635844708aa34fc02b80f5099a2c6c1a682ab15562cbc04b406d99ba34ac07a4041800618ec1c5800f131a28ec559889702d21e4c00e8795056e197c4a7855b0ea6073c5788083153e01b45b8804105b21f7412883ba80db086c23a839f041901a61b680570999019e1c5838f0f420e6202ecad9053a02f402a8457051210ac01e830700ba2d1c4d9835a80bb2b6414e8035156501263e58122801f26345198a51145d00365728559009e00943f2800f152a000c217803d060e17540cd80610eae0034467804911921c8c010878f0f2a0adc3fc853710e21834176821109c612342398749071a01ec4d483f10c7e150c30786508093000c00788cf009e00940308ae5152a1e840628987044211d40cc82ed01ce1e5415b8537068a21c43068a1309c9010e02f87ad023601743d3401789461b52007c015009e0094572800f1aca1f940248c6b0f9e07ec56c8cf119f2276c4398891162238fc3c980171bde10ac1c5806d0042092469f80611a5634cc6a389c90296156402187cb1e2a20c441d84a3037a3adc775878f19ba2ab440a8e4715d2397c4ff86d7163601a2021c82915ca1dbc01c400f80861f240388003002a0094215838b009e1f94021806d1c7e315c3478d6503f6019c6788cf913b61fbc439889116222e9c2518ae50042012463587cb001e34fc3e387c912263c547018eeb0f1e337440a813902a21e5405c8eb71c06315c71f8249068610844308e471cbe1b5c0348d2b04f901c64cb82b680db2b940cd85d50ab20b8403f80d280d33b2c57282ab0c2e2c32021cae50ab2013c01287e5071610ac030803905461dbc3a7804f15ca009401087e500c21d5c2ea842b007a1d74196874905c2063410a80810085019e0128ad9009e1f9402440638d320ada030cae509160b9a02bc12509d601c2028c54114c1013e56d878e802b00942fd89f309220094249838b0175002e0058014804b009400187930f2a235c0c9404980aa0a74572804903360da2024c2e115ca01340cd85d50ab20874085402580061e4c3ca8025032625cc467878a804b00943c78adb03f61e5400187931dd639dc71f81bd1d6e013c5728ec909be042478a805112e61e2c3e486990091014600180250f261e543c78adb009e2b940848f1509be3b2471f8cdd113e09a4439889103f633c47758c6d102a004c6f787091076128c6788cdd18da205456d81bd1d6e185473b8e0313ba204c53a8a470b75013e21d803d000617c42ac88f7071e2b644b9878b12821f2435f8699115e2d1c01682a30e9e18bc31a808d09990136572874905ce083201fc091007d012630a8def0e12380c36784a319ba227c134887319e2315c2c88aed0bfe291c00980fe807f0d6c0da402d973e00b40298756805f10ec1c78b470eae00b2012c049007e01342f985ed053a0154396803d0612155421d8213168e2b3c01782cb06de0db40ca802513f625b404084070485013601f804900f204a2024c00315b201164b98793144a1e542f88940808306bc321403f95b61e3a01cc5d503361d5c35280c9005a1d2402c80d2805710a44194029862e0c740e540218ab226b200fc053020500763ca8a1b0e0d006e46787930d8d005e0018795034900462fa85d10541003e1c4875714ad003657288f715b1002607e8200800713e40048003001a029456d400d801e007c001400989f2002400787cb0706175c006843b15b600f400185330aaa0c2400d850702da1e42004c00f0f960044001800d003a1d4c0108a850bae2b944c7838300360c2421d8adb007a14cc0b48009147600ac00b816b08f225dc5ae88ed06820dac3a2401d80060c242aa800f0f96175c00e800d15b600f4299801f088627cc2c185a3135a106c014828311ce07e421d803880532d241848adb0a6600f4534876f136610ec014403995b622ec53487ab0f220fdc5a740298a160ce200ec00f00062b6c299801d00190086571800f0042000a00bc383001a10ac3f2844f060e003c2eb801b0006155400f804909ee))) (q (q (ReplayFast.packedGroup 6 0x424414878f15b633740fd8689101e06ec01f87c70f92244c36386b51c7e283c0408d65002e2b3401e807716360b8c389804d004e34ac020403f95c200544c6878f15b610a41838ad7006e2b6402789730c762b7441486990ede00fc56b86990ff100fe3c98a2f0d6a1e5415b8707004a2764000888d12a226d4016866d000a2a7c5c0403d9a7e2b6c66e81fb084100de570800315b9009e01f803d004d00d6030819680632b8c4f480c6805f2b8c75b84df007e282c013c037012a00c41374021885210f45ca401f95c626340134015802a01fc56e401b83762b3400b80770069005656e8adf002a000c5704015805e2b7c56b807315b22b944b9801b15be2b5c570801f0706005200dcae308e62b8401087cd0d32006c00687950d9a017406b878a80432b941c18a5680332a44046401595c22b9456f8ad700e62b6403a802115ba185462a868f10fe31ac0218873112200e46788067011e0bc469f80571aca07ec45182db003638fc414800d12e600bc7658a571d6e005404980970f921e5466e878b00ba10840158def0c320a140a5801700ee0b8c69580510e26380c024401595ca01d40108add0ab2066c2ea823b0fee005400c805306b21d2203acae115b61e3a00fc829043a087c03a801e80c322bc5b7402f95be2b74017800315c100be56f8add00c22b942ac807315b22b5c46f89730b8e2b8400d8b0107060054029802e80930bdc0208048812f2b843c74057808606c200bc3eb002d00d635788f30069012644e8048809f1e543c981a480932c74374803704de00c404a804f00ad00d6505803f006a0254024404b8d1e012c56e40579dca015a01acee3006902567718056806f3bac01b40938546206a017c02f15b900b60168adc800f053c003401b80362b82047c04301c102364af8a390c79022e3e4878a810b25745c9407395ca01cc56e404185ee0fac020402b860e00aa041c313159100ae58f802b0491010e0218adc81032b5c58f8249156e0b4438f85f680eb0a8c03a404d87d622da00fcadd15ca007c026405d801a0692027c05d009d00266368d3f18aa16446958ae915ae00243de407f95ca066c41a407b95ae1a8c37240798f1e2b6c3118ad908ae0e2c56b88290196033c314888500020b0c15b86a30f8a062c0d6406995ae068456c8457147626343ca8829114a2cf401486a300d100a656e8ad9053a28bc44c81950052115c061407787d61fca038cad912e61efa036c7d1039501a615881ac80770dc401d40638d6e22da028cc5500c62b5a01dc03b00a1018e56c8c6b00c5019e62a860115ad018e43f82ae80bb1104253400b80162b82025c04b0581015e775858a809f3adc403401995ca066c2ea85f909d228da005c19300061e3c56d800b15c606f400c89ef11c2237415b40198f1e002c56d801915c5012e3ea8680809300c4137404384aa1f54021403d9d7a00f2020ce6b05e500fe23286e6807b119476a403990d61b0201bcf150d3900d678a86a880633c54350402f80722b92016c559005900860108adc804b0eb4107401d8cea2b7200ac10315b900363c98ae08017000c012800d0062002c00d8ad908ae015414e8a7b013e1a0c066400b806220a40278003004a10ac00588af114a22ac456865f007a2d1c3b78063095e26cc01f8ad880170054006898d0f1e337444f826910e633c402780250fca000c1c5842b1c7e00c426f81fb1dd620c4183801d017a03c46b28ad918d6118c69f8891102a3adc588813905b6128c0248f1508461e4c4b980410016019c6f78ec902962ab47238e5f0dae0aac58d87950e0e1b7402b861e803b18540128307009e00f44188015001a26343c78cdd113e09a44398cf10fca000c1c5842b1c7e00c426f81fb1dd6042478a801d1bde06f45a38eb7006a25cc6b287931a7e2244588883b0946012c2f785f5082e380c4ee8813006e31ac40a8139155a391c72f86d70f2a1c1c36e805d007a1564017813300d20f1a02ecec9000a0aac30f8b1b00af1afc48981fb0f2a0adc2f8888d0cee0b645558b1f13fe34ac574403780aa00dc14e89b306b6050410a404b804a0c1c215838b130900d6012804f002a0174006401d80062acc4ae8793003a00d2024c5930f260122018c0030062012c467800d0199012e0018025001a015c0188ad9053a12bc45588ad013e197c2db80cc80870ae44ed40319c06000c006803102123c52018c0431bde185400a804f004a3594025800d19e200c405e8c6b1a7e2d0c0368a7f18ae1a3c0fd8cf913b621cc4488b111c7e33742c88139029620c441d84a31bee382c57f8e471cbe1b5c0de8eb709be3bac051804f0006009400680310fca0e3c06282210f2a0124211806680db07ec0364043914a015a018c04f03f6315c3478015001a33c467c89db009600942158e3f0fca015c45780031aca137c77580711bde06f4418803d0c2a3adc5a38d2b04ce22446998b111076128c69f8109115622b45a18f151c06197c66e89dd0b22204c0458aad1c8e397c36b8043085600f45a3829d00aa00dc3118030808731ac07a8b1b05563b242ac85d5071e00843ab802f00860a8c10a874f01d20cba038c8a500ad012e012842b00ae22bc0278ad9017a0a7402a88a5009600f45a386230061015e0018025001a015c03880bd15b2233c0664071802a00343c7800300ae) (ReplayFast.packedGroup 6 0x450e8a17144a1e5456b8ae3001214cc1848003002a25cc31d80450e0e06941c1802100222544278847916e20fd416c819d066e00cc3ab820d04360adc05c888d13d200c44e08a3c802f2b64008829d00aa25044d9827708ba19ac5258301033a198404885df026e017c037806502cd004e56d878e80230e2c0c1400b80162b72007c43d13b1002641e8018800f2b5c0018973000228543c6400395be2b740018ae080032b7c570800115b61e3a000c00715c600dc5708ad70f261e5456e8475001e00545718add08ea1e543c9830705ae16fc1c58429007600443e687c90cbe1324000888d00260ed4043801715c6150416b8ad7085206940418009041a05f44cc805901f203642eb8236802f01b456c401195ba0c1c214803b05ae11d43c987950be22b5c414876f13660024452895d034a252c56c845d00aa1f4403c81cb15aa1ce2007c085002e003c3e4865f0f1617ac4b9843d15b2004414e803313660cac050400f8f261e5400b85bf05ae2b7423a85f115ae2db456c8055001e0c2c18283bf082a271c195805b0111003e56e8ad70f2a1e4c5b68ad900aa20a43b789b3002e021423a85f10a82003c21e8b6f0ff21a8c531809f05ae173c56b843d0042197422e84610aee0cec4b3400f8eaa0cac007401795ae02142f88add0a8220a4358895715320c4438c817b00fa17ac22e8ad9115e0cec32f824f053a015404f89b30562008a009cad710521ac4096807d00230b5c2a08012801f0b5c00d8aaa8013150456b8829001208fc19b400780ea0044003801515c200dc56b879515ba0a744d9800f010a005c3e4865f019a17ac21e83830141005e0078037000e2b8456e8475002201543c987950be22b5c5b685bf002e22bc1858305077e10545b7832b0232022200bcad715c220a401b8011000e150456e8055053a26cc00780850f261e545b682d7002e11d400e8ae1006e001c56e8ad7001e02143ca879300220a744d985410be20b5c414805516da005c3518a63070602844868020803b0adc2f5843d0eaa2aac195801b83120c0200bcad70d62255c54c8035064a181a007c01115c22b7414e8037002a001c4d9847500aa1e4c2a08ad71052003c18384570fa21fd40e5806909020b34004825d157a055c54c401394861cf2008c075006e2b644b98ae115ae003c3c9879501162db2007c0070a822b8401b801515ae263402788290f261e54183800f0f9203343fc80b90012081c09e400f802a0c1c2a08ad710521dbc34c89b3019a00261c580d4800f01d456e80271c063154678804b0d1e23bc30a887300723adc00a84df15c200dc0848ad703f623dc76480070f8e1f24489878f19ba164400982f10d9e003c57080070f8e1f244898add004e0a7402a8015131a00dc183842907161f44008800900d21e5406682b7004a26cc00e400f9cee02145b78def12ae277471f801b101e291a004c037002a0e2c214830715c2001c3e387c912261f3456e8027053a263456b804f0d8e1e5415b80251366000416c8aab060202445d18571047a065443b4007804e23dc7648add03f6380c62a8cf100961a3c477861510e600e475b8ad715c2005426f803702121e4c3c7879519ba164400982f10d9e001c73b80851bde27745b6800918aa33c4025868f11de2b740fd8ae10f1e33742c880131c062b5c01b8007010a37bc4ee8e770c2a21cc01c82f10d9e009c47b8ec91d6e005426f8109148e203c00d8e3f121a0c42004c02d019a38fc00d8009101d001e5708793006e1e542f88add004e0a7456b89b311ee015400a898d10520c1c214838b08ae1f440088653007a01a40208e0318aa33c4025868f11de2b740fd8ae10f1e33742c88013006e00540138a47114e185414e879300aa2b5c47b87d11052194c01e80691bde203c0dd8c6d0022115c439803905e21b3c4d98ec91d6e00644c6810912ae24e471f800f002e2b3403b82e3005e00ac2a186b50a8a14ec0148a53000e21ec53b803e805710a41838add03f6315456b8a0f13b200ac2028b31007d01060208ad710521a8c531820915ae1a8c03d839d0aee2d1c4b340419226033415b8025003b000416c81cb1556011c00e403f808622da01ecae10f2600dc3ca85f115ae20a400c80150c7625cc34c884306c6244c15b89510f5e003c000888d03ce1d5c5858662805b1a8c4708a62804f00dc56c802715c225cc01687c70f921e2c3ca402d804e00dc56c897315c22b5c34c8a8a804f2b843ca8ad715c200dc00a8ad9009e37bc7018add19e2019c6358c5510fe023c4ee861500961a3c477887300720bc4367802d0f921f1c3638e3f1026244c3c78adb03f634fc66e8689101e005c75b8acd00ee0b8c01f8a510c7620a400c84df02121c1c4a885511aca00f458d8713009a009c6958040808734fc678871302ca2c6a016cae10f2a003456b8ae1006e00544c68ad9009e37bc7018add19e2019c6358c5510fe023c4ee861500961a3c477887300720bc43678973085200fc50d878d1c7e204c3c78adb03f634fc66e8689101e005c75b8acd00ee0b8c2b089ad10521dbc4d9840500561a641838109041e009400082d915560dac0168d2b1d921a44031802e807f0c1c30a8e0318aa33c4025868f11de21cc01c8add00ce31ac56b8ad910fe023c17886cf15c200dc00a804f1bde277469f8eb709be)) (q (ReplayFast.packedGroup 3 0x2b5c00181a116b2001456e800900aa1554299800704460c24006891316de0a74007809880272b6c3c74009829a04bc0a48ad7000601c4035800315ae2b644b986bc800f23840ad40058026001456b8add000600042fd81a1001a2d842f985ed0aaa14cc1848795144a287451180450be22dbc56c87b7087a0a743d188f700aa19ac4ec81f503f204fc3a2827706da21a44eb819d09d6092c2038274800b004c0008add15ae20a400180150e2e14ac2488493000a1ac44ab88c914de007c0038a1515b2004452d400580022b740098717092612442478ad7061214cc3b280050a561554001800d0f2a289450e85f1002e) (ReplayFast.packedGroup 1 0xadf00162b8400080050bf6000a002c00515ba002400980010a660c242d8849109260044001c0010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404800040000000008000000a0a0000490040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404800040000000008000000a0a0000490040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404800040000000008000000a0a0000490040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 55, 58, 77, 79, 85, 87, 115, 154, 171, 174, 182, 206, 219, 235, 250] 0x40008000800400000404800040000000008000000a0a0000490040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
