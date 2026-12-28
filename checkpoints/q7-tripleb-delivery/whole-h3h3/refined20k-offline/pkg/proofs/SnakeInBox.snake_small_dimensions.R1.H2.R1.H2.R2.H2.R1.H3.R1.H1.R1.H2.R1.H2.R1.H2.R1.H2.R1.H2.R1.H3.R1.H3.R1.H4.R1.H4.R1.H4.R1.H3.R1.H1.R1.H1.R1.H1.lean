import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346284d)) (.fork (leaf 0xe618c29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x115195) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1101b1) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62744d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x11018f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11518d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1c22844f89d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xea1941a825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e638c69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1de39c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be36c4f89b)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c63857)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f23c)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1181fb)) (.fork (leaf 0x1822c457831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22a452889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x1101b9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b897) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239454869)) (.fork (leaf 0x15629c51883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xc8589310)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be35c4f897)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4c821) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233448851)) (.fork (leaf 0x15224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10716f) (leaf 0x122894)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3345688d)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107169) (leaf 0xbd5732e4)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c48851)) (.fork (leaf 0x20220438861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235464859)) (.fork (leaf 0x12e25449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x121812)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x15222414809)) (.fork (leaf 0x17a2d452835) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x19623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x109145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1be2844f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x123896)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722d44c839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc59837) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c64869)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45582d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3545a895)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1822844f899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744681d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c658c7)) (.fork (leaf 0xf21d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2b44e88d)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e62d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1a233c668cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da394568a5)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12222408809)) (.fork (leaf 0x1722d44a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc3d802fe)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b472865)) (.fork (leaf 0x14227c4d897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c66891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224446889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x120890)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c4e89b)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d459835) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844f891) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11e88c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd159b244)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1be33c4f88f)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7506a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e639471863)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646a859)) (.fork (leaf 0x16625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda19416825)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1131ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ee39c5b8a7)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c63897)) (.fork (leaf 0x19e27c4780f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2944a835) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xb5563234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0xd4da2246)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1722dc5a8b3)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc59897) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba3544e895)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11718d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4e821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x18624c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc4087f)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2c45688d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f636c5d89b)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f42e83d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x120810)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee35c5b897)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2cc52835) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd0d9a244)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be344678c7)) (.fork (leaf 0x1ea1d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1422644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17e2bc4f88f)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14227c4e899) (leaf 0x13b846))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xbdd742e6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a899)) (.fork (leaf 0x13625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0d416825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ca29451825) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x121892)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee35c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x19222424809)) (.fork (leaf 0x17a2d44a835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1cc32863)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c470881)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c668c9)) (.fork (leaf 0x104a07) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846e8d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c54869)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc33857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2dc4f897)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1171b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844f899) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x13224444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c678af)) (.fork (leaf 0x1161a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122814)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3344e88d)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1c234467851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744a81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3945a8a5)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d452895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc4581300)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x123816)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x106a0b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c4e89b)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12620c09803)) (.fork (leaf 0x17a2e45a835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c48821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc2d7e23c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xd1d9c244)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de33c5788f)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10e18d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1822844f89d) (leaf 0x128649276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1622bc568ab)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x114195) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd55a3246)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ac47f43d19e023c42186c30d1b110f2e1868d8687930c346c243c7861a360a165c2cb19450f161658ca087870b2c64f43c1859632721dec2cb19350b5616a8c9487730b5464943b585aa32421d9c2d5191d0ec616a8c8c85b30b6463b43a585b231d21cec2d918e50e6616c8c70872f0b6463743918016319a1c1c2fb18210e0617d8c0e86ff0bec606436985f6302a1adc2d717dd0b961728bde86b30b945ee42f585ea2f4217ec2f5179d0b3e5e082fd059e2eca1abc2fd175d0d5654685e486a72a3427e4351952212fa1a7ca8d09390d3647d8b5911fd0d0649788f8867f2a541ee83238bde196218fca9907a609fc173431d8b5616b455543158f2a26e44be43138f2a26e43e44311856e13c443b84e4861f366c6ce82818f5e0a0454c430d9afa00046bf430b8dce1ba437586ed05660c064308865155505a60b48a9485ef2f9c5f482e189f62a6a16ccc6b057231b216acc890bf6322a166cc7915be31ea165cc97057a3262163cc5718aa30ac56b8c2c81b30364620400b8016314462082c900160be417d8c51058e30046088c2300160bec16b8c51058e314c61c8c3b185630b460f8c0f06022ffa164cc1515aa305a163cc4117ee2b2c5fc400b86160b2c17d8c1305f2301417b8bf505ca2f9417082c9059a0b5416c82c700163c3c7868b748017002c5c142c7858e2e4216cc2d917350b5616a8ba8859b0b345dc42c985922f22170c2e117ad0b2e17d82f905ae0b9417a8c271852305c6088c0118062fe45f88bdf17a20c3416782cb17622ecc5d68ba101d22e7a186cbc10b022ef2185c2fb05f20b5c61e8c3f185630b417f8c231822300c180cbef17ce2b245f442ff985a30ac60a8ad1182d0bf617e8b9d056a2e7a17ec2cb17410bee60382bb18110be616b82f717e50b5e17c82fb05ae0b3c1658bc3178a2ef45d88bb3175a2e840738b9e85f70bd45e942f985ca2f8217bc2f705ea0b845ea42f785ca2f8a17acbcb00062f32172cbd9056e2f6a170c2c905ae2f1a164c2cd05922eda166c2d5059a2e9a16ac2d905aa2e6216cc2d905c23c347858b7285c3002c5c042d9858e2e3a16bc2c9059e2ed2164c2cd05922e92166c2d5059a2e5a16ac2d505ae3c2c7848b7085af002c5bf42d5858e2e32167c2c905962e8a164c2cd05922e52166c2cd059e3c247838b6e859f002c5be42cd858e2e2a165c2c917260b2c1668f051e062daa166c00b16f10b2e1638b8685930b241658f071e0a2db2165c00b16f50b265c482c7951e2e12005ca8b16ed00260048b1300150b160048b1100150b0e0048b0f00150b060048b0d00150afe0048b030015001e0048af7001500160028abb000d0af60028ab9000d0aee0028ab7000d000e0028ab5000d00060008ab300050ae60008ab100050ade0008aaf00050ad60008aad00050ace5488a8d154d0ac65478a8b15490abe5468a9115450ab65458a8f15410aae0058a8900110aa60058a8700110a760058a8100110a6e0058a7f00110a6653d800a852f29dc005429594a2002a149c9f300150a464f8800a851f2534005428d9296002a145c94500150a264a1800a850f250400542858f8e001a141c7c5000d09ce3e1800684e31f04003426f8f7e001a135c7bd000d09a63dd800684cf1ee400342658f6e001a131c7b5000d09863c2800284bf1e0c001425d8f02000a12dc77f000509663be800284a31dec001423d8ef2000a11bc777000508be3b9800a843b1dc400542138c1e001a107c60d000d082e3058006840f182400342058c0e001a101c605000d07e6301800683ef180400341eb8bfe001a0f3c5fd000d077e2e68002838f172c00141c38b8e000a0dfc5c5000506ee2e08002836b14ac00341af8a52001a0d6c527000d06462928006831f148c00341718a42001a0b1c51f000d058628e800682bb146c003414b8a32001a09dc4e1000504e626f8002826f1374001413589b6000a099c4d9000504c626a8006825f134c003412d89a2001a08bc4cf000d044e26680068217132c00341098992001a083c4c7000d0416262800681fb130c00340f98902000a07bc47f000503d623e800281db11ec00140eb88ee000a074c4750005039e239800281cb001c238800481c3001c237800481bf001c236800481bb001c235800481b7001c234800481af001c233800481a7000c2328000819f000c23180008193000c2308000818f000c22f80008187000c22e8000817f000c22d8000817b002422c800a8173114c00440b788a2002205ac449001102c61f78008815f0d5c00440ad86aa002204ac34f0011024e147800481230a2c002408f850e0012046c2850009022e134800081130994000408784be002203ec25d001101c612d800880d704dc002406982660012033c13100090196097800480c704240004061820a000202fc09500090176049800480b702440024059811e001202bc08d000901560458004808702240024041810e001201ec06b000100ee03380008073018c000403580c20012019c05d000900ae02c8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xdfc62082c906fe310434a8653013e0bd46198c1906d216ec17b835905fa184c1ab8bab15822eb234ac37f1882194c5498c2d1862027c17a42c9985630c416482f4813f305404f8c168d27064c348c24704451a2e488853f06991a2614f82a105591a06549873709f2100a33fca93092611ca33ec8f916ae23fa333ccd70cce33621b3c36705590c8e54a865f064519ee46988db1555184e3098bbe86ff0dfc62446058c0a3b5233cc6051da5194e1bf8c4a85ef0bdc5f545bb8b762fea328c17d0cee2a52324c6531529191e4058a968c87349c3778d288c7738cc4678e348c67349c37a8d28847b23ec11e852a8c5b203c24b803f152518a615188fa8c4f2a543ae84ab0cb5188633a818b0566001415845dd9ac61d9c6b045db9a6a349c5798d288aeb37c44278df28aab235455544838a2e020c36c43dd87ba27a454c4477880a1774159416f82de2a521ffc3ff11fd0e46115821e8703122c404435b84620862184c23104320bfe0d981b105590bee28a858c85f311dc54f42ed952a17e4283404f809e12f454c42d9823608d40a042d78bae176c11a803102810b561768a98859b0ad424142cb90ee21cc15740d99be20c246f940b391fa2d7447c400b859a188416582d505ca321c16c838106b6002c16b82f905f6319c62a8c69182a0bfc06c8c17182a315c62a8be717d202cc2aa8a9281b32fbc60180d9182e315c2ba8bf881b330445ff8c0f184a30e406c8c4c86b70d6c60f8391058e30d21c0c391058e0e0461c8c4f001631a2310cca5195d0b366608cbf0c420b34658462185ca320c1dc83c5074b329465642e5874a18841bf8c4f05ca0e0461d462198ca0dfc6248c4118c6315c56c8c5486ff0b9461b8c3505fe0bd61678c1a85cb0b3c1ad8c20859f0dfc310862705ca0bd430982ce8c4f0bdc5f646218b762ff2309c613177612f45de46139532184c5de84bb1775184e54a8bbd00a62eea307cd6f000e35c2306cda9000a36aa305cdb7054636e2304ce590692396a303ca971d4e275475246059da2106c76746039de20b1477943839df2002477d438186b630941c185bb05f230021adc3810c060bdc1ad46038b762ffa17bcbe705ee2a4c03b8be88c0317e43ab86e08b772fdc28b8bf88b6b315462b85bb0b6a0aca2ffcdeb1bfa37fc6f88df31bca2bfc6ed45fd952e1f4c48b8489101109b613e829f04d917a63cb88a68bcb17bc32b45dd8f2620422eac2630565173620d84108b971bac37484048b93213c54b45c78a12163c0d686de8b8b2a5432a81eb02620aca2e1c97d169e25fa2e0c163035e163a2dfc89d153516f60c68aa883d72a5428381eb0ca916e654a87630be6141a2dbc07f056116ce7198e3511ba2a6a206c40d153d16b62a5875d0b19023e192808f0655166654a81e70406194a20dc41b153d160e2c885570b031674159456f8ade2a4a2bec11502ea051a2bcc1ef022a074a0cbc19700d915c605080a3055915b61bd83790559159e1db83bf15510bc654c834905e1158e42f886905650a8e54e87d905462a622acca9b11462d3c45245578b2205742c6452d8432088c57a872c8a57227c54d452983e20ac2293c5b70b722aaa292c9bb136e26d44dc82b30b6216cc55545239d1e26f4748452191b2237c159451f92022ccc481428f845e0a3c555451d91b2235446f82b30a3719bc5554519839a2b1c0e845078ca22a5227fca9d075e2bf41d444fd8496107227dc92b126a2aaa274c5bd0b7e2aaa273c4ef0ad1138e34c869709c31f4415744df8dee1bc4555416d95c605b226ec6fb1555136e18d853309351366202880a85d70bac54c44d599ba33ca269cd2703ea34a2268c5090dbd133e3c688a4899b2a741b784cb87a60e9a264c8a71535131e1b18434898b1eb44f3843689872a741b783d5074d097654b825104ba202225fc9ab16a226ba25ac5d70b9d0cfe1ed833e874f0e9c54e44a3829605c42c9449f9d720b0475d449d95da086224dc7cd120112667078e20890f398c15f8e6488fb3b6c23e448186de101a23fca9907b60baa22cc4591dc911f622c8ee288f726dc4da8aaa869324f41a48a9888f314cc2b5447788222bac203447188e2164a138ca9704e20a0c403447584362ba410b447395261cec298856a88e32c6c2ca446f8f322a6a22ec45d152d11b60c782b284df064413782b288d714b427244698bbe0aca233c199081909be54b826f04e6201a232c68d0b9d118e54f842908691156526845484df06441374461952a0f6c0b5445f8cc21994555445d903a20a4405445b952e20245aa880688b33b7c1618ee088ab17e436c44538b1a2cb42c7445195261cec2988568889f14cc226c93711f9112e0cf8218889306b410282b2888f194459f8652887b21244258aaa886b2a7c0cc843484df09bc1594437953220ec5aa883887fb0ff454d44358832103a177c2ef1531102e2058a9e88672a4c48b853f0ad110c62fb82ae883f2a542fa8650883b0884578821a82d705ac54a4413907a2d444204405909a211c159426184c2255415744038ada2a4a1fdc8c907f50ffe487890715550ff61f388a307f7233415943f98ae22a4a1faca950cb62cec32a437d86c60df451c83ee87e310ac20343ef8f2e26e44bd43ed880e0fae18c831705590fa641f8a9887cf2a6c44f826f11450d06435834087bf) (ReplayFast.packedGroup 6 0x50c56e81488f432a7c21582f88def101437b87a08203040c0808aa890232a7c20d81990819203e54a89e705d9203624482cc9017187c30e82ae8ea31d443b0847a9013155c2c8812f0f79201e1228222900b1b2434e82650b89186630d8619055d200e28486f30db5200624582cc8fff145c2c647fd8222048c34d47f982221a6a3f9ca9b09e228e43ee47ed8a962a4c39b859b09e6245c20147eb82c206b42c947e794721e644bd47e18c3212d23eeca9b0f321e1a3ecca9309ea166c20147cb8a962a4c48884f50b361cec20147c9856610143d186a28f8f26044bf87950bc20aca3e2c95312aa0aba3e1c78f0da111de23b8a968f83142437587bf8dc62cf436f44eb8f1a13aa3dcc9530f7108ee11d8aa88f7b26e44dd82b28a07140c27247bb8f1e13aa170c2e1152505b654a816d02d51ee63c884ea86cf0d941b347b782421a6a3dac37706ea0ab23d9c17502f20ac20cbc08300e6065a3d8c54306fd1ebe4908a9a8f4f243454d47a1887a1bc4202425f84b2097c4d3479d9c7a38a47098e188f0f2a6c486852a8f0b217c54b47839c2e389a3c0cdf51c111dae6e58de08767372c6f3435986b20eca384cd2d1a811a9e6968d468c43140468b460f9a06345a306cd031a3913062608cf2872f0e5c667460b996a333a303c3971991181665a8cc88c0717743078d428bbb16ec3068d2e8b7714043058d188a0314043038d048a0313043018cf489830ef42ee8cde877b0e5c1de8cca872f0ec41cb8cb6894319b40c1862088cb18744aa82b90bea1764232449f8ed61a9a222c93f094110be49f8500869729bc2604279869609e2094c42f025109de2228276859f0b3c38442fd859e311417e85bb18b90ec616783b1093e311a1e5c3cb0c09182630486048eff3a3474c477d9d163a623bdce8d1d2d1de67458e968eef39d474047759cea39fa3b9ce4b078d1dc67188e408edf38bc720476d9c6238fa3b4ce2f1c7d1d967078e228ebf3844710475b9bda38023aacdef1c011d4e6f78e028e9f0c3c6eb430d9a9a0c323a5cd4f06191cd66928d388e4f348c69c471b9a4a34ea38bccfb1a1d002e0058cea8e1f002c6744709988a0ec2167c709059e3072384cc1918650e0e7748382878b3b9c1c143b99dd23bb21d2cee71dd9027e04f8cd286af027c668400b813e002c66a42e586ae32e204fc709074a0f141dc809f05ca3212384c357197919e61ab8cba87073bac1c144599dba1162302cecb0c09184e763867887973a8c1e546099d420f2a1e4ce9f07910f1e72b83c6878739541e144879ca6121c3048e5c890f121c733430f9b320c3a1e0cd9707810ed66ca83b4876736441d9430d9abe0c321cccd5d07310da66ad836886b3355c1ac460f9a56183668a860b9a02181e678860399b6177666383bd872e32ca1d8cc5b05f90e5e2dd85dd077a0ec463e8c59072d17766528ca68b77310c24fcc19185d0bde5d682f687a32eac17b438387a20e0c3018ef687070e0c77f43d187a2127c3018ef4893f0e0c77e43cb87963adc3038eac8797127c76043c987923ad43038eaa8793127c75f43c7878e182473043c7890e39aa1e1c3c30c12397a1e1c4871cd10c3e1e183c7061e369a1e3c60d1b690f0e3058dc287830f041e1830f1b490f0e3068db28783182c6e043b5876a0f041878da2878318346d843b58c1636fa1d9c3b3076a0c3c6d043b58c1a36ba1d9c60b1b790c3618683b30bba35b21d9c60f1af50e661e583990bba35aa1ccc60f1af10da61e483690bba35a21b4c60f1aed0d661e383590bba359a1acc60f1ae90d5e1ab83c3013e32041da4357994a32aa17ec2fd07820ecc1cc8c7e85fb329465442f786d216ec17b835905fa0d5c3094495892a00fc54947079d5e0f7475847059ca2393c4898a9a89af000c33a831d0956135a28ec8dd0a390fb654f842707d91c0e54f842b07d915567198e350b661552275c0010faa1ea43c344e5856e13ac27245e9953623442f445e5952a197c2f2406d856e01cc036426d800209b225ac2b90969149e15b808300d9065e15b81968a4b26d44db85270a491c0615f88d3129d043615c81230219139e549853709cd13162628a9888d70adc23542558ece095218dca9f06360fc2189c00506251bd6336818318ae31542d485a30c4203ec54943118aa21a3c188456b952615ac59183f88ddf23ec59889028dab050c56d8144812f0aec04b46558caa2a5232dc65b1529103e2078a9e880f101c54f441188222a7a369c0070ee9195e32b8a948cb3196454a46d180021e1a366c2c113f10b0e1618a568d9700143e446c990722a62068c0d1152515a62b48a928d8f15ac54946c5914a2a6a35fc8a11535049e2fd8a8f024d1abe4518a9a8d5b204454b46ab901e2a5a209c41315311a8e4218a988d43210454c469f90762a6234ec83d15311a6e15c810c86bb0afc1ae4611857a184234ac2b700d9032e0658a9281ab035454940cd819a2a4a016c2b500590ebe1d78a9c87530ea454e43ad875a2a721d5c3ab1539173e15c85ce85d30ba454c4653900e2a5a22bc809152d0b161628a748813203454b42e785ce2a62004c00914f90e762048a9e86ff0adc27242f58012115a04fc39d013e317c6308c5718aa0b1c17a809f18be31542d18c5685eb2a4c0798c41188a30c417a82c9982a153c60b409f8ca6))) (q (q (ReplayFast.packedGroup 6 0x2b3c10b4a47926619f2522ca9905aa2be41754a43855a15c40164a4189a2240c1594a3b922223ea0c4c231028506160c28189155128b671d8e951c8e3a1c1e18a2b940239ea514c3db02d11ce639c89cf0589289e27a82b28aa7154c2a882ae944b01dc3c34a23823625da510c4ef0f220aba194c32b15f20ca250fc9e1135d24663d58918943b1d6436c4a1b850209fc50cc9b1167626aa357ca9b0d5e1392170c73709f215a203bc07705c1285e4bd8b351301285646f87bd1427000c19b82b0899f2a6c48684ce94231eac3684a0f87b62a62506c111046a072a4e0c53f122e23ea3e1c7d10f852546356811704e60aca422c54510890fc654f81ab07e1250e66b8cd90306062c15845818b361602034c14100d2050a2cac591164e165249fc7cd122e23f2078c4b90b2103be07780f11551047e087811f0d3512f64e98a9680a7014c25e8a98910f2a4c29a84028e0f1f3454b40f3858e0ec40798c408c37151c30d84b310011c1615e82b28c0f2a6c4a886be89831c1c6618a93127e30b43038a9509aa262c26043d187a21c144e08dff1c1a37e44a142e58e0e331454a8cb112560b946668ce08ddb0f4438289c10dd91dce1e888868cf31c143b944878e0a121a2eec7070cf10d6644d8358876b226c1da42f78e0e0bdc2ee8d468783226c1e0474f91361d3a1abc70706ad282e38382e4872f0bdc3838396813f1c1c04f46218e0e0bdc31045bb8e0e0bdc2dd4a0985ee1c1c30346038e0e0bdc3014a0785ee1c1c2ee8d40940b1c1c17b84c0877b1c1c17b83bc87631c1c17b83b0858f1c1c17b82c68a031c1c17b85011a391c5e00587168c130f4430443cb87a20f2a1e4c3d107911dde4e087768eeb27043ba43c38e0a0f0a1e3c7051c9a0f1a501c9c11ce128064e08e7293ff049434d49fd81ba12ac2c149fb85661ef43d189ac84bf1a5c34c8a950eae17e412f82af101603d417649f992460b124f4c9e9074d02461998091056127de54e83db074d27d654c84b913ce1b2219ccd27040234a2199c33306722aa24f9c22d0431119e54f842b08cd168e62b85a318a927c6122821e93df0ea458483aa93bf01dc29549dd8fa6243447d49db80ea07c40e949d99bba37fc4ebcde5139b37146e749c99bf637143b549bf88b2184c23e89be938f1b6c5a186d8938b1d6434c82ce8e1f0d2449b82e685e30a04178400b8e0e1c3c005892b1985002e1ab800a938339b44ab8e6e8e0f31e408d8c7a87a31c1c54e42f7952e0bdc49f8a93092e0f424dfceef0705215e42b8a9a934b1514287837e8a93152425888009317199c658498380620eec08c81408b8f2a542f6866d0cb10116022802f005910c628485c70db212cc21844fd813a13f24b9c54909620b32079cc5701e63152134c269135d25c649b8a9881d304d407482ae92db15142a482ae8f272a6c3c98a968097012c4b4c0310059258607480e70b19257e2c981050b191f1e54b82b30f8e1e5414186ac92bb2a4c2ce848f10b22c84363495b8b3e1684555485990b22a4a4acc59b0a12165a4a8cb230991253e15984ad0b0525362cd85090b25252e54b86ab0d5a125c4ea81409293143c235426b8c8e09ac22b49478a2a114a223c447152901ee03d806e84d309a44d345a78b4e16945554945953a0eec1d449439c161bb670f8e2b0dd9250654b840505661e5435648bb91761ab23c4c3030561197e12282168b97197c159458f8f121b420a5c1710296163a268cd270df234a217ec4050b961342167c50f0db10b1e16782c705f924fe1e8803f05ed24f66e78de492633a3c4e48e909257335c0be8cd8925338cc19e8e34924f2a542f789af041e1962492c6fd0565041e54a82ed0bf2041a490ccd70cea336248eccff1a0d246e54a85ed0cb2082c371491985020cba489ca950bda1b841058658921f0584159490b8232072a380c1ad0de610f43808aaa9207349c37e8d288a4338cc2908e3491d71fc429546af82c6052c35748e1836a063c35741f78dbe07dc36c43e3952a17b4371820b0c9106a626481910a55069e1f18a94833b069c0d482ac8337066c0ce82ac919f12b434e488f99ae19b466c4107820e1962376c7710f3a1dcc72387750786223a373c6e70dd91e4e3c986ad04e6132245dcb190d5522ce3cc88a78bc226ec4bb48a58dd2206207fc4f1055d03ee62b8c5501f603fc15848a38b9e0aba376c6ed1555228670e889f9c5638ea44ec1310212196a037c06f0d29171606e80d70212171244dcd8b0f363632447c7791ce6221c445ce7b11133a1c74a48878c120f2422c8613074a11f41e244fd846213f2442c6eb056522061268aa890fb341c68d487b953a0f541d344c58972131243aca93152e123c323883d025e2c842b7486f92f2081c4c0486d840a25da242c4850599084e2f686e90dc107e610981f90dc121963cc811788ae045c3564859891e16742b7485787f60acc3c986c490ab2a741dd84fe8a17166c285859290a72a6c3cc8a390a55210e4218a9c90a32a5c24989d308ad2116288837e8e8b2a4c48f8493152613e43a2856890870f6c1d348418bf2145452686d8907f2a6c27b87dc907b04bc08b86c689e72a4c2cd84f3080520ee3de87c68f371e6c54d483987ba0f6c364482f855e202c166482d8dc21b7c2f68509080920662f886e0902f145c040858c902b) (ReplayFast.packedGroup 6 0xaba5bcc3630e691afe54d85bf16ba1afa1d8c5a307612dde54b84890fa6245c3554b759642194a5b9ca9d06c610fc42a4b719536243426445498fa61522510c515118923de24486aa8f6b23c447b858c8c0f2a6c3038a210ab104363da810c96a726b45a989ae96df046c08c897890831d8c4204b6d8456067c10c4705866e23643824b6b807e1aaa5b4c4b716cf14f44064afb86d234c46a246f18de21842035c06b056119be33786d29137046c0a043998cda19221b4c89b06d10c3644d871b1a420c3469a874f1a921d6c1cc849915721da46f486791bfa1de47068afb0ee50d6644d835896c7226c1cc474b91361d2a5afc89b06192416299891712092d562f085808e0b1c14158477f9d060f04743877f0ee6148c74a4805953224dc402418b806e062c0c44b4f833e08b456e4b4b887e197a5a4c7630bf214244e34b4790f22a6a271c7d309c52d1601d803d06490156197805506492d0e115880691172a4c48f84930ad11d7e6e78deb0bfe1d4c706875f1c3a1da471586791c761de4560888b0ee517fe6f585fe968314c439b872c967f24dc2a5890d11f902060d28319010201b259cc63b1c49247669a85db0c86247244ac191112a224c4a84acf89622c1232fc9f1159e197a59acb2d16ca2c8a48dc91b1656244a598c75715220abc2f986e283d72a5425c875d03d52cbe2698d30965b225c44a8976964f1f5c25b86c89647225c44a89789643275454b49a7934e2d944d44b1f921a1f3428f4b1392662c4a58cc7630bf21b923c4cdf11be603643c44b1593c22aaa589c96d055e1f4c480473d921a2c4a398c7310e7a2aaa1fec3fd1535289e00282b287fb289c1fe4ae989622b8a464ca9b11922ba2589c92f093507ce0f981ed15512c466f885631be52c3e2fb85ce9137354c11c8d50813f226c04f8ae71999027e04f8ce495cf335c66c8cc515ce330a586ce071c0a21e454d4b058a762032581c5e30f322bfe4bb8b6512f11e9e54c827b065e024c17745af8b5216bc15943e187c20e9a043c1cb010e073209dc13b038e0aba2a3c03f046a0522015c02b0291150e54b87a70d59131e1ee83d3135d11d63b3875908e90dfe28a895e82f725ec5a6897e82ef131c54f40978a86151c157405b82f605dc554405789de0dfa020c05700b6010404b4afb9c3a3a547158e871c762b045154af99962182c6708ce31256330c302449d893a086a51dc2cb14752bde53f8a3b15350026525800895eb293c21389a695e71e3416586d095e304540c1814695df2a5425c8ae2900f064c40347839c6e38e431d8e250f052bb6116857104312ba63cb86068b37166c5494ae3952a1d8c176459b89ea166c2b749479276251a570cd2703fa34a256fc41b03952b7610c8ad3043d1cd654f841914f11c6e39a871b1a4e34a468f8af31a252b6621f856d080d2b5e36381710ad12806116898f833e088a14ac979052a25f2433cc4105920b1a401cdf11be6219c54b477795321f0420984050dee17c43708999132610da380c6fb0e011d463a888088eeb262423d87bd131e200a1e3c3c70eed0ed61e3877486d30da41da435786ae339244dc09f19cd1dde50087768783280473e430f8782226c1878dd895ab0f046ea4ab98782374a1e1ce49078527b654d85210ce619bc2aa43e187ba2a720d3c3e1153227b40d347c98f922a624fec0db15711e2e3cf878a8c2f0d2456645498c2e152204dc0db13f9012e04d804a954f1a3c27887b089d721cc27547bb92a61eea316c62d152d01260248aa6908b220c4224ad1814625a23dcc8730f712a2e220841b08190d4e03b835284eb1e6c54582748c171774305441d8ece1d6420e4acd922214cc47f4acb88862a72529c68714a52b2623d85250e82100a563c37106e60ab2562ca9f0ada0e72561c48f0d5515063cc8a96814b240428f821b0a8202945494ac19c8e0f0a55fc04d00592aee2f98685156d02ae04e80ab07be2a4a55cc7bd0bc225ea55bc5d90b9d2ad64dc87a513552ace13482b288d713bc2354a37946e0b12558c12d020a196a1b6c22d039d0dae1b5836d0559294e2788a5287bf24441ef4aaf814e02a41564aad8f32214233cc6790ee92a9e04d8968954b2a145438aa889770ef450284d51256330a029c05309762a52551c911153501060208043039d280e3ea87d7152118a671b848794063914243405d94b618a202dc05b00be073a02bc05700ba073a550ca9308062c542b745cb8cc6172a548c6990d2e0aba547c021003e03ec2d18a92951b29fc1a6890d15352a2651982c4950f37c42e48df28f171f143c586d0950b37cc6f8830515072a642ba8a96950337c457f8df2860f0c141838aa88b9317241838a9886430c847124a7f90f22a6a53ec9c109c31f4c2704a7b80a22a5253cca9f073a2c042074a77953224dc53ac4b90d3928a65148a9494e724dc2c646dd8dbe2ce436e40f381e6150460b82c71882168c04e8c2b076103ce5498c2d0a9e305c0794a6f81260ac202cc1cb00b20742536cd130c86299e68d8d3094cb15c45494a61952630b40794a5f8792222e500888a8bff17fc4ec4a5b921a2a5a294c1ef0a51296654a85ef13ce19245a08656809f2a54027875d0c91295e2ef897894ab21fc44182ae94a7220c289837e94a3349c69486330dfe2aaa2edcd370bb6344c68d4a49843e)) (q (ReplayFast.packedGroup 6 0x316e0d181a50559017e4a482c88087010c02f8328924f1ecc493805a98b300fc22b4b238f3224344298a390d7a2c8c5b846878d0e2692629ce331c6a300419d83350309314634c894895b717c44dd85e10dd218420e6c1cd15b6073a627c4d51a11313662085a30a01218e26a860e900737c46f9880310c62aaa625cc251a62135419c8942989338cc71a89290e09311e3b283d097cf14245f3470591be1c12622cdf9178a3862181cdf1060637ca621c4ab0c9130fe0838888987b1ef44d64c3b84ae30e60028a40986f335c66c894305762faa61ace251a3e24746a48b631572346c69887551bd235146fe8369177e373c3b28c339bca0f42618cc410b162b8a612cd091775243e4878a949777344c5368d1b177516de7128e1f18490cae197832b04f616da617cd4506d130a626a8d091a35309e6158a931882168c3104c259c561dc43ce867915821de45158e871d2a0f242654b0d95261cdc5864ab388421054206492788420152301c60306b122264938ab28ee71de451588890ee52f86583896b17c1308e247864698432a7c1b587348f07386c7148e130f05307e2fb8ab6812f025c15784b305993076259855684db09b41564c1b882a073a60cc78d1421099e13382630991305e20a841715511236246859d0ad5163e3cf858e981b2fd4606469f895a20f434f42258482089410f4c158b0215aa609c7990b7d302634c8c089823056c36a4bf9967a2fe25fdccc317f62a52607c937120130365fc894e8217042c2014c0b85fe101a604c51300ad2fee5048bfa980f04dc1574c05847e088a5d8c4f9176105660ac86d49807247c3cc8456980324a41588bff9c660cdc71a4bfd83462f72487c9130c0209a448786d897f713544c584ba939337746e88de513912fe606e80e117c5253e4a6894e97ef03744a74a139c6638d44948a130a412fd606d80df17c52526277894897e71e5c5cd4bf18c1e250c26a4bef952a19b452c43fd91920ff25f6c4ab05652fae336867505652fa61fc8a9697cf038406f85810b2e2c744a642579a4e07f4694425583a601c4033812984aa049c094825697cb160404d84ab16532ca42cb4be38f7a26c425f87a30be20aca5f0ca4f097d2f7e2fd8bdd82221a6a32ac105025a19521f3c3e70b011a76259869c91c30f9c47082b295432a842b7849702812f6e259859487d30fa41594bd9926e136a5ebce33066a38d25eac53d091215a25e9c26713592f4624782b2979f089c120821e979b12cc4064bcb8cea050a5e4c1070565184e089864884db0fac136447d8c2611f25e3c91110d62eb62998ba5926624025c7c86b12662b32586c4f90e8a2ee40a04a61974a2e3a164c2c914c11d7e5868bad0ebd1dfe5d6877e89772e9416484ba861b2c345d6830c87a32c345d683d089830b245d284c08ddb2eb43764773975a1dca3c0cb0d0f010bde1648ba505ed1d96586876489332c3424c439785920e5a310c2c9174a18822ddc2c9174a16ea504c2c91411180e1648ba50c05281e1648ba5140d28161648ba514090ef616483bc858f0b2416344d5974a1352280cba50592140238bcba50e2d002e5d2800b19f6344222ccbad08b111f65d6847c978b2c347054bc3974a33e25e0cba519ed2efe5868e0c9773247c24b85689763247c42943e995321e8c3e48b1d07d126fe2f789bb16a522163748884913314c449d850b129d132e5d683cb137d0e562698d12837f2a6c3cc81bf055e0b2c09b87dc837f06fc0ef897886e32a7c17c81a307d5048e10a8bb906e2048c15184cb1539069e0038aa8824b25ec44c89a482470dc45dc827f013a028c108820d042a08242a68bb10e3a1ca439281a7153e0fb453c8a9d1642109c20d838707a6101c54d8b47152e24343cc81250fba02942648bbd0bf6048c54a841b16421e4c54b8a9b0f32045c0d482b309920e1c59a839504062efa5d8c3710422085454b8bb0977f161432d4bbd8d36046c59a4bbb9a6633fc307437186e22a725dccbb906e22a725dcc21504222a6449b8a9f084e101c54d8b47163e2a5a5dbcba50592282449584d4894b129424246a78d4e0da25d9c937163d2ec654f842717662a6a0d3c71d0e522a7427f83af07522a640d383d5054624dc54a84b9100926361a48933064d0e565908a9b152e17e436c898d133a0e1620d83870f322602092c41b024a27fc1ca838517612ed649b80f085eb0d1417a4bb3921a1bbc53f8406976326f43cc8a2286e7143c3ea437186e60dc42b848058aae20125d7c79916e12a066ed8a811bb92eb676b8a4f1db12eae69085da9753202c3ae872c87f3100c58b83f883fb08040fe82b0974f067c39a4ba599da06846774ba392ae13fa3c2cdf10f0a37ca583ca9f160e101a3d7c7af152d23de54b891f11ed2e8625083f4973f23cc47484c8973b28ac74347d58faa1f5c1574b9b937226025ccc70906b1091e1238aaf042d149e156857107d6149a5cbc53d122e1f4c47e4b958f460fa25c9c265050628625c8c2a3101a2a5a5c7c2c912862a3c25d4b8d848e08c404e843f04450a16133828514312e2e59083aa97131f34151884315312e1e1648c410b460ef21d8c2c907622982597cd091a362cba5c2c90d05961bba5c1cab91bd12e0654d891f09f216fa5bfc7251a792df603b81ca96f7020c1924b07960e1032347c68d0d1e) (ReplayFast.packedGroup 6 0xea45908cf30f061e64499850b01361ef44c08cf10f8933ce7128cf309a60c0c5f08e2b0ee21e7433c8ac1192e3b12679ce771962282c04f8cc3199a0ec43028bc11a1a341c69085db14de2ae4005871b08b237ac3a98765152a344c5f48ca917c238ac3b8879d0cf22b0464b8ec499e313bc3ee4783883629e23c0c93712011dfe71285231d06330c54a8d1317d237446f283d11d89121e6588a0b013e002c685871b1a3e34d43a7875b16c62ae46f48dfd0eca12ec30786a71b9e37946338be11c561dc43ce8ac1078e1dfc24387830f021dac301816719df0bfc118822299db202c15784b70eae0bb23c8c791142133ae34188850d8133a62e985ce992308ac6484ce7820e243a0e0c1c503820502641c2f9149e17e44d343c588360e721d2c3a507892fe65fc8c8299cb13e4442822b11361b02671c37b06f234246428aaf16d933863d289a699bf250c636437386e629ca343c42b0d0d337663e8e2a99232abc3484c6b833e08ac5578c90861b32c4505809f19fe342c6838d210bb629bc55c8de900161c6c3a7875b09320f441868de512522ffc6e7894318d5336e16383b118e6310461580810ad933566898e771782341c48e8d1b0e9e312c3ad8b631143126455c87691bd219e46fe88a1192d334e213837107d933464df893316a60da428587bc999f24cc64c46558caa0aca109c6e31656084a665c20f12ed332637b86e094db29b461745af98ae16bc62a46698cd219ac5554cc79526247c24482e096fb106c5be4cc187260e342034be98c1e2e6419c8be8997f08c46484cbd858e181265dcde918fb37f45e14c6b985e13546564c4b98fa312c69884d5000a31aa65ccc57020231525a0c6831681251e25c8763128d32de0b3821e830b0cf419a8184996b37146544cb3809602041364ca7925e2c7a181ccc3152a32c46338ca90f0a0c0c6534caf887e2a72021c043094132b667f8d070c1a31f2655ce2d1c75061e66b818719b132a61d98c67178a15d46ee876a994f30dc2dd8b9886b333fc2dd8b99072a0d62592c90d16e22c943624c09827a276a29bc53718112fa66588b9906b2240c5bdcb7b19ad2f3674789bd1d212efe66b8beb19b12bce2b88b8f152504360d8801302191e2e3e880d315e514be3e7852f17991d2e06380cf0f150c3e3a5830e96bf2d7c187474f8e961d3a22ccb5f0e9d0ee622c83b8874b11641d24765977e1d925f0cbbf1c3d2f0e5df8e1c86af0d5c5e1409f813e2f0a5b1cd4b16c52f066718bc097b325945f04aa195422a4a293cbe9152506760ce85269723245c5ec453d8a7a2e4256ccad9153d2ace5598a9e891b12345494bd597aa2a4a5c6c1ab17192ee65dc8a9296d31f4c5b4438593aa0e12567c61f159d329654b8b210f32116a593cb271531307e4ab8443075d27f606f89fc854b0a8c15246a583421a923edc2a30fb528de3a38a3689e321dc2784bb192aa307a5b3cbb115350fe61fc8a92965f1f4c5b340818132020230dc7cf0c351f8634b89550bee1f821a8c05306a10d5608d83548f071e0c54d413b965e309207bc0f70275328e4d489c30879144e34c85130eae1152645c4ab0b21129e0d280730395121625384849837315c62a8c8b01f52a260cc8c5718aa040c08081f31835287628a8a1c940f2a4c29287bd09ea0fe2491c92315110d66503835899431cfc399847a946f248c51b4c9f9522115264ec6830e59326e69886a68d970fec3de86cb05652f9608d81ca86d303745f242f785ee0da2170c2e115250dae20c836b0739326628a8a4d129a164c4af87bd16a626c42f887a50b01087e115819f043d2ca62c08b290b05242e20c890a992f3a0c73b85230ee5325646686c4992713543064ac995922a4a460c4b10a0d22fe46088bf134d22c645888b5134d1b2e3d287970d95271e52685150ec617e44e34abd807e0502450cbbf11422b020d3cbd7034e1552475c7f511d505160a38abd02890b961728bc098e30a0402a4af995f22f025e2cdfb178927263218d30806b00d41974709880a29da2dbc9d9177e2a6471285b707a22f143c283030e122722631c4d518e23362376cc5718aa318c07d45b79c4a16dc22086ec830b06141584c918496088a553c50f154d323e3e088a50565311e5df8c46825b04b40828648991b0af43c44c71996231c2645c0050b5d205640a8149023625e2644c48f17c5321e28b86e2990b30ac5498cb11882168c25d4c8381ca037407089fa98d30f047434227844e088a384c359186e218c3844c1f8d0a307a530cc2b196231a426a800514c115a609886488217042c2b44c81952a331449585ba90cf219c1d884fd185531766588a95198a24ac62e4c7f8ae20d6a63acde518cd00be01786d48207315c0818c5481b3036463a4c7d984a134c6984c7b96be1d3c61a4c799c6638d463bc33506762aa2619ca991bb615d46194ba7974e2a7a63ace251be237cc3c2830310d230dc26a8c251a8a0da4624875e98e7219c1d8804b1855059e6628167198531c626a84bb0dea335a637c037029129be6a48b628e0b0cf438242c98592181201ac055006a29ba636cce1178131ae4908a4098d330ac5498cb109aa12ec44785b496f7128466c468786322dea278c4f10d0d319e6fc8bc498cb315c62a80fb11b2318e15e85ae98c314142724c5f863a1ef262ec60509a9)))) (q (q (ReplayFast.packedGroup 6 0x1c7c1f1866a89d333fc54a87570e5213a2598ca99152a2a745498a970f320f744668be5149e2a2c1f586c5056a2a445988c5112dd04b654a8757121a2a4c29f87990fba06a4567857f0b16339c571812d0e961c443354c19990a384c2d18c41147e37746618cb10762181454a8a0b199a2f046838d131a36312c04f8d0d1a42002c38d8d030c6613445708803142633546e24bef952632845034831952630f454a85f90eae3064388880b09ce0fe45dc848f0a4a1b544fd89ad10622fba60cca950bf2306261eca950bf21d5c27a84ef101630664078107106230f25e8ca950bf21d5c54983dd098e09a45f289bb0a4a13d4159848f020e1c442b545b79cee389471587710cf2325c2db8ac109a22b845098e3a8cd72f442b544e9998632c41d88605152a2efc26a85f9020e196452082b31a0619ac62b84e918a92f9654a85f90eae2a4c1ee84c70a4a15bc293848f0e1a1c4448748cd88362a542fc875700ee13d4277880b020e22245278a8b07d60ad454882af04562f942e746579962282c6618ccd18560ec43028bc119fe341c54a8d131a36312c54e83dd152e24341818a930a7e010c28f89c1080221647128ec51c863a6c3cc8caf1a2a2a7454b890d06062a4c021851f138232bc6078a950bf20f744868a930a7e2974531879915322bf446681a91832254c42a84ff0cae2c843888d0f130134566208c850b46303c6288acf153223343e28e130fba06a4673874b10aa13fc6818b21022e2902673ca9119cd344659086ac9a1f045c5034d0594f231c427f4cf3840605ea638cb21070a26ec44a4c19952a1d5c3ee84ef1016162c1764ad3964217f2466c19f0f0522a627a88cd11512a864a98c1890b32a4c54a85130eae29342fc89a70f4a1eac45e880b08aa1b6c083865915221c34105848915ae0aca200ca97121a2a4c54e83d31532010c607412d952a17b42cc8649041e05ea021ca9306062a5454b87d30fa2010c2328c51055d010e54e8a970f9a2a641e98a9306061e641ee8caf00862a7454b87cd15320f4c1818a930f320f74657812d08020e6c1bd83790f9a2a641e983dd10b22a840cc8c909543255c3e887d3152614fc54a84e3166231444b74859952631c448687990d8910063c3895719e504b6549879915a61e1c3e68a990fa21f4c1518a95121a1e6427a84ef10161f1415785f50cad010e687895706c634141cd895715261f3454c83d3121a0f745178a33025a106c4ab8a950eba1f443e9853f00ee13d4277880b055e17d420f8cd10cb212ac4448a4f12ae1f3454c84e304562c3c08d81cb0392051c2008042825b21642ac8c510fa21f4c1578a9510162a4c29f890d09c604b41158b0f02362a82682cd050f0d343e54987991a1e067c3c14d0f9a021e1a682ca950eba1f443e9890d09ea13bc40582af0bea107c25587bd135a05ec2e982670565340e73b8cb11416027c66683b10c0a2f046868d071a42176c005871b16c60c3c6ee860f0d4e2b546f4875313b212645e18e2b0ee219e464b8ac11c761e744948bff199e250c3014859921a2a4c29f8859152a1d743e887d309c617e4628880b055e08ac4878659161e292c08d8aa1028e19dc4ad4d018fa613bc3e28cf297e308ac0e545b79cee3a0c6ee85b7192e37945608dd11c762e644948bff17e133ce27a87d10fa624342718ce7952a17e43ab84ef10160abc58781070ba61ef41598267135904b60d787cd15320f4c3e887d30a7e2a541ee84e30eae17e4096896f0f7a015c36b84c692df2a542fc875710160abc587810712de2f4e2e98bd305652cc60da816318c22cc2667cdd119523712638c9570f9a2a643e887d3152a01dc27a84ef10160abc6388a950fa21f4c27782af0bea202c5a9896f09c6173a638c347152a17d420d895709c61d5c58781070cb208ac08d896f1112051c0e589ad149e12842008c7095a7067c3c1465790aa0ea459089810f7a123c32981090262195a3bfc5130f8a1f4454a851309c61d5c2fc8a4d1016339a181ca9d152e2434657830305462bf467d8a9886072a745498a97195e2d9c6588a0b013e002c6618ccd18560ec43028bc11a1a1c6c69e8dc508b2390c74d8a93121a33fc5b6821f1a0e153c5698d210bb631046428a6f0b4632b455c8c2f1b9e37ac2ff87530eca1dfc69e8cb11416027c6618ccd076218145e08d0d19fe341c69085db14de2ae4005871b08b232b46178dcf1bd61d4c2ff876516da087c56985a318821d9c2a78e431d360f743e987cd153237741e98b731bca39dc6798957199e389468084d306062f8471587710f3a19e45608c971d89340673b8cb11416027c6618ccd076218145e08d0d1a0e34842ed8a6f1572002c38d84591bd61d4c3b285a318822a546898be919522f8471587710f3a19e45608c971d891dfe4808bc7126e389454c8ddd07a62dcc6f28e770efe134c1818be11c561dc43ce86791582325c7624cfd80ca04a267dcb6d0f03153c3c04cf98f8a260267bc2af0f8a17644bc4cf596da2b4c10f4c0f8a66303a3bfc5231d0637746618cb10762181454a8d130efe37c46f9878510d229042db8ec499e72dcc73b8d3d1962282c6618ccd076218145e08cad185e373c6f2809f1a1a33fc6838d210bb629bc55c800b0e3611646f587530bfe1d945b6821f15a6168c62087670a9e067c7218e9b152a) (q (ReplayFast.packedGroup 6 0x84a236ca950bf2041c2bf8a3f11110a2e2b6826c825b33b454a40b98d5e1c3401882b70ad9017e145858c805f2a742678e9b00862a5c65780b900be00bc49b8b1e805f0e6c1d183dd15320f341eb837906f62a642a58ddd06c6255c7628a950eae390c2fc8cc3121a1e646588e13025a389466d860504aa3104004802f152a32c45058cc3199a384c260819f09c61f443e98d131962282c04f8bc11a1a347c005871b06c6255c76287570bf208d420d8a3919fe11b42b6803105b2121463089a50a1e01dc44b86e31b8a073471a86f916223352260c4e30fa21f4c54a875700120d8c4ab85f9046a24343cc8baf0352130415b89c50ada28fc01882d9028605ec4bc89b50f7a273c3f487e309ad00be377851f14ba0d24496858b005e162c6618e2506c60dec1bc8957152a1d5c3cc8a2f0ad21d2c368866b0e5215fa2b4ccb1141633345e08d13147233fc6838d1b189628bc20d836312ae1d5c2fc82350f322a44236856d00620b642428c510a1e30b43718c630cae18cc10e8c571a0500be5d781a90d5e00c45b582ad07d609cc15b870d0da215a4017405f80be02e454b8937163d15a625585688e1b2a4426046af846a2a5416c814302f60fbc5f58c430f7919ae54a87570bf2035c3ba89af149e19ac01882ad07d60694545466b952a1d5c2fc823505b2050c32b85a50de619c436987110cb1195e23d8aab139625f22c5ca950eae187c25882ec89832a543ab85f910160abc24281070669121640588a288db0adc253880b055e046c2e7425580960204156405f953a2a6457e83d7079a377426780b91d8a2a543ab8e431d36010c6588cc3152e24343cc83dd195e384c2a5812d1c4a11b47128ddd15322a543ab8cc30fa61f44271805f09fe067c1dd83bf1882384c7628e9b121a1e643c18a79175e1f740d484151a0232e461684c104a911b628f88fb08da2a543ab8235198624343cc80811966003c0d18111184213fc3c18a7916422ebc3ee8c7118b2115c44a8b3512a605242cc85c701ce1c7c02f446d98820b1c302846d033e1e0a236cbaf0fba06a427f8b210776115c3c98b35112a157c5df8599185a13542bd8c5704a900265318939001109566588a0b19863334163860517823094689809f1a1a347c005871b1bba2a545908b351b8a1af467f8d0309a22b8412a405f9c263b1474d85f9046a344c6588a0b199a24343cc809f0016020465982b9001e068c088869b055e308427f87831b8a1fcc02f86af164228945d787dd19fe074c3028b350266342c03386e30e36347c10282559622284c66a412d952a1d5c2fc890d025a293412a851f134e187c24288bd0f4a22b432c86db0ab2082c2364255952a1d5c2fc890d025a293428f8aa1134e22f464f40b9899e010c54b890d153a32bc5b68cf50146028410f858b017215b40cf8b7309fe2c842b682350f321e0c1368a25175e1f74088869b166a1af412a458b95321f3467d452780e204a2274cb2b0dc5133e54e83d3152e2a64657890d0f9a33ec49b8b1e88031f143e182ae87c71ef419a817a80071ef450a800306550cd63de85f517a500be140836312ae2a542fc87990f7a0acc4d78a4f147e292c48c802f1566103420d8417175e260446a83351396273c5548007155500be192851700aa0af40d081a507c615b402982ef0f4e00d401782b086071ef43e289ae850f2c8422b41ef89ea3252096c7d30efe2a52021ca93152e2d9c5498a97008624346078a9d06062a4c54b8043138204b40cc842b08022974531890d0a3e390c29f8e9b152a1e641ee8caf0eae17e42c5895706f60e6c143837b06f2255c54a85f9117e38943ab8ddd0332384c21581771cee134c6588a0b013e330c6668c2b076218145e08d0d19fe341c69085db1d8a29745318a930a7e002c38d807709ea133c3a58bbf09aa32b45b1830f09d201dc6ee8a991cee106c44b8e35039a07bc0f887890eb612643b48679192e2b0471d8e2b178637f46f48ab91b8913a62748199192113a662085a30b761a9c56a8de90ea6276424c8bc31c561dc433c8c97158238ec11587290e2a15e40838659140e33cc50944cf89ea2a5448688cd159e339a143c7870d8a28bc408828707d60ad4267874b09d215fc38883f917721b545f5857b0c91133e54a85f915262a4432b8a91152606bc630856f0a4e202c15784970472133a32bcc5112dd162e54a8a990f061f74277858b159e1f122c5c7830fba34145d745898f32103c3c18baf0fba13bc1d48ad30f8a31c22bfca950bf2041c32c8669056513a65498a95035e15bc29384970e661c4436a867b0cee1962267c89b0b9d04b6200830315262a5c02189c114ba298c486851f0a7e2a5454e83dd0eae17e432b8957073604b43dd8c3d106215640d781b502c6149c38686e2825b2a7432b836312ae30ac67f83dd152e24341818a930a7e010c28f89c1080221647128ec514ba298c7218e9b195e2a645e88c19153a2a5c48683031526010c4e084010cae255c1b183dd0a3e04b40cf804308022a5c4868303152614fc72189c10a3e298c52e8a9d07ba216432b895706f60d8c598874b145e389474d8caf099e225c2bf858b0a4e1c4457144cf9c26330c6588c2b0762181454a8a0b199a2f0467f8d071a26346c62587571d8a29745318a930a7e133c27a84e9186216242bf858b0e22) (ReplayFast.packedGroup 6 0x17e44f5875710ee21cc4058659020e38946588a0b19863334689809f0016243c52782f90736336c57886051782343468f871b1062377401782cb099e37c416882d290632a544f58aee8ee309a406c8a9513d621dc439880b15de2a62267ca9f033e2a542fc8757101619640838ec5121e12145278203160e14847098cd508ca33fa171c2390462133c5ea42df952a17e408386d910621b8206cca9d0ee2330c6588a9f087e33d462082c70c0a2a54386826910f2282c666887310ee2d7472180d883e30ae416540d996e6148c73b8e9b1d8a10fc5b6854f15fa34f46898cb11416027c5e08d0d1a3e16245378dc515722a5c005871b061e33d44208e25043e1d9c620819f13d63a0c0f8895706f20dec2b88a9314c204ec6178dcf0bfe37ac3a9876505be37746f283d11c2603620f8ca970f32148c74d8ec51a7a344c6588a0b013e2f046868d1f0b1229bc6e28ab900161c6c1878e251d0613fc64183c51642384c42c8ddd1bd21d4c24c80d907a237946e78c2f0d6a04ec0f88c2d18c50b7e4f582e3126e303452782de90b32a5c3e6881f0d591dc669e8a951962282c6618ccd1a26027c54f843f19ea310416386051782343468f858914de371455c8a970e1a087c3b389eb0bf22a646ed84b90aea37a43248dfd152e2a642ba843f19ea12e46ed8dc51082389410f876704562db469e8d130a9e24dc3e68ec50d92155c74d87a31c861dc23ffcbd505950b7e16f84b90ffe0c92418c16103f11dc66588a0b013e002c686871b08b21d6c3b28bbf17d6135409d8c2f1b9e37946338be11c561dc43ce8ac1078e325c1dd88058232051a3f1c9030f270ce45bd45b99bd237943c9404395322a543ab854b097216e41b980428f77316406a41a79c6a0cec0d347a78f120aec58847938bfe311a3bfca97123e122422d470d953e1c3421f8a9c85a737c43c482d300a91d2e12d82ae8e1b1c345848a9c8e1b2a7c134842710f20be235ecaa519ba38ea2c4c91d0b12248463646bb92b6165a35accff1a262f0443e8c4a8b1334d461c85888cdf1f3454b45b5846a259408c8abd08b509a60018a9e83f326bc13481f9056516ae0cd8aec8b4b12e453945899a6a247419c8cde8ad3142437143b99882318a1c1c3b9070509b617f826c89af244460744cf89f22a4a262c2a30751130654c893b098912de32186a6878712dc58243b5838a051a1b4c1a912a2132219bc0db06d1061619b818482ef344c61583b10c0a13543078a930d4e05dc17b4159806205644b44049810201242b6433d953210143e484ad0825000e6578a9d152e243400183db15321f3467d8937163d01fe2ba8cb11416027c0058cff1a161c6c68f892b0762182c636891d0e9e1d6c6838d1b1d8a3a6c1d4807f077e0eec426884b108e32e40d38e77148212ec698860f16c61a9c55c8dcf0bfe37943b28c670ed22f84715879d076a325c1e18e371c52384c70c42dd833e09b604e8cbe83e30ea44a28b2115a633da0e7c9cb136a26020dcc98102f6272c2e9895b17b60aba0dbc1b9036e2c320bbc4d10b6902e6399840280ff0ea4688404f8bf224344058b690f8a0abc54885cf0456046c0a38149092e3292021ca99152a1d7449b8804805f2a543ae88c0800700bc0218a97121a32bc0018a990f9a135c49b851e800732bc54e8a97152a010c0178003033228e44868799164a1fcc429883f0d7a1aec35a804f12ae0de41bd836306fa27f459187e715da0acc4e589cf136e11942a5875d09c223ec28f8a63125a11ec18e866e809f13fc42a8b211669000e0178043152e2434657870d195e2a7454b8043005e07c413683d71c8610ac0cc8235098224343cc83dd02ee013c20d8417082a28945d781a90af2073c4ab839b07ee02e41a4833d00fe020c2b6803105b2000c0bd40b9952a1d744ab890d0a3e1f4c3e885f90171073e11a81990f3228941eb83cd151224340d487dd175e10ac0bb8e771c263b1457e8e251962282c04f800b19fe342c38d84d31d36148c7418cc3199a2a541ee84ff164215a459a8dc518da046c68381d31a42176c0f9874f17ae2e3462082c70c0a13546568b6315721d7c35385bb185a34042c4404f995e2a74017842b02ee066454b804304da2bf411a8a95121a1e641ee8a7908ce255c1bc837b07360fac12a803105b201a436a804f01460764500404f839e01dc03a8a250d8a28bc51984cf125a24e432b867101462a543ae854b008a25a4158805305ba013c00283370bde263428b85970b561692267c54b0062133c36a470d95321f3426b89370a3d1b4656a8de8867b0ca4047833d05620614357c0370da916962d282b2899f2a543ae867d0e522b440298557174107c654e8caf152e010c01784cf15322bf40cc84c1152a24343cc83dd0d5e24cc215826d0a961d7447f86d10ab2132403b84a308361e0c5458a0d039a0e6c1f581f100621c3425086d48e1b1ca4568805307e91b4645888b70bde257c1fd426d833208d43cc8b6d0722028c050856d04da1e0c0888bfd144a07540e944cf994e133a357c02f033213040218a97153a0f746578cf5194e2a6457e8081009615b4659878317fa2ebc2fd88b08cd732345884569846a335c66c813d13b6128226bc2310f021272267c231093a153c39e44c1952e2a741e98a99195e24343e68cfb126e2c7a109c5ed0dd2))) (q (q (ReplayFast.packedGroup 6 0x46c253808704750f0e21282f4876b068c0d28688873f28e467b42d585021eb416a439d921a1384480439b8eb20bea16ec43f013a0b721c5c3db074d0c3649683fe85c72a4c29f873b0f9612343de42dd84962802166cd3116c50afe37c8a2703f90af663b85be809301240768a9c838326c459e89ac8373202c1e1404980922a720dbcab9197505de709815c823337a408c415d9bd21d4c24c8dcf1bca0f440ae875f1be237cc15e88690a4105766f487530932373c3af8de512521e241e8415b81b6178467541599be62c443fd859a82772a4c247859d0d8d046671283b481b32a4c29d8cc6809f145c3df4049953e0b8c06c8003009e012203fc759129d013e1dd8a970f320e7c590839b10f20f6c54c83d507ba21ac43b8b5d0f9a0be43568117149e21240278d1305f210841ea8a4f1c4a0f6c54c8a970f9a1e646e28ddb07b20f3c1ee815d02b630b43ac8b3f0012297403f82dd1881013e5498ad30a7e0b2c3e285f70d9e2bd440d893f14ba298c5f74049952e03641ed8a990f9a2a7c001886b1c4a3b145ae887710e6390c1ea811910f20f741718d131d36013c74d83db15321f343cc85751c4a390c1ea8ddb07b20f3c68983dd02ee255c1d1837906f601245fc8c410eb2152c0048937167e29742628cff036e28fc5278dc502762a644a789bb0372067c545413b985a24ac65882c70c1631b4762819f0ae22acc545840d140205640e7841702ce090465c8a05155204ec15f8a51090d06de3ac8a9917ea104419e8c1d152105de74d83db15321f347628e4307aa24ac6898cb11416027c00583dd05f2293c6e2815d19fe342c68f871b02b630b41d8860b18da341c48e874f0eb2002449b8b3f14ba0b743ac8a990aea148c73b8ddb1d06344c208869715221c7c5bf809712c2115c61a404f952630ac29f83b1009e331462e81b712ae2fe40bb868314721cdc27c82e11772123c67241779532255c5fc837b06f224ac6588c2b0762182c6368d1302762a4c29f85231cee3a0c67f8759126e168c6358a990aea376c61583b10c1631b46898a0b013e343468f891d00161c6c5b1830f0eb62a4c620894f02ee134456a86031bd2374418641b787b62a642ba8ddb125632c461583b10c1631b4505809f1a1a347c48e800b0e3604ec5b1830f0eb62a4c74d8ec507aa148c73b8e8307ba0be40db8a4f19fe3714166860f15721a9c1c5404f87b6013c54c41b7952606dc39b84f9073a2ee40e044c5953224dc3e6879914721a1222bc6c31a51104654c8431067a17c45fa86e10f8a1bdc34e438b9bd20ed20adc3db15321f341ea83dd0a7e1d640048937167e297416e87590f322a646068be70f8a0cf429788f70be21c7c664404f82b6013a166c79909a2240c20288f70d561f14644415d8f320f6c1ee8a3915321f3449b868482332a5c54f800310e60f7417180d907aa10641b18119071626f443c8411149e1b3c2a982cb073a06845ae83db153213143cc84570f322d744398119046a16d40a3814113622fd44d7817d007e18b462c881b0bee212c40e8405139e25d41658553059a02cc38c871114c61c0436f816302ba0b0c369843c88af2a4c24486ab08ae21344b28be313622b5c40d881d172e1c4459746cf92aa17dc4d746a99526247c3ff46858d062a643ac80090f820cf445389fd139e1f1425987768bff123c36343dd87ba2a72171c0d905c60f5454e455b89660b342ad859485c72a7c171843f15390b8e69e80d9125632c454f88670c1631b46898a0b013e343468f891d14de371455c8cb70c0a135409d8c2f1b9e17fc005871b061e37ac3a98765043e055454b8e83153a3a6c1ed800305c62a646ed886b1cee15d46f28ec51c4a148c72183d08b6f2d6c5c045899bfa1d921accc2b1526310461385a31732190c1ac45418aea371a267c24b18810ed654c8a971b8a15d46e7830d9bfa1d9461942e3877608ac402426995d22a5206cca9d01b203b621f8a9e81b32a544f580ed01b209a434b858b05950b4e59082d18a82115a076c0d9034203b43b3839081db09a47628a9f10d603b469e8e9b01b22a5438689eb1962282c6618ccd1a26027c00582ed09620b2c3428cff16da342c0798d1f0e36181457785890d6a2a646ee8a6f185e2dcc1878ad51bd2148c3a989d90eca384c5e18e430b6d071e5b98a9881db03640d080ed0ece0e42076c0d90e1a03b413440f78f32204a076cb5d10e603dc0e382cb10d621e42918a9513d617e4076864901d603e47628a9f153a34f474d81a11962282c6618ccd1a26027c0058a971b8a1e64355845702622c841718ba309fe2dcc1bc837b05a231fc6ee8a9318560ec43028bc11a1a338c68f871b0bb611645378ab91bd21d4c1698cff0d6a33d46178c41190a390c4ec85a317d21d946678be10b6d0b8e5908a950bf219240988dc5152e148c7628a9f1c4a34f474d81a11d0632c45058cc3199a2a646ed8575108e2f645208e7705a2255c2038a79149e269c40d822b16da33d407985571c2618147218beb17820ed418642d39526068417184f915ba2f544ac86a90f7a1f9a168ca950bf233d453989370d9e20244d7428786c6215206cca9d153e10fc3b8826901b21c3454b8e9b152a27ac3ab887710e6202c1768b5d0f320b444ab87c509fe03d4073828685a3390c4358879153e08ac57e8dc5152a) (ReplayFast.packedGroup 6 0x120a491c2af096220ba1abc35719ae027c5058cb115ca336248cca9d088629aa1a7ca93007e0d3a446cacf1119081e08b8206909f213c54d471989c21c6225bc4b705ed10460618410921f07fc4a54501940a14023f9ca050fe50dae1b58a9e837302fc0dc415b81ca056a465ccd3153d21c64658a9289970a74265476192a61e3a2b1c563152d083e1078a9c80131d8400441ef83de2a6a433c759168120165d78a9a81330a8c433406f813201ba3c5c3190366028403d44e989d21b8237ec805153509c63a48270857f1bf415f404b8542012a29bc8710a6d0436007810c818f031c3c5485f90be1a12482ca75153123a600e801912852336011801f1285232e2cf80b8819b00fc06648c1964a2a6a45fc5d302f5173652785cc917b32d454b48bb8342293c20348b1945e28cc555406b92be0aca019c16f006601aa456c8ad05460f6c1d348ad95321f3454b41df83be301a454c7fb080a1fd456b48a3808e05aa204cb17081100ae3d982b1005605aa44bc19b07212236582852f00a628a454c41f3833207cc0e8403382de00cc0b4488b8a96222649b80b2910317ec0b448698eb2278c0044867850220ac17348658dce1a0c3df4325802e00441f5842b0649218659083a890bf31b43338af88e132a643e6870890b7031c05f80c316251e3e3c78a1090a32a4c48b895c907b279c4d34801939232b23f9c501185d1dd608d8bf08d5f020402641858d5e0ac203cc33b03090136344804c80df01e403745298ee20aca1d6c9d5075908ce11981d0882317d4242430b846a14a402081150a3104062088a9e81df04040778594838f1f340e3428384ca0a0c4d54087810e216c18546858bba2a546628ccd0d091d466838d211239100e54984f91222100a38cc2af12da200218fc05309720c7a280c3b10bba33346368d090a02272417b43cb87920f2a320c49313a61902379c91f11511aae3de82f1095a16420d3c1a71c6516d654e83cf08ef0edc1d540ff8bb203fa103c9791302081c23b41199bb62b5408c4563909a2b0a298c2a30d5512de2dd84b689cb2a4c48f84e689ab1d3437084cb8de61bda1afca9d06be0f541d743cb8796132c23e8a6907490bbe54c82e915fa0bba253ca9b10ee1fca1cac23513050bde1d885dd199a31b430284d5195a33fc2dd82f7072a1a9a24acae11835021e373885d061500b601680870a96017454b879913a61f8422b448d952e274c168402d805a2a7a23fc4e1120910b6277888a882321e420843d9921a1384377402d805a0d8c1ec42eb90d6329a046c2eb011a0b9a1ffc75919390f6621f8842871712643b4427193a2248a12ec5d712aa25e2107c37b071500b654f802d152e2a4c298873b123e274c3cc84930ca620f456b84e7010e083c12e89570f7a170c2eb8a7c84bb10fc421420f952614c454b891f0e76124c27389d30f3209743a88619041e1c6413889770bae14ea016ca9f087e00b2026c04b055900b654f8a97121a274c3cc80870a96210c4ab84870b6a23ec5d9867d06920dec1bc854b152e24344e987990fc2138c27082b70a1e13942b8856d009a00b4246847e87a321ac36942898bbe26ec2e14087953e21441b1837b12ae298c52e87e1010e0a8c1508689152e1d7c1f584bd056e24343cc8a930ee20e0422b86ad00e60ed420087fd07fe0a243ac83d10eea170c50b811b083608b40e54087897a021c47488f111e62a7c42883630fc20dec1bc895716660f6c54b879909c61f3427085b5056e31842b683d9148a158c3298495092600b42b88a9284770904440408790be24b43ac88e511de2a7c42883630fc20dec1bc895714c629741ed8a970ebe0b443b887991526122c356823b009a15b41f58c5b056e021c1ff842d084a1dd4253485f890e147c4868a96890f2a5c3cc848690a32a7c53488510e6a2a5c54f8a69121a1e644e9885f05460ed43c187e108ae213c26487dd0bbe2cd242fca6907b60e9a428c3b513ed213e22b8368906321ac499839c900b21ac51788cb175d1ffe2e5865c8f23254c3c847fd8546296c28f445180ee11423b8c865152d1d7e54b891f155a2a5a3a8c891111a1142387ca390e1d1c7e0d6859688d31ef44bf8bf308d11c66549873b18291c3e4e98b02885b2a5c48689d30702100217ac42d05e907862c8855705e1010629480410561076e0ed81e103a11c3648f849308b5083e2ef8977041e19021c0ca970fa60e02380c9370faa02ca2a8c55114a50d063ea83408da724cc2a5867c8d8713844a841ff91762a5a0fdc1ff03f60ac234ec1a30ff91a164958c6c8c0701dc35f42f385e62a5a2f1ce9b079117263f082ae85e70b9c17987cd109e1ab20d2c1a500d916d62ef89bb12f9167628a83fb0f4a2934462453b952e138442844c583fa1462020c0750081129e5458a1689231094554448d8ac612543294487952e274c3f08457952e2d7443b82cb09c20e02208c1990856102a1ffc42b1516295c1b443d9952e19f452e836313a624344ab805300a201342b682b7073a175c2e187bd0922194c430875087a328e42f184bd12f10bc64da89b718bd08ee49b87e113a6152c3878a450502217c3e18401152231843de82b30bbe25f2043c92d126e24cc1a4836313a60dec585895707b615b41f582b700e62acc200828105e20c142e486870eea285c4be841b1472)) (q (ReplayFast.packedGroup 6 0x13cc499836f12ae083422987ad0f561e9454c82af14521d744df869e88a71c343de84530d6628a2386c36f12ae0702359c75d066d1a7e2588b2888a71a7c54c43a3964220ec54b429194722fcc5aa85c285072a74141836f153d0a0e54e80290506029c2b68a9e85072a741d1802912ae1b14108820d0a9a082454f856d014200f454b8933153e0a8c39b89170fda21445d688fd0f7a1ca438e8a5d14c6114c029870d14aa2b3c446848917aa2a540b585fb0d8e05f45a9828315162cdc52786b3156a18442c04283907605ec1488b4d023617844ad890f056628f4141445392662cbc2c8845314aa22ac45c8ab70bb217ac0bd8b2914620c4c42e895a8e1b2adc23288808e1724ac17b46fb90ce32b2362c6c5153e0d8c54e408b811600a415646cf87ba0eba362c21504221cd232ac90d10d602922edc07717a9170654a8179114513b62768844889b1f3422645b18df22062282c4f9110d13ee1ee83a689cf331454a8a931856168c5db41eb83d61952272c75d0a961692097c5570b2204bc15944d589c223f20a5c5c1029616fa261cb6b0d5a2c840a0448d8352132446b82b2891710fc67a4481884e12020b0c6e102c21b62243c54b126e155a21ec6e311761b6a21ac70d152d107e245848c87f32a54255866307e90fa654e868910850bf654c87c1114a0bf41f4435f953a1a241d342e18a2a24cc3ac854b0b250b0e4c08b210755086e3b3875704350a7659083dd075d0a5659084fe851f29543b0422f8546130a110c84d0825087654c884d119d079e54b890d05a10556116819b0441053e2fd85f91451030661680c1185503de0aa8e9b14d200941758a931d8a2a7c3e68e4318560ec448f8575037639dc3cc852301ee18b42b186ad13aa053c48f87cd0f321ab44ea89e70f9a29a427f8a76829f2a546628c5d07520ebc4e484ff0daa3a0c0bc814f17fa079c5c887a083cf371461583b10bba027c0058af91a1a1c6c6848d210bb61d3c6ed875b125632c46898049177630ec0448b6302321a9c6358c2681ef247c24989d301ed06ee54f8363087e2e9a0aac7cd111502e652784270bee12fa02bc049075d009654f843f01722e9c02b8dc518560ec42ee809f00162a4c29f891f0ff60b8467f8d0b0e362134423802510f20bac05c87a11482344c68f8d350e9e2a7c17c84271d06293c43989d5109224d476287cd1c8615d473b84870a46273c57c8bef1a0e346c6988b6315721d5408081b913ce1b3c16541018bba027c6858d1f1a6a2be46838d1b1a622d8c74d8c5d0c1e13fc35381188173009402b8a9f12ae0d8c1b787fb152614fc48f87cd109224d442689cf17de02e447e81550376207408041bb952614fc4248935109a273c5f789ad167a26c20aac82702031c540808891086504064268a930a7e1c5439487cf053902e6410881b135a2cf44d84025952614fc48f8849109a24d454f87cd0d16147c52e882110360a3c012836f17de26b459e89b0804b0a3c549868b14ba1f3448f851f00ae24d401287cd1526247c28f88230d1614fc14a402582021ccc21e802501721cd2012ca93126a1a2c52e87cd123e147c0808733087a1c2c38888231036208429f87fb109221345f78a2f09f6055454f82b9083e06ec01288cb1359055620084ef11d5040627587fb0fe2212c424884d0f9a2a4c29f891f1152139c36382af02aa13ac4118a93126a2a7c39a81010342079c1b88025152a2964101841082ab055414e85d3045e28bc10e428f8f9a2a4c48f851f10461a2c29f8057052a2a4c3458715051d0a56394880c851f2a4c48f87fb09ce1f120f3c81b104217c4527842709aa328a080ca9f08320404215843514d21a2a02bc057153e0d8c21f8735033e2a7a05cca930172270c06f81a107762a7c49a853f033217c437b8a3f097e180454a835f14d224fc410881b136502e620288db147e1bec51789b70585015e4258849109a2a4c49a87cd0a7e1e644c18a5d17de015c14a8979130228bc21e80b909120a3c20285d305962eca05cc79910922a4c49a853f109a260c52e8bef00ae260420d89790f9a212c14a8a69153e247c2198ad709ca22442028a790a3e079c1b780b8851f2a4c27a85b107f102e641089d080af25544248a93126a14fc426898314ba2fbc3dc87991096247c02b88790bfa0abc54884ef18c21f7436284050dee259c51785f10c2210f414780b880af25544ab898314d21ee43cc8a930f9a14fc48f8057152617f202bc2af05961a6402b851f1042206c54f8505080a17c417c89a5949e109c4d349838f9a222a49ac53f14c624d449f49798e661cfc42487991942260c21e44e5833e2a7a14ec7b9152614fc48f84e515ae270415742958f322a4c48f829512f2170c5198bef053a087227dca2f136e05ea10ec65709f6298c47e41558f722a4c29f89cb139e247c27284330ad62b5c45482af0f7a174c2f589c10c2228bc448821d09f6147a012c7cd134a2a4c48f89e3194a0ea41d7802500521b540aa898f8456263a4f1ca93123e12324ecca9d054227da4e8c81b13590b1648f8a33139e1cfc16249c9953a0f541b783ae938310143de88be934b10fc54e4983945e26024baca950972279c20f4409952e10243564491884212424b7c193045a276a4acc1b502c61b6a3e7c7cf1019252e299893308e124ee34a85f70eb2) (ReplayFast.packedGroup 6 0xd0434f85f70be21fe40a582cb0ae2135454942218dc205843de821d870a25dc4aa87c5040a0d542fe81f392a2179c2df842f06a507a63ac837282d307cc61683b10d8a01ac54981231d06027472180a31cee0854108820d0a9a08840b483dd1d8a2a7c2ee809f0016148c7218e9b1bb62a6454b8dc50aea2e2412f821d13ea1a8c3ac842b134a331434288471a2617c46868d1f0f9216bc38d891d0a121fac3a787bf0eb6240c68983571a1a347c69a868319fe341c68d8d3116c6310454c81190d4e183c3918bb717ce30b20b4ca9f15320e9c1d78a9705462c844fa875904a2014c25681690bf6097c52781e9160227143e289ab0f7a14243f5843c84a32a64209884714f2106c3ac812f0b1a202428783130f8a1004157825110dd097e2038a9b10f22c7a110ca791d8a177404f800b1d362a746ed8a9909661f5c20989f510721b2434283af053a343454b8dc50e3615d430d8847109a31746848bab0e9e1d6c0908759148204bc54b841b0a4639dc6898c2516c60464353860f153622cc67f412182421c0a0f9ca9d15320854108854d0442028c04e81f3074e27a42ad8123013a15344a9825e8ab7156c2ae84b30fae20e22aec2af152214f454d455b862626e44dd807e84bf1d6412f81c08a7b21dc4a441f384422a64151833d04420a8c0f98a96867b26ec04e80a3042a08442a68313067a12cc2ad85950e52157447e433d867a0b2c54d433d8f02244454d4313953e0ae44aa83eb0172101a0f9c09d153208542a6893f0e3a253419e83dd03e5097e4dc825e82df05bc09e869a824304843db813d02dd0b5607b8a9a84bf26ec4a7422195362a6454e80f7152d07ce54c83a7075e2a5c1518b21122e10144a086a101fa191a0edc4ad0441053e4358a9a81571e941428b93062502565ee811103b501ae055892f15322a6c035809d1526244429b886b03e6025410a854d05aa13fc590814f0422025410a8782829f0ff454b8771171213843cc848f152a194c2f9861d113902ae54d806b013a2a4c488886b03e6025410a8211041a082405580a50e521c74151825f074e0f744218107029d097e54c82eb152d053e3c183fc80d72a6c435825f03e608342a687590a2a24cc1cd895f00a60fec52688c50f4a1eb40358a990dca053c54e450d8ffa1332279c3dd07b626a454a87a510162f2226ac4ff16420e9c54b85fd05460a4c24487950e52191c15981090a790d062fc8a7b029d01ae28a875900d506b615988850a1a1b92035c2e1126606b4035425f95361a5c34c87250a9a0d0404a821509aa293412f44d590d61c843928095042a153402e83a710861e441ee826915210d061a08a98897f0174266425f953e0a8c1d38843099a0f7412f446b8eb214540fb43518e4a280c05942d58e3a1d5c2298a950546210a0f9c095042a083410481f305a90d2e06f80db0f7a288c4ff42d5874e2a5c49982a30caa2a6a0f9c2d5153224cc3628095042a0844106854d04122a7427f83db07a62bf45908a9503e61d744dd8955152e0d2c3e98a550cfa1ca419f820315361e643c18976869724cc32a8a9a85ab2a5c1758a9a851f1c0c09087f8850717ac67441f3874e210c1ee89bf15290256526854d09e624cc04a839a82d70abc270828e812b1d642798a9d153e0de41bd89330ae22a4c1b7846b12ae08342a6850b09aa2a7454f837906f615c4549836f09e611ac4ab820d0d3e2ad404a8899137612fa04aca9d0a9a13cc54f837906f624cc2b88a930a16255c1b78ab50ad62a7c54e837906f615c4549809501ea2f1c54d4095953a2a7c1b78957137626ac106846b135e0de41bd857109e6193c1418a9307b6014c0b587ab01b61534320821504120d441a587df15362f1c15180990fb60eac16a83850b6a0efc09e8095068a07ca2b5c581056603f42b544d595321eb425687bd135626c42fd84d48d3f014c2fd864b145115ae54d8b8f0e2a15aa320c9330eb229341cd8c9909aa17ec50e89c50e4a1a5c1498a968067016401981d08beb177c32044f3953a02a4053856d153d018e031816889db300c54b446b952a255c2a68a9d09da13cc392871d153e0de41bd8571155e2a4c19b893314ba298c285846b0192034c2fa841119a2174c4f082b3156a28f44ad88c3129511ae5268a9d153e0dec1bc8aaf0a9a2a54279871d0ae22a4c19b89330a161ef44ab84ed0e521c9450c87ab0d3e12c452a84b1055e14442358a9a8d3f24cc54a85ad0a220abc5978a9689e713cc15c8a9d153e0de45798a9a89e72a7454b854d12661b4c54f888306f20dec1498a6489db0dbc54f44d580a60f74327816888ff260459b897c88a723f45b088fa8527245c26a42838d060a0c54980a301422a742b68a9e85072a7454f837b06f20a0c3948af315350a0e54e8a9f06f60de455784ed0ae20dbc14189570d8a08542a6829308a6245c54b4293956e11fc27989330e3a142c5318a5d153a1cdc4738a5511e60a4c1ee8b53005e1aac507429387562c8454b887509121ef41d186c70c8e2d4c518829312b513ce2798a97122e216a279c2af0f561f0c54b447f956e13b4499847f14aa2e5c54b447f88fe2a5a229ca9d06f60de455784ed126617ec106854d1762114c1ee8b3b02d2014c1cd4453953a0dec1bc854d155e24cc2fd845300a60e6a229c37b06f215c439b854d155e))))) (q (q (q (ReplayFast.packedGroup 6 0x21e44888251014a19bc54c40af8e9a1cb2049c0d70ab500ae54a821504222a7c0158a93014602840498a9d0ada0a3a049c08b01261ea43d1802b185a0ec40358a9302463a0c04e80a101462a7c3628e77042a08442a682090eb202bc3f08a9d0ada29e420d80ff01ee12cc2568a91055e143c3df85930fd611243de82b3153607dc1658999024a1e0207bc7e10eb2163428786190e322a5a057ca9f152a03dc0578a9c81ef33141ab800b0d0a343438d8d131a3e247462e8c2516c60c3c43487a90f46390c7628a9f0a462a742b68a7915360d44445872914ba03dc3ac84f117622a5c157825f094a135207bccff152e1e6448680f71a4e34a448181bd0dee130a07bca970aea317430786a715aa1d5474d8a97020204643cc890d16422162057c56d1159024e0158a93013a028405186c501160854108820d0a9a082454e8a9f0ada29e420d8a99152a2a5c5c48295007200f43ac8a99152e0a5454a8b8914f2106c1ed83e9108613fc15c8a9b0f32243405981e70ffa1ab43928a5d14c60b2c0b7826501ce17ec0f0812f10da1b8201eca7908360c6c05287dd100a224c54d4039931226642378980805700f454e8177153e022c0358215042208342a682090056027405480a70ada2b6456283f1149e109401c8b510f5202bc54b8093126a24fc4aa80b90bee1a5c38e871514ba2fd429281610bfe27ea057c9111535024e54b87cd127e245c05287290e2a018c1578489101a2b5c40e84a908ba2ddc4b18be280c721dc54d4039952a0a0454c83db00a20d1c1a08a9708c20264174891711fa13fc392871d016a1b6428b832d012602bc493402b953600ac3cc8a96805700ac54a8a9d00c62a6401e8177153e1b14045806b1c4a0854108854d041200e44ab8999133e0fc427f89c5164200ca01cc03906f60de42b88e431d8a10dc54d403994f2106c54d8759129a2444456829510de14a2019c5fd0f8900ae54a8a9d00c62a64045821504c60994015895701ed00ae104854d041a0844362806b153e2a7401e80630116098c54a8a991c861e7c1ed81771d8a389410a802b16420ebc1bd83790ae210dc54d402b9372001454f8a9512fa2e6c08d8b37083600cc0e581d100b229e420684670bf600e40338a4f138a15b401582b50b9103de4568295081101fe27c857280c72a7454f86c50422153410480630f9a2a5a031c06312ae0dec1bc857109ce2a6a031c08b0f462a742a6807f067a2a6c07b8a96807b2a7454f8215041a1534104803d15362d1c48888ff014a1c9439481e9041a08240358a9f168e085454d8911014a0a8c2a68e43062e00f454e81771d8a2a5404582811c4a1b141ed882b1086083c4ab80630ae210da0f4ca99011620a43d18a95042a15340f480a90ada22b20f4c07f03d217c42e989550b9d05de54a808b042a08444c889a1153a2a7c1ea836f14f22a6c1d78385152d03fe41481e8811703fc54e808b014602842b68a9e81172a4c045854d042a1b140358e2501fe255c22b8a9d0aba2a7c1b7875d0136158c3de81770b42167c54b8a9d06de255c3ae854d1526026c3de8a1915360b1419a8a3f14962c52162ca5d058905de7218e831bba2a6462082c70bba027c0058c2b1526168c1cb885f1a1a1c6c3ae8e9b0a4639dc2c885f9135a193c3228cc317f633646848bab152e245c33f8cb1189a20045b1830f1b8a2ae4615817715361a0417b41779d8a05dc54d456395261d742a6894c8abb1d7404d89570aba0dbc54f455d8972155c3de89e70bf226b222bc08b153a1b1407f895700d6389410a82110a9a082454f837b06f215c472184571536139a2adc0db17ed143643b8c5089cf1ee45498911152e24fc5d98b91004a1e6449a87cd0e2a297443b88f7121e158c50382af023625ec05c8a8a89ab293c6474457953a2a7c1b78ec512ae2a6c21bca9d152a2a6462082c70bba027c3428d0d09ce34245d58a930b4630ac005871b198a3a6c0168cb1125631344008b63061e2a5c6e2842f157210046ee8a991d06148c73b8a971b8a384c0ae442f9526244439b87ed09f2257451c87bd177205ec1d1889a8803331454a8cb10e150dce0b087bc80c72a5454c834700a2018c173408b953a02a407f80a70ada2a7a031c06301150d4e65882f6843b2d1c10e4335929a1ef40e0421d959a2a6a0e1c345155105a62408a9e81ff03fc54c8169152a279c54b8a99097210da07fc21509fe084453c841b152e2c840b48a950d8a08342a6820915361e6412880ff09fe2c8454b8a9b0f32097454a8615121a115c33e87dd100a1ff438e8b3507c2177c31e826f0b8a194a07fc0ff152e2a6c3cc8a7908362c8443c831b080e293c3ab85f9134e13ec4f282a301661c9452e88e710ee18040b087710d5a1ef4043821c81ff1ff41f0867d121a1f7440287290e3a02940d48b350fa61f4407f8a950bf2041c32c835303860cd21a9c203055e0d5413784ef0bce11141a742f1953e101c2fc89a484a32a7c54e848110f214320b4c169152d08863de82f1191505a60b486c5042a0844106854d04122a6c3c18799121a2e2405980a50e4a1c7452e8a63168e0c6c43b8873153a13fc4218a79080e0a54016829f149e045c35682210d8a1e6410882150f0633dc04380d90dc22f7c2b8422184422a6c54e821510860a7c1ed821110ee1e0c106854d0bf6) (q (ReplayFast.packedGroup 6 0x1b1403c8a95047a2d8c187803d126e377449689391c863a6c76289570a463a0c73b8e250412085456a82e915362a5c488811f058a106c51c8a2f0682170c08d81cb00ee21c440185b91b9e3712140c02719860d5c0058a9f153a0de41bd857118560ec42ee8aaf1882168c1cb885f1a1a1c6c5fd8d091756153403586c500f22a5411e8b63061e00f449b8ddd1272390c74d8ec512ae148c7418e771c4a082410a8a971b8a274c4e78ab905d20a046588a9718562a6c21782f719b2233444789ed0f4e022a140ca9b1c26057211eccad0df62a6c2328a3909e213e430f8911059608f415741d1952a1d7465886370c7e18541fa857b08e505de54a875d137626e465081770fb21ef42558612804f2a5c1928cb11416027c0058a9f153a0de41bd857118560ec457c8d0d0e362abc6428d0917560cd46568b63061e33fc01e89371bba24b449c87591526245c2d18e4318823b144ab86c500f2148c7418e7700d6389410a854d1d36371455c82e915360b14709815d08020d0419e837906f62abc49c85711526255c0138281038207444f0864f147e1b5c35d433d9a26183c19e86a7147e18cc2688ae11006284c045434195262fbc650813a804f0d243438026867b100435385f90c66294423d8a1e866b0c9454f8a9d06f20dec2b889570d8a08242a6842f15350c9654e802d1535009e1ed837906f6009a13fc3e50785048e399873f1555047e362879913022fcc01e854d0ae22a4c08f892d1272328208fca93123e1e643ec813b10de0aca03cc03d069201ac108821504fe01e41c6838f168a0cd203cc3250e3a1c94035812304fe00f41a486c5042208241068215153e29e4213841b168a23bc20b88f1153a0f4c27f8b2115262a6c488842704fe0f0c54b87dd0f320d7c08f84ed0ebe20145b3807706d2125c5de834b022217ec0a481d300f21be46438326866b2a7c0148377004d00a600b8011153e0dd41f6402786920ab449b8029004d0c9654f832506de2a72192ca9f084e084410a854d080e2a6c53f84be86270ddc34e42fb88320d8420742e98ea61d545408de885cf1b9c1738aaa835b293467081ac85cf28fc30042db925a219216aca990972279c30e880b153224dc3d487d50d91098e4f38aee84c32a741ed835e810b0d1c042827d0649096e1d8860484b30ed4266415b8e6e13e451c815a84a3212c42484cb09ba1bda11fc72f0cf508de54d82cb16cd082e165800283f31e544dc847e83d3333463641e185962c7a0e8c95706de28620dec8790ddd06e60d589f082ef2a4c2c0847882e708fc1248aa882df255c1f84125953621ac264411993e2330c2dd40ff9a3e34d205fca991bb615d463a40a580c62a6204dc76305f5018e2a7886b0e79009e01382e6807b2a740158a9f007a0dec1bc8aaf0ae2158c031408b9d8a39dc6e28ab91bd237f43b287690cf2325c5608e3b1c56384c5e14063953e00f41bd8379155e15c454b836f005615343628e9b12ae022c0358e25042a0844106820915363714549875d0136390c54f84e71bba02940318699017d03de66b8cd90ce219dc55540bf817e0b2c4a440a598820b1c2ee809f00162a4c2d18c2b072e217c686871b1d8a39dc30e84650fc21a5c67f8c8505061d446568b111536384c3a78b630eb614844504063922e1384567874b014900f607b8211042a00ac04586c50a9a018c54c84ff164200f415188430232028c54b875d05460f8412c8a7908362d5c01c80ff06361c0c33e88050fba099c54d8bbd0e522cd40c885fb0cb2141c1018bec8233018c54c8215007a0a8c01580f707c2022c10884ff16421b142a682a310862a5c549825914f2106c3e98b57007203fc1f8831b043a20143ee8a9b0e2a13d4277813b09c21f141f14101894e33da07fc7d30eba138c2fc8161138a202c3e28c3e807b08540318a9909fe2c8407b821114f2106c015808b0d8a08342a682090202084410a80630d8a03dc015808b041a1534104809d014229e454c80ff007a2a5a07fc5f90eba13fc590841b01fe1a644e2850f13322624238895f0dc626044bf8263089103fe07f87e1152e1524157825b073a2a6a07fc5f90eba13fc590841b152e00e407f895304b608dc47c89810e4a29745318161044103fe54b84ff01fe26544c38385153503fe40585f90eba03fc15789230b1612c401f83e90cba05f4088814882032a4c3ab85f902020adc053894d01361ef454b8917159e029447e87c504b61c942428981055e174c2ea4101952605bc27f8b2114f2106c54b85f90eae00e448b8acf138a029447e825b0e520abc15c80ff07ba0d7a07fc2b912aa1a5c1f482de80c703dc015808b0d8a0854108820d0a9a08243d489e70f4603fc419882b00c6027405085ad0eba04642ab8bb503d6210c1f483db05b60ae42fc850f020219744178beb007e0524030817280c713fc590881f1056279c3d48a7908362a4c0b787570bf22a5c49f81b9122e00e439280a50c8e018c0b0848f04c207e207fc0ff024a0b5454b416f86362a8c052412581161e8c01589e70f520854108820d0a9a0824051809d0eba12e448285a5025e20242f783130232241425c875d0cba082c54b825f007a293c4e2882d105e1c943fb88fc82331ca4405813911f1040630a87fe81ff1f3454b40f78422085454f820d0412048c2408a931536) (ReplayFast.packedGroup 6 0x25d21ffc22b08950f9e48b853f08a503463d780d087c7068c50643cd8bee1b621dcc547194a05121c7ca9513ce04b21c6c2511031098e1318a94823b28e4609410f821e04741bd869a86ef24cc28f437598162a7a057c6830e5e02ba1b3ca9309262b5a1b0c6830eb21f021a9c86f06d109fe6338bc515021daa129c25304fd0d462a2850f0b49026e499809a869731cc57c4341949a288219eca99080a104c4f384af0f910cd64dd88be866724dc24d432586f62f72171c36710a90a46549859f0e821412147c5d90fcd0a064e9828884870e942218382847b03e407a83f4844f38cc46a8e34842b0ba46e28ab884230634199420d879a11da104c57103e30ab43448031157d069e3de87c5017105de0cd806c82431f4c567411f952a330c33381e881e71d4453740b18ace2aa41d780b1028902d622088fe80f31034585840a804f090c1134007804e08540ae86c5152e13fc54e8b210242245c1088a790836001c151829f159e02d454b812102ba001c1518acf004e01e43cc8a9a80f301e454d40b5816a1e6454d40b5822e26043de8a9b035207c408f40798f8a255454b89170422085453c841b059613bc2954007807a24dc6ee892d1272009c10a80790d8a2a5c27f8a9d16423a6c09089171b8a084453c841b01e6390c1d3884307ae0f340918a9b0f320b1457f85fd0236001c4aa87c5059633c2003c6c500d6085454d87990bba027c0058cc3199a217c686871b19fe1d443a78e131a0e2a7c1088a79082a02d420d8ec51cee3894104854d070a073c23d8341034e001c05180bb154a074c3ad84990ed219e464b8ac11c7638ac5e18dfd1bd22ae45b181770e0607745ee41779a262944533415d998a0d5c0058a950242009c03c8e830d8a00f40358e250422083410a80f30d0a343438d815d19fe1d4454e84ff108627645908e4305462a5c6e289170e9e2a6c709802d0f321dc462e8409195a20945b18ab91d8a0a3c689828082bb009c09082150d8a0a54108812282a3106c53c4123952e2a6c5b387830f3221cc2fe81008243009c03c8e830d8a00f40358e250422082410682150a9a2a4c61680a30762390c2ee8937013e002c54e8ec514f2106c0918af91a1a1c6c54d8e130242048c108821500d6009c54e803d1526027449b8ddd1c8602840518c2d00f23a0c3628e250412054454d8211042a009c53c841b0d8a11940bb831b09fe2c8454b84a709c207420a8c3b115f2177404f8d0d19fe1d447098a9b00161c6c6588a7908363b142918e771d3613fc5908a971b8a1e643a78aff0236057427f8b21115a0fa40f3815117b905766618605077232b45b18ab902ba0a4418d8d13047a183c48186a685232a6c4868e1314f2106c76289df0352074c11e870303ba2f72090ca9518ba0f6c4568d09152e37145d582950f3224343a781e715fe31643b8811b028204846898c2516c62ae414088a70bb20da416588ef01d61ae41ff4281952a0f6c2e08ddd0a4639dc67f8c3b0c1e1a9c74d815c82a305442a3423d9a260ec457c85dd013e343467f875100161c6c3a78cb10c16310430283b90d6a183c5b18ab902ba1a9c2688ae10672306c5bd82f683a31e6448688a706d105de3ae86830f822a6c27886c508ca084410a802714f2106c01e854d09fe2c8454b84e10f32243457f88a706d2254447788730b7e1adc5d44123804e085427f8b21042229e420d803d0d8a2a6c09188f111ca23bc54b879916e22bfc0d485df12a1048e54e8a9b005a2a5430a875d07f2009c10a84ff1642084453c841b007a24b449c86c50a9a08f44a9895516ca2a5c3cc890d0a92048c2a481be82472bfc165872d0bbe18ac02e8b71091a048c1f0827303a1048e54d8a950566048c0bb8a96847b2a5454d846902462a5c3cc854904ba2e120e8c6cd0e6105de2a48b8482472a6c47688e303521e6454b408b97f6183a013ca9f0522009c661835700162a5454f803d0a9a2a741bc837b0ae22abc6158c410762168c2ee839717f6217c6848d0d17561c6c54d808b122232b411e8737147213e420188ef02b60f9a045cb631b8a0c3c55c82e9153e2a741bc837b1536244403c8027152a048c4f08571155e31042d1803d126e377449689391c863a6c6618ec512ae1b142918e831cee01ac7128209042a153454b82c50682022c3cc8a17050219fa045ce1302ba022c3cc8c2b19862a54447817703a212f421782f681172a5c6158cb1085e0bdc66c88cd13da1e9c04542919526028c050856d15390a062cf88b082ef11fc1448352824700f454f8a9d06f20dec09188e514ba1c54394802719860d5c005857118560ec42ee8aaf1882168c1cb885f1a1a1c6c5fd8d09175624dc49689391c863a6c4ab80790d8a01ac71282150a9a2a6c3ec8177080615ec5714177995a2d8c1878ddd152a1d742fc846d0cb203943c289ed0eb6022a091c027153e2a741bc837b0ae22abc620803d125a24e44ab80790d8a0844104854d05020c9454d891102461cdc51b84f908062b24148412392222a543ae81230c2a0fe43e582e308d2170c20d811b0c7a11440e541239222168c6158cc3152a32c417b85f919ae33640bb89af0ce2194451f88b11556048c4fc4325804e330c1ab800b153e2a741bc837b0ae230ac1d885dd155e31042d1839710be343438d8bfb1a122eac2a6821100d6))) (q (q (ReplayFast.packedGroup 6 0x5f451c82950426039c3e28361050e20ea0bec10901fa06b432940f595362a64341831102fa042407e83db0f3228e448685510426255c1b185af01ea06b62988b8a82fb1e6451c8053035a05f41fd8125921a04920bec5b515b61d9c0be846081eb33dc07a8812842722b414a81e6835b1934325864f042606b2188ca9d15360dbc4868799115a0b6c18884ed163e208c356431185b60dbc456890d0f3228e454c84ed06d215dc45342fd90d60dda16dc9d51391056e284843c80ff169c2c940338a7e00cc54f843f153900ce54f831106c200cc2598a971536247c03f843702b62a5c01987cd062212cc54d8437123e2c7426d83610eb21a0c54e807f09f21cdc1b1857707761b3c3e482fd01ca17442e68cea82b71ef42dc4033953e0c441b08a971536247c03f8a99153a00b43ac8683050e056c15980050f7a16e41ed84f90e6e14f416284e100662c844e5829517160b6c1bd837d12021a2408d86a9028a1e2c3d944f5859613d2188ca9d01da2a741888a971536247c03f84f90e6e12cc58e81e10d1a139c2dc8799147217642db45b992aa0a3a188c311153a03b2188ca9f153215ec18845b78d8203a43de457b848a08c400381ab044515de1438a9e86232a5c54d891f0d02036454c8a9d07b601fc27c87370fb215ec2bb8311153e0a1c3cc8a390f7a1f14161828f0d521ff22c2cc930b190b6e49c858505b509fe13f8e1886e333341b845b5949a22922d7c7d110fe1e3a019c9170b5e0acc3ca803303f116be0848c22887306ac21c44cf899e263a21cc24500d6088a17ac43905e916b663384ba873f1e641cf45a98da21642292cdcf0a49163e6278c928a4b12a4292451590c61452082ca7f120101fe08280fd00fd140633c8b830ef231f42c743498692014c41a85008b4317840bd459f836606c43444599800e34f2078c75d01e116562658cc3152a31045498c2b0b462824279459193ae12f22c7ce2b145a0f2a2c6c4d315f50b8e31d8e251c510b46009800f05c5035654980d501a200fc168421199ae33640c382111285161e2178cff0ea115ce54e83db074d01fe39b807e8ad7032406187c508210cb647d834d0546133454c4327864e2c0419645638cd2192226cca9706ce13621d9cdd10765157643c840686ff24cc2a5875906fd156e23b8863151e2dea279cc4f19b2335c62086f509e515365888a968a8b1e2454145298b12147c25b411f8762047c65844cb9986132a292cc7d097a147e5408de48a2b326c49e45058456088a280c27b05dd13d6270858f055d085e3b3875d042d13ce627898b08e513b653f816889cf2a7c0cc8456826f04dc09984d487630ec46368bc115ce096a25fc5a90b25107e4318c9a87ab2e644a188628727324c57d8497070f134c26e4371925631b2189c3ad05e506d61b88782821b107c54b40f989c20f9a017ca950c3e00ba001c95312aa25b40018a9d153e26844cb8b6512ae10fc07c850f000503e63e282b5036a043454f8a9d087e0a8c07c80f510f62b8a086c42705f22a7c2138a9d087e29fc18b83eb15360bfc3c1840f075e2a5c5908387100a1f743cc839d1446225459685850b0e04342cc41b587aa0f4c54a8a99126e2c9a001c003153a2a7c4ab81b5087e0e9a0dac95312aa06d454c8393097e2a7454b8957153e10fc14a84ff05420a7c17f8b730546268c4ce89971536079c3cc88970ece1b642738ad301d609a4549831318fd139e3c181be897f2a7c54e82a1053e0bfc21f89a3133a154c2318a9b153a2a7c25f8a7f02d1118e38e87250db1116e003822287272a7c1c9843f15390e4e54f800312ae06642318a9b07260e9a214ca6f04290e4e54e81b515322a5c3cc8a9f0852255c207841b080e2d9418c868913fe0a5451141b5953a2a7c21f800312ae0e9c54d895312aa25b449b82a3036a29fc480890d152d06d654f842712ae0be209ac2cb0d1503a60c781b50d7d00a63cc890d0d59000e54e8a9f087e2a741e98a99072625544a98957152e139c660840f1536106c3cc8879005224343ee800308b603a419940038726255c207841b152e2a7c6608a9b10f21f744868a9d07a62a64430896513a6000c13a8277054e0a9415a87c5026a0cca273c19f153d1376689886289ab1d5c36c44d19a360b3211bc465046d0b1e1638c6d17822b9c65e44cb888633345e0811f196232f2264ca9b0f3228e42db8b6681e71c5c079444b8902122438d842f0895130e1e984f2834f03240d3439788860e5a25ecdff178512ee6ff8be0896f37fc3b244af9bfa2f82174cad505d112a656a8dea894b2ae4174449b9a662d8a24bcd33185d0d5e1ab8d0a891b0d5c686400b86ae002a04fc09f1a15122604f8d0c8903027c00544798976183223bc4bb0c1d11ce25d8d0887630ec4305446f87621772163c2c70c150b8e1718a9c825b1a6434b812c88db123454d44698a0212da208c0d30821047608e8a9a866b255419a420d841a2a72143c28715390bee17d8a9e88bb28d439c445796f22a7a03cc079153d114e28786990f610a0e4aa828282bb1f4443f8760805700ac0ae897081e71c6c079445184621272225ca6f16bd03ce0798b5e88870b1c2ee443789e2244416587d5181d10be689864301fd102e28a8a4d163106061ab8cff0016342c38d417f98a605fc0c08c7888132a5430e8a950eba) (ReplayFast.packedGroup 6 0x2f421f8a9c817b2a5c5c480330aa22a5c54e8a9b046202f42b981b116e613fc14f8a49043229e44ea890d0ae2106c3cc8c5915fe046c34d814d029102f60198d3d0412154465884fd18820b1c11881b9089612242178a6f1b8a129454b8e9b153a2a6c54c8ddb121a067c5248bcf043229e41268e4300c61e042ae84ed08423a0c5d38e770a46105c0e28541017a02c22bbca9d06f20dec63f81b10e0e2a622aac7630b490c262b883088aa32a7454b8a9b03761c3a2a0cb831c4a2a9463c858902fa384c63e453181460a8455f451f862231240be4501926621ac2ce441d936e26d403f86aa87d31f04116841c858331e41608554863b0c741594209888613f462041b388d211ca03fc50900fd06c654e843f036206cc1f48379041113460d58b4a87932e7429183c88977312444f44878a9a3112161c2c3113d11ce3688dcf08c2379433c8c670ef2117423943c98ef20f22240ca6910a911f649581e888f338a406b8c4483a324ac0e8417d8ed2227c33c817c8793069c74a83c9074911ce0d38ac108e60e921e4c3c9032911ce52f81948823376c54c875b0a8212921e0c3c10ef510167168e3c880738ac3b743cb9c5638f21d7c4810e4d002e00587268737120438d439780161c6a0d3cec50c110656762847c816302c454e40c38186069a04ac1950129076e0ed8a98824b049454d42f587ae0bd21b0c363153d03260648410864b0a8402242ff93de2a72087c1a3021d09b60f88478847f068c19241f1876211ca03dc07b055907461cb8c6c834b21bc3e3417589321db205fca971b8a02fa037c90d05f900ce54f8a9d087e2a74027806b0066092c5004033809e24cc07a843f006601ba07ac54b0735017e689864309a1013e0278a391535013e0ba8a970eb22a7407a8a9f16160d8c11f8957034a05d407a8a9d153e0de41bd857106c6152c585823f12ae15ec0f8800d036609b454b83190eb21a0c027805e834b2a6449b87cd03b6104c0d28361171a121a0d2c7bd0b42101202fc10902f601cc4da86950a2e205c49c805e809f0c64358804f034905d607a8a9d153e0d8c549854b0e6e2a5c428840281eb03d454d85770e1e2a5a0a8cb21075d04162988a9a81eb2a7c2a88577153a2a5c08283f103562a6c07a85311531041654b8109153a154454f823f115a152c2bb83610d061d6425d817514c6041454e8551153e22b42bb82950ae6276414f82ff02a2074454e855102ea13fc1df8007153e16d44ec8573053e33bc12683b7048231e417f8e43152e0a5474d8a631962282c25d8c41058e122421787590d06190c1b08d130212371476288ad0a4624ac2bb8e771c4a0dd40b48a4f08423a0c4528a9b1c26048c0148c2d080a021c2c983ca820b2a6449b86ab0eee104c202851f0bc22294082850083a32a5c53f81d1153505d625d87590d060d8454b8109153a154454f823f115a152c2bb85b7152e05d44868a9a8b6f2a6449b8869151a1ddc20986ab080a178445285018b9a05ea0baca9d0aa22a5c14a85b5046232c450584bb18820b1c244842f0c860d846898dc51d8a2a7c45685230aee39dc71285b702a22a6c70981230f3206f40148771185a316457f88a702d23a6c202852102363a0c7218ddd029205d428045b7836206cc13045b5952e152c2bb8a9310a21cdc20144bb8aa22a7c12584bb013a280225dca970a9615dc54988510e6e100e54d84bb080515462a88a9c8a03282c24087270e9e0ec43d38c1b0eb611cc24c8d1b0ed20b3428043cb94161204393874f0762377412d8c4f1a360b3410a8b8309321da433c877907963a547438a2b158238ec7158c7d0b222a1c64d8cb90c4116be1c481448b271804662457783762a720dbcdc5152e2a646ed8575036d15a628b84e48aa310fc54f453190f22eca05fcdcf017d147e3f787f508fd042652e8108847f00cc11f44db92ae27f221ec43d153112ee5498a9b09f2245c25d811d035e1ef225dca9315362d9c27c85b90d5112be53f8b66895b24b448488fc88bb38943ce845d1c551186712876f1c56384c292445d895e147c25d44378b66089c21b443d880a2e5415944378cd227b2161cddb15321b44161405f90ca017c2cb43a386c21532080cd1b08e60404627437d9a521be46934377804600842a240d781ae036c2a640e181c203942a643118032006c2a242c398fa1504292423f80de2a7a014c029152d084e27887b9055d01be0cf806e8213245422e40fd821203f432941ad8dd615a20becac11d8a1dca037c06f152d04064668c1a81f7149444f406f953a2a6c03780fb095a2a6207dc3db0f3224340be406f81f62a6c037810106c60c6c5d94101953603ec3e687b90f3228e45d984b311160b2c080868f14ba298c2ec85b913961ef427b80e90d7e08fc36040f58f3228e414a88a701e903ee5498a990af601ba07ac90d0f320c6c456829506d101be03784ad00de2a6c25387b917660d8425980f510f21ef415787c501722c1a07ac7b906c212cc27887bd055e1f14147406f985a11bc2408d130c861c9c54d879914720c442918e8315262a646ee83db005a32c41d8848901ea2434762817d094e06b44ab836306f639dc4fe83610f7a0acc2a683a3058625ec74d800505421a2408d8dc51c860fac0a281750f6603ec037807b188216642398c7a835b1e6454c83db121a)) (q (ReplayFast.packedGroup 6 0x3774199852f059503e62268a991bba001c016898f1962092c12d8c410aee11a42528b8309ae11cc06b80c8815333fc2378cc508fa341c04f8751125632c412d85771b8a06dc2928007099e1002053ce131536148c74185210a9a05f463e8b831bba279c4fd4025952e1e64549853f122e092c4c78007007a029c0548a9916b215b413580250d5a18b44ea8c1102a1022e5498a9715360b147098d131cee38942918e830a7e245c6e28c2b08de33fc2b9809f152a330c08f844b0eae17e468387511a361d3c0458dc5185611bc67f8573013e047c3a8874f1a26341c68d8a950bf21d5c6618a93152e2a6c7098e771c4a148c741853f122e390c38a872903a21f6421682631962377412d8309094a2e0c24c84d1019205f4494849b16f6107a045c44d1bba04641be888f059a129424c80f91936022c431825b196208e421641199b8a30ac2378cff0ae6027c08f87510e9e341c68d8a950bf21d5c6618a93152e0b1473b85231d0614fc72181190e761c4c658825b061212945c1849909a205f42908627020e27944f641199b8a30ac2378cff0ae61d3c73b85231d062a4c54b891702761f6421685210a9a32c43ad825b09320c2429c817c81f3036c54a8e131536389429f8e431b8a2a5c29280c902fa377411385b3126a24fc4f388350ac503267098a9b1c4a11cc292851e81572a741158a93012614fc54b891700d6263c3b380ab023210e41b38a9502420cdc54d886b171e1ca4392839910621f1414180c910ae0ff408d8b7c815701ac4c78767152614fc48b8a9b0a6e02ac125837f05c20bf45c7883109fa138c394828281572a6c3cc8a93122e21ac0f782eb153214dc16286fd149a057429f8a95015617e4405841b024a232446383df152a17e45318725062a15fc07c84e887bf0f9c1ef84e3115e135207cc9e109bd02ae0ae8a93152a144c40580ab01f2293454989170e2a1c942d88283039a176c0b540f987ce03e4271828281572a540ae8513101617e42258a4d152614fc48b831507ce03e427189550b9e05840558775056601dc2478ab10add0c5654a815d0a26202c2fc8a4d152614fc48b87150e4a05840e887bd0566130c3ca80ab183e2b4c3e241d19526123c55886c6823308ac0358690817f2a4c2d18c411856341c0e88594812734f4615846f19fe027c18a8cb107621d445378dc5153a122c6208a930b462e1c0dc8e130a4a2a5c54d87990ae611642528dcf095214a4136822b1c86024c1be8119173222f470c850b06de05a422b878317222a6414a800310dd024e7218dc51c26149454b8a9b123e373c54e8b6d0a6a0e443b3848b017e2a5c54d891f0f32384c54e8b6d07221d9c2458d3d16e639dc049836f099a0a5415184ed0925024e72185351d362a5c74185230126390c29a80630c760d9c6ee84870b39024e712858502fa24dc0498520817f2a6405f8333126e386443c809302d214842ce450b9b9e12a474d8a9d0b3a18ec230845d08ae2b042d044938f060da208cc0df1902156c44781191a2506e665881f119fe06e420043679266142a19fc4cd15310c565498a9d16da14d41c8876709160a265498a97122e274c2498a9d15361d7c1b3859b0546071c54c842d0e92189431c87430c620c54144833f0a750c5654b879913a62bfc20d89170926194c18a895714f10c5654b879915fe28bc48b85c3062a1ef407e83011272160a29dc957074d10b654b8a930ebe1f4c48b84930b361e644e9813b085a1ef429d87c50bae170a2d2c54518f916861e38e770791167674d8a9d0eda32ac560859c890f3794243459d878e0f2422b8e76847308e439d8adc83f70c440fd8aa48b2708ac0a4459189362bea119c1ed046516167128dc5152e377454c817d1c6638d4494849b11be19ac57d84728b0338a41888c448aef33fc2bb457b84da13622bbcc93070d15ce04f839a8aa3014c32d454184721cec0a34539970613462d484d118f910b65498539085914c654a8675188513f6280858089df37745c144d998fa16441bb831104ae2bea045cc2b01162a4a24dc49b15350f5667f892917fe126c1ea44d78a522732268ccff06ee0c440708257186e107a24dc37d15c2284a225ca9f089610fc54e444b95322a54549844b128e2a7c09a848b1539112e54f819f15362a645498a9d089613b433784d688972a7c09a8a9d152a2a4c2458e9b185633fc08f8d070b4634f46208cc3141206e4721844b1cee384c237809f023e03cc3a88a6f0822126474182d487933a0c1e4444b83762a7216acdc51bb62a6454b857508e63a3c4de8e908087010c1a882d4826b2a4c54c8a9b152a112c30e861f0e5204d2225c263153110d61658c60811731042d1808a884331f40be4387859a0e1c24d440988120e3a1f4ca9513ce17e4223439989de21121c9ca950bde0e621b3ca970f32274c21a4309859a0ce4109426b952e2a4c39d86150926274c1b384d904d6172c2fa4213859a126c4818b7b10c506e60dc82130b0a262c136428f84560862109c58d0371082654a85f913ce12e43b184468373344c68d8afb0fc60e4a08fc46f023d02f60db889e806700cc05e81b9153a10fc2bb41b9817a255c54d8033153a10fc268836306f20dec0d88571056a00c429881b915322a5c49b821303b607163de828e83730fa40d0835a83630de41bd8308817b) (ReplayFast.packedGroup 6 0xb8e65582e308090b7e2a78ba485b7279c384403380662a7a080cc41058e040216ac96d0e010a4e115845b07210a461c5852504d50a261158adc848b38945c18c7d036619e43bc81a7070606540e88b9d1582227c1e5892917fe38a44a1824518890a0e54a87570bf2279c41e82df0f5204b213fca91086a0aba07cc7b901f109b60348c0084d7227c0fd4259973a0742021ca950eae2a644f3804284af0d5c1cb424783de1232122c93d0487163c2c684dd092d08e61bb831104ad08de44f83cb1c6638d44948e2911be2dec28a8c44838b0ecc13f417d82fa2ce40e2422f81ee236c5df42078bca2c6c19141fb95820f1c3bc81a703f6090a02fca9100bd080e1de826d070e1e4c1664201859a1f8c1c341fb973a07440ca40dd81ba039428041f188de11f408f41ef8996110c1b841d19d2a178a0d3ce9b034d071625b84028367126420141b18b121da20d2c4b70ed105f625b876c819b0334549416f8ece05942a84159961606c209dc30f082104d610086dc824b18cc1808c3a80bf017c157412399ae33640c385bc82330eec1c48140821717f467b4025953e067c01240f9952a1d5c1a8840881b329340b083dd07b6041c48d87bd0985034e12c8a9c80bf17cc25a4025804a2a7a027c37703f50096012804f152e1324549404f80be2a5c012804f152a2a4c54d80d9046d029e08b81a480bf2a74245805f08822a7422b80a6815309341e140a7952e2a4c01284c915262a5c012805f08822a7405385231d063a6c7218e251cee14cc42885a31882245c69e8dc5185611bc54d8e1316ce13e43878799147221e408e8cb1076207c42448bab07361d3c53784a5093202a4536842b02de27f4290817d036e03e454a8cc30fe623a446687050f4e0ca463e8517170615546ee40a9953628e454b87991c26148c7128e771b8a149416a817d01a6136c29040a7895e05a202fc05f15322a5c54989170f9a113a02fcb73152e2a6c012805f15261cdc48f84f914721e6429f84330216029c1f3886b0fd21f9437988a70d95029e54980d9009e08dc54a405f9536017c5c78a9280bf2a4c0128a9d16e610fc0698a9d152e009454d805f16e602a4549891f087e14cc0918e431a7a30ac237874519620ec42448799147239dc74d895706f60de44fe81cf048e2e1c2798851089a13c43b18bab1bba29bc08c8291024a10fc69e8dc5185611bc54b80250e8a32c41d88489073611642528b8310a217e47128939014d0496149894d038902a621f8a95048a087a053c5231d062a4c54b891f09f23714709811d093202a405387470cf5046621f8b6c81f3091410f405f95362a4c5c78a9d087e2a5c54d802502321d146588e43153a2a4c48f812300be03e406c846514760b2c55384e081f32a4c0128a9b153a046454b87451c8632c448f812300be2dcc7418e9b1a7a122c6e28d13185611bc32183af152e1d1465883b10912161c3a78a6f094a39dc54985231c861e6451c891f170e13cc428844d14da03e46ee8dcf052a2e0c294895708e627f40ac405f9d3637146898c2b08de190c1d783b10912161c3a78a97152a3314495804f04b6313c69e828700be29b473b84a51b9e12a429484610cf20f24560845d1952122c1ac412389da0cb208cc533152503e62788a970f3228e42fe87c5073e20ec23f80c713122d22069c29502450096012843f15390326069887314f902fe1018cca815716645a1400993ca0022049c6f912490096012809315262a5c48b8a9b153a0dbc3c1845709da1e640d488050a56000c54b879901562a5c3cc8a9d06de133414a82a310de2252055ca99026a08bc16d820681171ee41c7402b805a32c2012c0930456009401580250456024c0458807000e25c401e408b953a02ac0128e131536134c22b8e771c4a08ac74d85231d062a4c049853f152e245c7218dc5185611bc67f8573013e330c08f844b0ea2001c3a7898f0d261d9c62082890b4632c413682cd094a126405f8e131b8a30ac2378cff0ae6027c08f87510e9e310454985a304da0b342528499152e04846618a9b1c4a148c741853f122e390c38a87290e4a04ec3ec808b111e0a0c23482cb01922ecc6ee40bf889a37745c180bf01ae24840d940bf81920bdc466888f1b8a30ac2378573013e047c3a8874f059a129424c8a930a7e2a5c48b8e4301521c4c290808b02fa0aec2d2402b952a00ac40340a982761f64290854d0841022e615846f0ae6027c08f87510e9e0b3425284990a4215340be8c7d1706098c6ee4025953a02ac22b8e771d36148c7418a93012614fc54b89171c863714615846f19fe15cc04f8d131536022c49580a901263a6c54e80ab08ae022c7098a9b1a2639dc71285231d062a4c29f8a97122e390c6e28c2b08de33fc2b9809f0eae009462080bf0512168c5d58d1b19620ef423b874f0612129424c80f9152e2a4c09085f9153638942918e830a7e245c7218dc50e2a1ca4392813b0fb214f43e280a706fa0a0c64d82af019213ac6ee40f9889a2a646ee8b8309a205f47198e351252126c46f866b193611ca054ccc508fa341c3a8874f0b4603e454985a31b8a30ac2378cff0ae6027c662847d0ea21d3c6838d1b1256384c54d8e771c4a148c741853f152e245c72187150e521c9409d842d1962096c2bb8863094a1264054817d0936148464d82830192)))) (q (q (ReplayFast.packedGroup 6 0x90c07d40578b4e0c72017c05701b600ba052c0770abe0332045c90d0665021e288816a81070c640cb403386620842017ce251c262a6c44f83cb0b023122005ca9d00162a5c0198a95005e129c23284e0805f2a7c04381ab087e002c54b8a9b121a00bc0198a95037604242538a390f32020c54d800b005e222a041ca99000e08c4111876707a2152c37780b314fe21cc18d842b1272202c4ab837906f627f40e7846505960ad42588ad9033a0fd404180770652147408e408780162a5c0198a95094e021c23284e0810f2a5c54d8033152a002c0438873021200bc2328553015d021e54d8a97121a00bc377400b953e2a740058087087e2a6c54b800b035600bc3e682f706b5021e54c843f15362a5c3cc8a39085611440a580a10232022c53f883e80172a7c0058a9c80af384c292893d1c262a6c44f83cb08f21482005c43f1b8a34f40198cc30c86344c005845901ca389454b8a9b121a384c0178e43152a029408f8a7f10e621dc0dd8e770e1e148c3cc8cb1035a021c1a88c41099632f40d7854f014611340ac8ddd052a2e0c1cf85fd0fa630b43b880df0a42015c180810b03f106be21f8b6c8217000c7414087887e2a6c08f887310ee06ec0d68a3900662a540858086835b2a6c54b8799147200bc0a5833505aa2a6208fc1bb153600bc54b84a71472047c19a83d8823f2a5c5b38c2d153628e441f85230e1e39dc0728e131b8a390c0198a95035a2c840d78cb10066330c12d811f087e02941188d3d0c86344c00584591c4a2a5427f835106f20dec1b7815901be15c47418031064a2bec136826a835f042c04340e5953e2a7421f8a9b10d600bc54b81af01ca11420d7c033138e2a52080ccbd048503c615187cd067d03962a78a4681bf04044478c28815f2a54004868309e213842568b850c3e162c05789e105cd029669e8033198629bc1ff842f013a3104123408b953e06ac22880a315b100be0178acb152e2a740458a9b094e029454e886b0f32243451c8033152a2a7c0d5885b02ba33dc260816b052a0ae4232837918fd022e0178a9701162a6c3cc890d1472039406f8a9d159600cc54a8a9f03562e34215814b15321f3449b89e702c6114410b8b330e5207ac07841638142028c3c08a7f15b1022e54b802f153a058c168802f0115062e14a8a9882c72a6c4868a3900662a5441f84f711de23d408e8a9f02c606bc5c6847081172a5c0198a9501162a7454f842b03562a5c54d8799121a28e42538acb00662a54143811914ba1c743948a6308ca13840c581c712ae0de41bd856d039e06741f5808300ee0ca4429811d0596147425883f4838f2a5c54d8799121a157414a829083172a5c2708a9b121a08c454a82b500620a843e284f505962b441a982b300a62c845e583f482332a7c0d58a9d08a202840518ad902b229fc14a81ac817b0c5454e408b85b62a6202bc033152a17e4159888502b500be0178033138e2a52017ca9f1b8a00cc66186431a26002c1688cb114162a54017888f03d212342c3874f0dd217847128a9715361e644868a39094e384c54e8acb02962a646ed85750f9a1d6c02b8b21023239dc0458a9d16422a6c1188acb152a0dbc17f829d01120544024827504ee0a9c15280a30062086c0a185c70e522db2045ca991262036c1688a9d1c8600cc741808b15b634f40c58a6f189202f202bca970f32316451c8a970f322b2c1188057114d06b654b8a9b0f32243451c83690612071c2ec8afe82332c842f6836312d6054430880490cda16ba02bca9d06c62a741dd811900ad052e14388a7052a255c4fe402f953e00cc54a8a9b147200bc0438a971532129c085808b952a1194045410b89162a72053ca9d1d06148c0fd4087952e2a643e68a9b0f3224343b189370972052c19e402f953a2b2c143802f06a22974392872914c600cc54a8231013a086c02585f908ca021c14a80810ad900be1688a9d15960a1c73b8033152a17e47128a97094e384c54d8cc30c86344c0058cb11b8a390c62087630996091c65e85870e9e042c52e87250e52298c0d6854d005e0a544ab836f15763a0c29180f91bba1d6c053838b03f6227c63e8b83059a30a41918100805f2a542fc8287005d042e54e8acb1a7a042c14a837906f6067c63f410b95960a1c54b8a9b0f3228e4253810b0fa21f4c67b410b953a2b2c1438e25152e2a6c3cc890d14720da453f810b066e05a2085ca9b152e1e6448681170a4228e41b488730066330c62082470996161c5378dc50c86344c005874f05a232c465e8e77094e384c54e8e431d06148c085826b185a0cb2043ca97094e138454d8799121a28e41b4802903ce0b2c04380e70dc2141c4c2899308fd0d4604e83fe814f2a5429084370c4d00be54a8763035a2a5c54d8799121a28e4253846509c20c2401480a70596021c01789930dc10cde2cf84cc865b040457d408982a22184044804886472efc616812109e90c561e9835e86132a5c54d84a7100a24343cc86c2859f1d8c16740bd871602f40fd42d185a22a6a180c4a50716190c54e81fb04d6227c57d8c7d074634f2168c2d10e1e2a5a168c1bb1539029605282eb06c2120454c40a588a20b4405242fd952e24343e8878d06d1056e3b1815a85232a5c4a888c084d7129414841a5834a16b413542d184622154168849d06ca15c217bc54f1111) (q (ReplayFast.packedGroup 6 0x12840b08055082e29e4083809301cd01561498767153e10ac0b0895904f62acc01c849106620c9c28b86db057e063c08383c50b7e1e6454b4035928630dc15d878b13721e5c01a895706f60fcc263868900b204f41d54035878a13fc09f8b21152e071c57f89550f8a0d542708ad303e500ce0b48a95153e2acc1498767030e336466b818d119a0be403c895706f20dec20b8c7f007200cc40582830bf20154010827b011e128401a851702c20bbc36d872300a6038c38f4055928630dc02a89b91435041e54f800b06f20dec1f98c7f06da2a4403982b5158902ce4958a950cce2a6c66c8cd70ce219dc5278a97153e067c21f82930f32041c089886b10f215745838ab300f2255c1bc837b082e15c463f85f9023224ac54a803319b2335c0c6818700721d9c54d890d12422334474802104f6023c250832f006a145c074870506621b8c2df812309c61c8c0b8824f01660d242cb4119928630dc03d8031038d044e66c8cd712562a5433b867115362a5c0058a9f020e067c21f82930ece24343cc822b111e248447489df12161bbc08187d10fa619f414c892d0fba06a42368b7b05661ef45558021139e2fcc0df8a2313361f144b781d3026607f4371403399b2335c0c68187007223344748249065600cc0b94107953e10fc0cf8a4f0456106c2068a7f020619f414c892d116103f608f822e81cf17e43b180e681df293c3b381d70bf2039e28486da8197028405f40bd87b610fc10783a706f22bb201cc3430385005e07e86490262044a000c011002a2a7c2b680171596067c54d802501960e9c43080ef152e0f7405f879904c20a4c54a876700021c94394870307d61e0c17880390bf2041c48981610566099c13288f30a8500060058cff0022005454f856d002e02fc1308cc306ae095c54a80bd1d06067c14983dd1b8a2a5c73b8a9b0456000469e8b4f08b23104265875114de129408c886b10b60c5c54d886b0f320be41e28aff13be06fc08d80e703a504662918a9f002200542b6801715362a5c3cc80bf1b8a384c0cf8e431c4a1c0c1f582f11a26216443e8ddd170613640d9811d03f50436478822081df243454b40e783ae2102065c365128903062b38144816f003400a85aa813b00f456580a10146390c4808a7f153e067c2b6821f15362b141b58ad9029e0f1443b8417082a02dc71284ed152e002c54f85231d0639dc565803d043e1d9c7098a9b014202e4051856d19fe02746208443013e32c416387511a7a29bc079822d052a1e6462c8aff05b2046c1db82d3029237143568771197201f40bf83070ace0d0c06080ef03a2039c3de8cf88183032c06083bd037209aa065c35d019631dc30140cb81960d742af82bc8207153c2a5821881ff153c395821881871d9c20e81c0817f009405cca9d00862a6c16e848b15322a5c3e6888b0e52098a044ce131536227c24d823680c7153c2a589f280872a6454e8a9b0086255c1bc837b0ada02c4012404380862a740448063152d02c615a87b9033e24dc21f8aed0ae211d42a5886915222a5c3e681e1020a222c2fb872914ba173c20e82d701720e142064063833e2a6c21f8a99171202c40318bc713e62a4a058ca9b0f32243421f8b89153224dc0ed81ad033e089469e87b90a4631042218cff013e0e6c7098e431c4a00940dd8a790f0627cc32f8a4902c639dc20b84150a9e0bdc3c08d130ece0934527842710ee3a0c05f82af0966155c20987bd01621ef40d681bb1cee1e644868b89088633fc04f839b1c860a5c21e837d01fe29bc09d80c302a204340db8a230366066c25d80a68163211c09781191482273c07f8aff144629bc2ef80b107720c3c6e2877f02062f5c0ab8c2d080209aa08cca99055e12cc2098847025e09442f886e10d4a246424f8a708187110c0d68cff013e0e6c07f8a6f027609340dd8e77079e059c63c81ef071621f408c80a6817f293c49b85f70186256425186be81132a6c54c87b90086067c49b8a9d087e152c54b8b8903b6097c5d980b3149e0c6c43b872514ba1c74531843101860abc2598413108e0e34097404395322a6c07c802515362a6454a8043045a067c25c8937153a10fc52482190ece028c2a7856d0aae022410482108113067c3814043804a08b40cf8a99152a12e454d8937153a10fc3b189e707d2010c2fc864903760864051854f0ada155c3c1821115da2a5c3848799011202fa108ca99152a279c25c802502222a5c384890d07260ee20fcc03f03cd07ae01f865281ab01dc2af80d480ff1054211840c80bf19843328a970a921f8416589d30012152c02f84f505fa0acc5198a2f116224b403f415b81d2056a0e8c509097d044e0898652838f2fcc1f781af96420b6209cca950cc603f41fa4137952e274c57f825d0bbe213a096ca9513ce17e41ba8c83149e1ea4096838f09aa04e409b852a81a3247c06840bd958e02f20d6c00b0049066e01b81790b25052e0a58a9a80f7066c03d41ab953624340a54197988233fc1218afb14120df424a414b952e1e641a9411f91a2234c5df411d913e1644017411995f60b0a085c9930c0104261718ac1173a1df40d380eb032a2f340e840fb8a4a24f444f8c45158238a431483c718d20f040d381d1032a03ae1d28acb0705039607b8c37120e17a2017c93d1c4a00ba06fc2291809036e0758268815f) (ReplayFast.packedGroup 6 0x1344689830b0182092460b406998fa227c0448e331c6a2f5c689833b08560084060824903c6159c11f804f064a00c40348106809f0fac05940478a96143454e80250096067c040856d122200240918a970f3202e409087c5152210fc14a8ba90f0626042b285610d7e32841468652806f0ddc18880d701c2312461b80ae800f04c454d8cb1024639dc54e8cc3000e30b40278c410a962a5c6e2890d089a37745c18037024604c454d8cc3000e013c6e28a97121a152c2268ddd188230b454e8cb11cee059402381351c2604ca01bc13d054606f470980c5053e0a841da82a3121a1e6401282350b3204d421f80a902ae057c1208ab3047e1a2403d8073006e2c84169856701a202b40664037804a08d42be81430a8a00dc09d413d8262330c54d8a971b8a24342a5844d1bba2e0c7098a9d07b60094712819f01de10fc4c780a915a2083c1d5820d04820fac1df8c7915661af2062c1330622031209dcc7d020d04d62cc843f131d04ce5c180251c4a002c67f80c506ee035c0708c490dda15ec44f40c59706282c0058cff013e0e6c1d88751061e12942918e83004a38947218c7d048a227c1de8e331c6a2ffc632405197162c2c1d6404f80a22a72003c53f1536244454e8025001608d42fc87571c4a00242868e13152e371416280b9089a0484548880b1bba1f143968485000e067c21f898f01522e0c399811b02ae09042a08149077e031416081d3113e013c63e405185ba0092026ca9707b600940408051068e012c344804d051615b413e879b062504c654d80ed153904be4e98a9b121a1e643c1852b100a2bfc31e826e817b0a0405e895709f500ae265802b058d021601280850d5d048e0dd8a9c820333140f78cb1152a33144958100823f0f8c026411d97162602036c06d056504664968a508227072457581d28033066400c41079c4a300444f40eb81d605f2011c2af15220f3200dc02300361b6436d81a1098903fe1bb8311061503f60d98b3902e903de67f820081df001c06540d181a21eea076c025033e10fc065828f1532222c3e68a9680ff3a0c73b852300fd03ae70984bc81d31e6409b40e791aa19a407340b790fa00ee64d800510c5004601d80110905027611a817918dd01fe3bc809c80b708d40cc84670f4201fc20d895700b61b544ea8814813b096404e407585360aac03a4015814200540bb40a988760f940544013802602da04ec09d034d039e46f88d9056619cc46a88dd0a35039654e826a8187092c06140e3953a069206fc1f1032d03560d58a96819f2a740fd404380862a7202ac8b500a901ee2b8807a8193154c13f40c18326037a05ec207152902e606780c88167067c56c404585420112052c75101e610a204ec19501d5024e66281ad0301020e66281ad19fe0d5a03ac2a9061901b628487eb0dbd010e0cf89f301420a8c05e804280ab22dc0fb83fa80831d745da40218142020a005c00b0049007e11a857d0309006600c801f0042010201ac343068a016c06040118ece1d640aa400592562a543338cd919ae19c454b8025045a002c0028acb006a1c743958a5d14c62a7454f819f00aa0034007801101460e5405c804d0d1225a402980750aae23bc49680f708f60164049807700da1f72049ca7912ae072c08d806d02f501d602a892b152a199c0028035153a0094051800d001e2a7c00580b90d1225a40298acb072a067c3948cd7152e08b45df8b7b0f2a01d457183dd09f60eac5c58957027a2b7c5cd406d945e2a6a02cc41b0fba06444024055800a2a7c0cf802500160154039892b152a01640e680a115960054677892111d2336466b83190f16103425082bf01dd0166012805500e6028400a8013000a00d454f819f12562a5438e872519b2335c54b841b15361e6418c878b033a01b4250851701d21efa02ac005006a2a7c0cf892b152a009454e8a6314ba061c66c8cd7031a2a5c1168acb017215b400384ff052a2a6c53c841b0072047c07e88d701ed00e654d8799121a0efc5658805173e16fc2ae82d301aa02940568490806b2a7c01a805912ae01540cf892b152a199c4478921152e0094116800b000a2b2c54e803916da106407f8a9b16ca2554486879912ee0d542f38445013a24ac54a8667004a024c002409d8a5620141b4826f0fa6157c1a74035804a00145658a9d09162db401a80430146056414a4059952e2a7c01c8a9b0f32243420c8059033e24ac54a86671242009411680051596260454e8b6d01fe1ef40d4809391de23cc04e4059883600e202ac00508362a7c0cf8acb14f100e654f819f004a00145658a9d16da00d4051856d14f100d601280051596004c05b4005804a001454e4033882e105401c40059536001454c8a9f087e02fc00980b7152e1f344454005800a067c54f4005953e10fc0028a9b0456040c02e84cd153e10fc4958a950456040c019800b000a02cc54d888f12422a5c48687990cfa277451286ef12720a1c3e881a916f60acc3de8021100a1e1c23680e5050a077c4e787c5144604cc0e9896f026900ce54f892b152a336466b86770ce22a6c0028a97087e08ac081867d125a24e44584005953603b4059892b152a199c005822b111e335c4358b5d10ee21cc53f8a9f037600cc2fc803512562a5454f842b0bf20a4c3b380b31536061c66c8cd7031a24844748021000a))) (q (q (ReplayFast.packedGroup 6 0x148c7418e25052a1e6457f811b1b8a013465e8cc302be1a6c130404d894a00140058cff1c86090c29280e501fa0f5433c81c50211011e3b1800715962a740cf8457009a00bc012804716da0284051856d14f213fc20d8a9b152e2c84486879915fe04dc2ef86230c7a23cc5cf83f904de1e1a023c615000e2b2c54e819f08ae0134017802501de1c941498a9713a6011c54b800715962a740cf8457005e00942158021153624343cc805d05460a8409b856d036901760268a9d004a2e3454b85490c2a0fe454d802f004210ac4e980071596067c1498457017a17e43f081e3059608fc097804f12ae2b44029816f0c6a017c0f3850f0f69011e2fc87e1008e2a742fc80070e4a1854565819f08ae0134151805d1535011e54d890d0f3201741c0813911e61f4427080c9056e1ef402385df0c5e04bc0b789690ad9017654b89d3121a1e643b881e70c7a18d40238659130a0dca026c025000e2b2c54e8043005e00b454d4043952e08b40cf81bb0432004c051856d14f22e2420d8a9b121a03a201bc0cb13e500be0038acb004a00dc00bc0cb16d9000e0cf8a9d06de109c0038acb05f22a6c3c182fb14fe00940018a97046a040c078808b03160352003c007153a06ec21f8061033e00945b680130146056453c841b0086001c69e800b19fe2a742458c410886027c21f821f004a2db405183eb047e057c265875114de03cc03a82e90bf601840ac8a9b019629fc02e8e130ece06ec73b83e1002e111c25c8ddd0b5203f40268e431b8a00bc0534017800e2a7421f802500162db4051815900c22a6c0658a7f00ba0f8400b80071a7a002c67f8a9d09163104221809f087e087c0128b6d01460fac11f815f09961d4453780f300ea0ba4661811100c2056454d80cb14fe017470981bb1cee08b40028e4312222bdc30b80bb069a044c6ee806700e207542d480fd0152057c2fd8767088e0c7c09483d7074d02a66588cbd152e371405480f1014d005e6168d3d19fe122c6208443013e087c1f5823f02be132c3a88a6f01e601d417485fb1c261d9c0dd8e771c8632c454b8dc5151a0134056843f033e2a5c4868799004a08d4712829514f21e0c27d83a7002e105c57f8e1307ae046c1c5817f18de3122056cddd018a029a021c16901660fc421285f9087e004c5b680a30166293c54d81590916032c10f8a97052a1e644868aff02b6046c27f804307ba0f841af82a3047e0b4c09b815f0a8e01f467e4043887e2db4051815901962a6c2fc84ff152e24343cc8295043e1d9c24580ad00861f4c3e88017060606fc16740ad95362a5c3cc8aff023624342fc82d311f604dc3b8854710ee055c06d830280eb002c54e80070916310421f821f004a2db405183eb047e057c2658cc30bf60ae40308159153629fc02e819f14f2106c3b381bb000a34f467f824303c632f46898cb110fa218457d80df1a4e34a41be8c2d0dfe244410e8af704e201d449c845f07c208f422386590c0e12ac3118b3511c1018654e80070a9e10fc5b64007800e2a7401b854b087e01360698169099a2a6c53f805c800f001c01bca99004a02fc0068319010215a400a4007953a10fc0cf8037000e1f8430a87570246152c1fc8a9b152e274c2a48799170a0b2c27184e10e5a140c3de8639008f2bfc4be89570f0500de0038a9d005a2a6a004cddd001633fc661835704ae00943a880a50e9e1664252875b04720b3443e8d131be637c421f819f0016263c07f80c10492105420b8306800f048c73b8a9d004a390c003867900c22a6c54b8dc5121a00dc0238025001633fc6588a0b013e0e6c6e28009153a002c67f874f0ea20b74620802a80132a74252800905ba3102023c0ad008e0134620854b0012113427740ad9c4a384c1c54061953603b454e404d804a0204025804d0ada068c08787f900c202746004037952e371454d8cb1006e009e6618a0b001633fc04f839b153a00947128005033e03bc21f898f03d21d443a784a500d202040258027049e15b453c84ff082e384c1db8c79071501a6505800b19fe027c1cd8cc303d21d443a784a51c4a03e46ee8b83008e384c1c540479c4a38cc71a892911be384c3358c7d0365007e3d9801e800f390c0038ac1024601fa003ca9d004a04c454d8007006e002416e8c40800f001c6e24009953a00242a5800b19fe32c4505809f046a17e4015875114de067c2cc8135087e201c0ab8d1310fa2a5c1668799121a349c694837d12062b8437f8c1b040630b4286812101720b143e2880b15221214296811b0aca02740a2812516e900de0058cff1962282c04f8a9d198600dc661800b004a2a7467f8cb11416027c0028b8d03d2344c3a8887d0402096c6168046806f31040158cbd0ea203dc002858e800f2a6c0038ddd11161f3454b40079c26001c0988a9b1962282c54e80370b3200140f48069197a31041648a9b008d00de0038131153632c4505800b19fe027c1cd8a9d1c4a2d7c25280ad185a00dc54d8046806f31040158cbd006e148c74181231cee002c67f8e43048902b66588a0b001633fc04f839b16be12940038a9b0a463a0c0918e771c4a390c1d8825b006e0912054cb8319fe163c12184d9005d022654e802501de01a621f819f0a0a00145c18025001608d47128cff0b1e01a40cf80251c4a002c5428a8706ee0c4406b8c49113e) (ReplayFast.packedGroup 6 0x17ec0888767045a293420780950a32006c293400980122ccc5658025152e2a74001806b0e4a00444c78a9b10d62434175806f10b62a6415180011082078c1bf82e101360374205823f0892014c2b5816b056e2b441564011804a2a745c68003002221ac54d40118006144c0018a9d00122b2c01287290e3a1c9454b815d0bf2115454d890d05d62a6402580d90022106c45b88048023004403b80730ab215b445787fd074d00460048a9700062a740128a9b05d62a6400580010102047a004ca9b00060f4454b40078ffa02d426640038012001c54e802f1596000c005842b0332009411a8081009602142b681b517ba044418d8a9703ba1f7403b8112800700440178a9d0bf2002454d80071596139c0cc8001004a00643d0837b15da297453180031c6a24a42d98021023604540158a96804300640134003804a001c5658a9d005e0004004819900321e841bd8aed004e011c08a802f001206640038acb0032119c20b8003153a1e841bd8025152e2a6c215881109ce004408d817b13761e9c4db879916de273c59083ef039e31047098cb11c4a2ccc5318057008200e42cc8b7f0526008402780c1008a15ac0f282490d1208341d582b5065202441054027804a002c0238235001206644ed800715962a7401780010f420dec57684670bf210ac07787290526008402780c1008a0794344820d006200cc0478ad102920ac40c1816e803331043b18007159600240cc8025046a29fc18c810300320c6453f80110016002454d8199004a08d420d83f7004e2f740888a9703ba1e645128112804f106c0038a9d005e00040048a9b1596139c0cc802518fe1a2452e8a6310c20ea454b80d5070a01640864019952e001c565802f008e002c004819900062a740128a7906f61a24106856d006203fc11a81031c262a6c2738cb11c4a022c0248003153a002c0048a9b004a00bc0238199000e2b2c27385f900221d8c0008a7906f61a242b68031009a28bc11a81030116243463f8a6314ba03fc00c8e13085632c4712811b022a009c0e680770ab2114c01580390b322dfc09a8729148601142b581e502de0ac41ce80e704f62632026ca9b0f3224340058235144a06a40e5811b16de05ec59080510f7a050c1ee83db0a61012628c8233028207641df82f5026a31e401ccddd001633fc505809f058e1d4473b8e4314de02941c5867900fe2b0444f8c7d17063712015c7991c66089c21b8a13142a1bc432b40278016011c08a811b1bba001c0018a9d005e32c416385f9159600242738e771c262a6c67f8a0b013e389472181d903ea04d40528027001633fc505809f058e1d445378e1318fa2e0c6e2402781fa19e403f8ac1113e38cc71a843714262854308401180062a7400580091c262a6c0038acb09ce0664017804719fe32c4505809f004a08d42918e831c4a390c4ab8b6506361e8453c87830632105c27f8a971b8a2c841db890d0f32289402c8a230af2276c0e9854516f607640ee81ed07220bd409a823f1666098463c8703010a1a241998cc3069631046ee80a5197a1d441c5858f0402163407d4009809a1d5c0038003153a00bc0238001159600940cf87250e5206ec1498a9700120dec5ee8111153613fc14a878302be24343cc8aff0022049c095827904ea01241d382a305a6151c01580031d06001c0268a9d037639dc7218523008e32c46e2802f0002002454d8acb033e0a4c005837b17ba057c54b8cff1416027c0028cc303d21d44689887d052a243401281110f060044093812b04f209d402483a705461dc401480ef09fe08d4169854700fa00e41398a41059a009c06787991c26003c15c8a7f059604b42fe8ddd185a096c044403996420edc01c402b86d2052c2e38205021500463cc800b046a019c03281130292289447981f880030a7c0004009952e2a7402380071596067c01782930376013439487250bf2009411a800905460a8434483eb00f60adc04080150a2e00442728a4f1bba101c5458a9b1c26255c1d0879900ba055c0c48147007e046c4b9848512f626240634009800e00bc02685f9004a095454d8c4100c2344c0058cff1882000c54e804d005e00940038acb033e011c1498a9b005621f46588a0b013e1d446e28a97037639dc3948a6314ba17e42918e831c4a390c709806907d604145688ddd02ca05bc02e8cc3001210dc19c8cbd07160b3402f4069800e2b2c0cf8e13149e2a5c0128a9d005e0a4c0268a9b0f3206ec394875700f2101c545841712ae01a40cf800715962acc54b8025153a011c0178293009a083454d8799121a08d4006878b002a145c2728ddd00ba0f6c0b28157047629145c58815060a07aa034c56d15a2014c0b282ed07ba261408e406188c6145c70980611a26002c67f8003153a0134017802b10fa011c6588a0b013e1d446e281bb1cee001c565819f05261ca4002875714c629742fc85231d063894721805302ca05bc4078cc3001210dc6ee8cbd07160e1c02f406195a20fac00a82ac80bf0224067405d9a26002c67f8c4100062a74026802f005621f40238cb11416027c3a88dc5152e06ec73b80051c86330c65e8213011201a4053404d952e001c565802500062a74005804716da0284051856d1c262a6c0cf8a79083634f467f8cb11416027c2458c41058e1d445378d1301e606ec73b802f0526)) (q (ReplayFast.packedGroup 5 0x148c1ed82a3087e0eac1df8e83004a1e6431d8e4302da02ac007813f02020ddc49e8e1301d603ec190834304a6016a00ac46b00d9004e001800d000a24cc02980f48023000c00680051266004402980f48023000c0068001152a2a7454b800510d6002449983db054610fc1d5802501320234007837f09c61d6402a8340801f002c11a8001152a06640b68c090f6500360008a95153a0b740124009800600140378a96800b2a7421f802500062a740008a95033e03bc11682dd100e088c0318767001e255c1bc837b152e24343cc801300062a74007837b06f2000454a802501de00440018001152a2a7454b890d001e0dbc4ab819f004a08b407782230ece0b74031800d0632005428b8005126e21a42268a7314ba20dc419819f007a030c2824005801a0c640058025002a145c3c58001012633fc0418cc500062a7454a82dd188207bc3a88dc50e9e08b407788071a2621f4002802d196232f41c384a5152e1e64486800f06de148c741819f04461d9c0318e25001239dc7218ddd1706005c15183a1003e00741bb8bff01c624f405b8c3b022e257c4e589cf1272046200bc00b19fe00040418cc5004a000c54e8a9505ba31040f78751045a03bc4038d1310fa00141c38ddd1706067c18c8ab301261d3c25283db044609341208e25001239dc72183ab041a0efc63c8aa50362029c44f8e1318f9004634482ad00222afa009ca99017e03b43e68937020a21a4058801514ba1c9439488170a2e1efc259825103c200a40ff862d035e2c3a007ca97004a004c0008a951712000c54e80ef001a003c05f8689052a07e455f401380062a740008a95002600b40058cff0002020c662802500062a7454a82dd188207bc3a8822d01de201c689887d000a32c465e8387012637143a78b890f322434709819f14f2105c3c18223049a38940048e771c860a5457f877103f2148c08d8593013a05340bf8c3b047e00ec1f68e8301c9004e0008a95171224340cf8025045a000c54e80ef04461d9c16e8063100e2a6405f808b089a24dc08282b700e60054439855d0e4a1ca428b8a4f1276025c4b08022800700240008a95033e2a5c0128a9d087e000c1ed89f3044a004c52480a30ada05445c48a9b121a1e640f3803f14f21e0c0218415082e2bfc08d8593006a05340a9823f0d122bb413e82f2802300c4012400983762a72001c19f087e00da000ca9700120094116819f0006002c54e843f0722005c1448b6d0026153c05189330ada053c14a867d00020ab415c8bdd02222a6c0af890d0f320b7c42d815d010e2dcc15180f1074e0f5c008841b13be06fc08981d510810046005819f17ba) (ReplayFast.packedGroup 2 0xa9f1536000454c8003000a0bac54b4001800a000c00082eb152d0006001800500122a5c006854b12660dfc2718759149a037400a8013002237146ee800b19fe00040418003152a2a7401682e50ea23314658800d188232f4495858f070e2e0c049874f042a152c54b890d000a21ac0048933000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a008000000008000008000000000000000049010000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a008000000008000008000000000000000049010000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a008000000008000008000000000000000049010000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 76, 84, 87, 90, 159, 183, 219, 229, 231, 234, 242] 0x404a008000000008000008000000000000000049010000820240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j14.mp hpred)
