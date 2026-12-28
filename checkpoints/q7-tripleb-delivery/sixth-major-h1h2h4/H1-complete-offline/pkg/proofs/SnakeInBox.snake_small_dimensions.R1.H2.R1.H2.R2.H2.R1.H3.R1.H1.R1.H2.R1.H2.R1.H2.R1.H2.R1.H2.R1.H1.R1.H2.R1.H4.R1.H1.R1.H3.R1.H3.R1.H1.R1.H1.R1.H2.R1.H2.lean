import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x10216d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x10d1b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xea1cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x79072)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc157b2f4)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c64859)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d459895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5b036)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11d80a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1b435863) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce39471863)) (.fork (leaf 0x10f195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e88c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf61d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x10317b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x73066)) (.fork (leaf 0x1de2c45788f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc05792f0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x110a1f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc598a7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1aa33462845)) (.fork (leaf 0x10616d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbdd742e6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59833) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e80c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12789e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2f45688d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xbfd782ee)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf61b43584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b899)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c59873)) (.fork (leaf 0x15629451883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc51833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x101153) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa25449815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11d88a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x115195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f89d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457891) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc19a8224878f2a3c4248a0713d90f161be88d9077b243411643b595ca130404a823287431a244ce8666873b1c645c3871287270424085822a871b226c44f822886fb2ba446a81bb11b10dee196832904490dd6198832f04490db61dd83c1113225221b2cf971f4d0a061408dd686b70a046ea43578502374a1aac2811ba10d461408dce825f04bc676434b825e33aa1a4c12f19d10d1e0978ce6868b04bc672425d84ba337a1a0c25d19b90cfe12e8cda8607097466c430184ba335a130c26119810bde1308cbe85cb098465e42e384c232ea170c26119710b7e0058cb085bb0a4462c42db8522315a16cc29118a90b5e1488c5285ab09e461b4287850e309a169c28718490a261448c18852b0a2460b426798120a541338bfa859b0a545fb42c395ba16c215dcad90b210ace56e855285632b642a242a795b60b32152cad70565051e56b814685471a0c38b42a18e3619cc36c429f8c86191457e429d95d620f44fe89c2853720f44fe8864852708c42c288a70af10a2e07f8ae0850b37b44278dee8503372c0008dcc84ef01f4039426583421b6a130ccb5046a32da12eccd319aa1a4212dccc316663312097cce10496338a078cca1193e2cb463a40e79912039c645400b8016326c6448c8b025e002c1478291193603c46248c5918d6002c1488279193603c464e8c81190631d46338c570536311a097cc5d1656317a078cc8b191230fc5918c4080170a74078829118b60a3c626828b187a0a1c616812f04ba0984132827704b6002c7d28fa31779002e0058bca84b7096c5ec427785022f8a132c27717e109861328c0084bb0974608412f850a307a078c291051e09e4143828918de31c462e8c5f18b231246258c3f188230e46138c1901e2099c1308bf917f62fd45f4812f17cd03c66048c03180a03c4149429d85220a3c13c8c85190e31d414c8c6b18b2312c14dcc37185e2c74618429998ea31745948c5e852b0a545f2822f17cd0a561308be8852718645704291989e08fc628428f84f20a2c61d4279851e0a4413c826704c2302c6068c0517f22fec5fa8be9025a2f9a148c28918350a3e1438c2885170a2c144828518390a2e1438c2a8513304c0018c14850f30841188c22850b097413c8c0e84bb099412e8bfe84cb09dc1328bee84ef0a0413b8be085030a041428fa31f422eea142c00b17910a0612d8bd684f309741338bfc84bb099412e8bec84cb09dc1328bde84ef09dc13c8fa11f3e2ee213cc00b178d09de12d8bd484cf09741308bea84bb099412e8bdc84cb09941338f9f1f3a2eda133c00b1789099612d8bd284c309745ed826104ca3e6c7cc8bb284cb002c5e0426184b62f3a12ec25d04c23e747cd8bb484c3002c5e1425d97a2096e56d8bcc80172b5c5df400980122d8c005425980122d84005425580122d7c005425380122d74005425180122d54005400780122d1c0054005800a2c34003424b800a2c2c003423f800a2c240034003800a2c1c003400180022c14001423580022c0c001423180022c04001422f80022bfc001422d95ba2b6457c422b95b62b5c57b422995b22b7457a422595ae2b6c579422380162b54004422180162b4c004421d80162b44004421780162b3c00441fd958e002a0fdcac5001507d6558800a83e72ab400541d7948a002a0e8ca370015073e4c4800a839b260c00541cb9302002a0e4c863000d071643080068383217c00341bb90b6001a0dcc855000d06d642980068367214400341b1904a000a0d4c8230005069e40c800a834b1a8c003419f8d3e001a0cec69b000d066e34a8006832f1a4c00341958cca000a0c9c65d000506462e38006831b170c003418b8b82001a0c4c5bf000d05de2de800682eb16e400341738b6e001a0b8c577000505be2ba800282db15cc001416b8ae2000a0b4c56f0005059e2b5800282cb15a400341638ace001a0b0c565000d05562b1800682a31584003414d8abe001a0a4c55d000d04de2ac8006826b155c00341338a4e000a098c525000504be2908002825b147c001412b800e14740024123800e146c0024121800e1464002411f800e145c002411d800e1454002411b800e144c00241198006144400041178006143c00041158006143400041138006142c00040f98006142400040f78006141c00040f589fa0022079c4f9001103be27b800881db135c00440eb88c20022074c45d001103961e7800881a70f3400440d187920022055c3c5001102a61708004814f0b7400240a585b60012051c2d70009028616a8004813f0b4c002409d8542000204dc29f0001026614e800081230a6c000408f85320002046c2950011022e149800880ff0a3c004407982e6001203bc16f000901d60b4800480e3059c002406f825e0002036c12d000101a6095800080cf02ac002406581520012031c0a700090186052800480bf028c002405d8142001202bc09f0009011604e800480870264002404180e2000201cc06f000100de0368000806301a4002402f80ce0012016c065000900ae031800480530184002402780be0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2b9a21bc43715dd170e4e18aea8b83271457545bf8dae2b8a2dec6d115c516ee36c8ae28b731b4c57145b7938e2baa2d9c25915850c461888ae6860f0c1c57345b194ca2bc2004c009159916be52f8af08b5b26f457545ab94ce2bc22d4ca6315e116965308af081fb03f457040fb81f62b8224dc49b15e1168e3158ae08af308c42bc459f8c5e2b822cdc62515c115d63168ae08a87189c57045058c522b82258c0090a090b96571872114421b5a16ccaeb144e12c427e403f807e150c571428985ca0b646548cab1942327c078811115c232246478c79051231742f48c5e85b30b64644859f0aea166c1448c7b18c20b5c2a2855305a60a542b282cd17e62c445fa459f85b232242ba8c7518f20a242cdcc5d016a317a2cbce9309a23a522c9c7cb171e1f3a2c8c7e309ad0ba617482ef044902ee05e80bb0449163e4a18ba31291161e69187231a490ffe1ff8aea8203040457042a38e360a8a2bfc39d03361c7c116457b9242249457e45658aca301a16cc2d9192515662ac8f6a8aef15647b4457585b232522a9c553186515162a28c428ae72ba4420896511a90e9e57483a7108223722b8ce93121e3a522b7c80912ee188c07e456d812a15ae4ba8ae08ad32574269894510d208a22b3c2f105d62512294c73103b608b4002822a88a736c44048dae8893360c6b38d5e87eb035c59280d487a320143e4430d8bce1f2216fc7dd0f950b6e2298ae685ab057457242999216241c57e429187a22bc2147cae5048208ea13cc53310f909862248af084bb039c27141ab95c6039c13581aa829b05340b1887a84b70dcc4878ae8828b0c34573412f845e14a2073c14507ea2b8a071c8a7114608a205fce410646390a005c25b0ace04bc12e828719a2098416d82d5001609e414782911962327c6598c5d0532038c62e8c9f185e02fa071cc371896039c62f8c5d1942327c61f8c4101c6184457040e798b2311c62b8c6d1902039c64b42d585aa319c16f80f118f90b6e16f80f105b6320464c800b1965159e0c18cfa84b7343c686856719fa096c67f4567850e33341a0834b05ef060c67c428785ee159c16c8c99050e0b6c6414567995e0b646498c89191632b46508b2f193d0b661438c7f18fa0a64144c26718c50a1e13382d518d1099e16c85670ad20a1c144856504cd15a62a98c348acf151462245658aca2b84602855118051596601805b1809158e6de80071b7d15866fd80051bf9157e70482f11c15157676789771d99156e5758f3d14523cea2accaeb1ece12c47b245579f0e09647c442dd9f1e00247c842db85aa31b416e8545051e312216ac2db0aae154c16a45578a8a311a2a9cc2f011230c20c1ccef030633bc3598cf083072b8c678818315dd08ce1198ae48a8b30fc04b8c408a832bc445285148a7f20fc46e45398a6e1b6a297c691012e08ca295caeb13862e7c4e2419b8e1e066c389452795ca055c27c423d847a2b92292c06700c2081a291c4b115d5127e24f8af08a432b842f3851f900a189228ec6d515c506760298306832f065c0ce8710896329ec2588af08a372b8431481750a3318d4116451783c2078c112451594ee263c533426f8fce09bc571451394ee2baa288cb1f0415143e1218143041912ce2598247041114361f183e10449142e21d843d15f51426573830d06222c544be8ae08a0f223444b822c8a072ba44208955114a29dc27f42f195de0bc4573450195d223645cf88da82eb2b8431481750c4913fe46a8ae889fb26fc57544f9848608ea27bc233047201d427ac245045513ce04380d689e309cc3e544ed9e3e280479044e99246249c11644e595d208b42bf83bd11b5138e1038b190415137e178843289b32bbc21a8b4d085d016e02d8ae684af35cc12b8d7487f722fc1fd44d78d5e1d643e544d590ce08a2269c8bd10ce2512267c7e3099d134648f89190459133e35585cf100a1f32185c30b15cd13366948d3e899335cc1248d74898f240c5b988fc8207040c57044c595de0f54225842c898712bc25884bb91ba2ba20b5c5a702d60fa2244c169032608a2243c6af090b19bc333442d885a2bba241ca9707be27ba240cf4f04a63d4223fcf1f1e42282c506822c88f32b84082c27f020911ae0828ae088d308b441d88dc88cf25d41f440ff95c22c8407f4097812e16b457044659cca39ea231cedb04a23b7222ccf7108b111864208aea88bf2d44250445d8bb61f3a22dcae708a20c2a205c40b1ef511662058f7888af27ec4fc8afc8893128c5a08498888b18ac5b5862c88832114575443995c61b540ce86d2885317342bc44278cea08b220fcae708a20c3220ac4af03ca127a209c7410ccd1046257849e88030634200440f8e3a1c8457e440d95c61b9c37b86d488173dd412a8f7688131d743ac8228880f22e445b8228854f0a9c427440595c61b4c5c586d088072a3454a8afc880306ec116424f9ae6093c6ba43ff908229dc4df43c5878a2ba21fec8050f990fee45e822887f32b9c1878b4906150c3e1878ae687ef0eec18543f58cf62baa04bc09715c90fce24e8af087df23e40dc88fe87db2b940a9823c87d71a2438743e992022e8447f43e78d520e821f2ca75145a2b0a1efc99b133a08a21eeca9715e10f6e1ea83d1898212621e7c96d12e62bf21e6c4c315c90ef648483bc8797255c4a88afc8793)) (q (ReplayFast.packedGroup 6 0x115c50f85c28d4b1ac435782288d4714cc09744f3807613ca0adc15b07a51a2e05b868a82f304fc0bc83d28d432ba42c28a870d3d121635784848d3f2ba442086368d3b2bac2db85c1107a19dc116469b92a6256c22b46999322264c114402d906a17ca014c029005a037234bc2250a2e04e234ac9fd13fe08b2279c26b09e51a4e01d80b902f600ca347caf1095e07b424f4415882a2bc2346c1f103de0892345c26b00f6035a0dfc1bf038608aa343c5df0af10eb61d6896515d10bce17982f504491a165b3803f12be255406b8681810e2ba233fc997133208a20f5c1eb027e081231bcae912aa13fa313c6ab0fba1f421f2c6b70bda1f2212cc95b04b21fbc1f2462581be2c6c06c46238106036a310cefd1e29186e77e8f1086af3bbc76183568c333a647564617867e3a22309ce6f1d1118467378e828c1b391c72e460b9c3638c22afce1b1c6d114e229855e8c1335e46c646079af2364a275c4eb1ac516d66a68d628ac735346b44345868a34fa0c1c1831a3515866818d1a8abb060c68a455b9a0634522acc55b0ab2189c778455b8aba3bfa2acc55906ae189476245598aae188c757455786a2188474d4351867e186c742433f867e1864738433f85ae185c72f42d785ae158c72442d7850a15847194285850a0b5c19f83511bc10a161428e1c85af155416b86131b49155629486111b1d14a6277860d1af513be275860b1ac913ae27586091a9d13ae1a286071a810d1618083451a550c060c183011a2d09de118801306ea09da0c1c2e103063412265c72903a614a2209c6b5132608d434486710825121e11a89990eb2121a1e1cabd0b690a3655e855482970a340a542bd87860af215cc4cb05710c9e277832685a313bc16842b589d60ad2133c2670c6d0b361338c8f059a156c65342e184ce0b842ab8c90890312042ac462b8c561562317c4810c5d19f6315862e8cf73c7479646699e363cb2333cf1d1e55199678d8f2a8cc73bdc78546619dee3c2232fceb90a8919767488ea68cb73a3c75346599d223a9232bce8f1d4919567328e7c8ca7399c73d46519c7a394a327ce3f1ca919361aa8e2685033664140464b9b360a02324cd6f1b0919166b88d868c87351c6ac400b801634da31cc00b1a6918de64782e084cf18dc1338c648c6f318463d42dd9efe0b721a5cf7d05b90d067bf8f8285ef3df47c14287850e347a169c2871a39002e143800b1a410a261698d06850f18dc17b834b06820a241438cce8c6f0b4c685463585a6342216ecf8105b9102e7b9840a8ab33d8c2ac462f9ec215622bbcf5f0aed18b67ae857689033ce4240462b9e6e12022b2cf350ac918a679985648aa73cc42a9455d8c4e3bb22a2cecb0a890d6e764835a88c73b1c231855d1da9118e2318ee28c4f18943138ec10aba3b42313c4631dbd189675586239d2e1886740861b9cda186672d86179c8a158e7178561850a38621aacde906a90d266f38348868f378c1a3455f9bbe0cfa142c3510abe15846ee82851be115862b08dfe8abf157c70642819b5a0a02181cdab06050b8e6d382e288a7368c16b43518c260d442b18da108a636ca2b1c5631b81184e6c586119aee18366b0860b9a96182669e86079a4e0d16689830183063402170cca50599060e2ad8183068a0c046638ca305c1060e0c18cf28ab732342abcc6118ed0a565fa829486cb2fcc14a42dd86ca0b742ab8f8c85bb0b747ca436586ca156c2ab8f8a8ab70b747c9448189023d342ad8f42890312047ab45658aca3d2c2ad8f408acb12047aa45538aa63d242ad8f3e8aa712047a945458a8a157476c454588c63b9a1adc35b0aba3b5a1adc4631dc90d5e1ab855d1da50d5e2318ee086ab0d541ab82851bf10d5e2b08e0686ab157c70a434986920d541428df686ab158470243498abe384a1a3c34706920a146fa43498ac2380a1a3c55f1c210cfe19f8347050a37ca1a3c5611c010cfe2af8e0e85030a0419f84531b750cfe2b18dc886070d6c18184531b710c0e2b18dc685c70d5c17184531b6d0b8e2b18dc485af0d5416b84531b690b5e2b18dc285a70b4c1a4828919960cfa169c18319ed0b36166834706060b8c66442cd830633d214ac2d70a8a154c1698295059a1592302c99515d5180e7a282db1e8d0f064be8ae107822b9a27bc4f715c904e611a818502b204e21d3c3a3074d18061d18ae914ee0e9a039c23100f601ca186c805061914e6571871f0a71145611880af012a01ca288c243028614442874485846a121227cc51515e11286572815309f110a6118842885430a84571429b800a0a6a1d0c23507410f9e11a83e687b70f6c57842938bd61d0c14941af928a2df44a641ad95c606b459881ae893b2bc42508b53093903fe07f8102815b08fc05645ff89422bc224cc49915e1128e2518af08bef001c41045f58db62b8a1afc35f15d117ce000882e8be3094c52345dd93822baa12ac25515711766002886489f7096427d45d591b62ba22e6c8d715d10b0e04b82c28553000415445cb91b22ba21e9c23502710d761ae8ae886c30d84574436386c62ba21b3c36715d1094612883d28b93092c35345c7846201ca019c22f006501ae001806a886b10d4577442f885e2bba219c43315dd10c62188aee8b8b08d43334237846e2b9211cc23915c90a5e0038296847708ec57243098612) (q (ReplayFast.packedGroup 6 0x4fc135820480df01bc571817f086502ae2ed895d128901be03785ed046a17ac11488b115d619fc425802d90ce00b2037c81d00de1d1416f406f80de1f9c102806d086501be219859315ca1aac3e6880914ae22c4037807f0ff208cc0768243012e0dcc05586d7063e2b9a1b9c22b014602a41b9850911fd20763598432883b0c7c57d441b8e8a1f742c9441784e608120f5c03f0809022e04384e709b61384237848b08f6124420e841b082e022c0f5881d0bda17ac11a8229103e2baa40ec3d3027a2b8c40e8ae310421f743f3820901da206c36b482195c61b5c06980eb15f603b43fc86ab0f99207e45888670f36212a40ec07f0d822024147407f8e8a2b94147824100fe082240dc0d301d62bea40bc27f15c9022e11a8069101e081c10280ed00ea022c40d84070bda17ac114881715d5206e05580eb0dad203635583fc8daf22c42c783c112ea2b9c18586d715c2013440640ab95f6034c055836b116208ac2c7897515ce2066185804d15c1205e433879b10951e2657582290cfe1e2240ac22907be212c409c8670be5203e4078aea9023053c57241eb95d62a5c408874503d609aa408c8b1027e204453c8a69131d2046102826a8bdf176c2f785e101bd203e53c874511622a5c534898e901b028c11547558d5616ea36bcae7028a0c442848b150b1e179c57045e9931e2a5c53445e18bce1d52203c5ed07f502d605a85e915c1070654b840714d105564428155038208b20edc5e10dad074e6918d2503a6076c11545198c661462401c20500ee0822400c10d021e2bea347caf110020f8c347850c90032bc425785ff094607a41ba468f86ea1a3a3ffc0f105c21e3464447f9901208ea3fbc4af06bd1ec64af83c106fe25321fec5e707f91e6e33f802c8c07176c2c942f795d6180c78c867b0f620bda3a4c60305ed18ae301862a8cbf1d2432f43578f361d241ab45538c06154a2acc7990f361d2414a874b0ab23c52231c74908c518d63cc863488a71d2c22942858f321d2c14a82851c6d0d1e3a583468a531e6414a85291b250d263a583488c9b1d2c32642d38f320b4a144c7990511060e14a879903050a1e3cc8286867f0a543a58799067e3a0a275c799052a13aa277c799052a13ba1a8c2950e961e641a842d7852a1e643a582d71cb9157614a87990ab915563cc82950aa91fd614a87990a5236321a2c799052a0d12180c799052a0c02170c799052a0b82078c799052a03c2321c00b0c85185e3cc874b052a185a33ec6030cf9120630184808c5f180c31745658c061592314c6030c51198e3cd86628cc31e6c330435b8e920d6a2a2c7491d7615123f9c79b1de51fc63cd8ef48ba7174c2eb82288fdf02cc1cf80da8fdb042c01e80de8fd705741e947e982be08ea29cc4c91b0114de570811f0a9a146a28ecae30a7214dc38f851c8b9b037458780da8b9717345cd85ca8fb72b8405981008fa7029c11547bb95c617d428ecb810a391ee65778451030e10b23dbcca10c76327a3dac0e70cf208323d9c98f0d2a17023d8cf2709d91ebe41f822c8f5b1fb42dc47ab852a1e64180858709991ea613580d68f4f021c04484fe8f4b21a43d1c9551289036606c8b1901b91e86040824504191e7e7168e510f2f38d470b8e1e8f2b393470b860a8c73102c31684590f2d002e3cc86390f3e34443ce879500151e7e169800a8f3b071c67e479b9dd2181477547999986039c66246038c062bba3cbcf8505b91e5614482868dcb1b9457445e58bca153c35147938b0e33fa025c04b006a00ca3c8ce2d1c691e3e1d483ab15f504be2f2854f025d1e366508111193d1e2e1d1839a8f1320d427e47878bc21794114475192aa1d420ddc0530f0906ce0dd81b312051e1601d80328f07225c1fc477f8b4604dc2cd469d95d608b434e883d038a2212024c035009200ca3baca2915d51dbe5718a270cf2101231fc2c7055118f631f863d15f91cf639e88848edb0c64115467389821292150cae30e3619cc1508b690be90b3638d822c84cf3a1c74e40f184ce03c41664365807e14f406b429586ca00fc14a47659c3e38d239bcd230e6e34923b1c0db004e035a0e3cd23038e34923b0c3bd098e0fa442485a104591d7e34189f3034a1c5a3adc90d0b4223fa3abcf011e251d560858ae089d33a4c2748e948ea712ec0c684fe8ea3210c0aa474f859223e2173c2ed05ce08923a6c09301591d2e6ec84411bb51d2675e83ad1d7d1d1e481817711f11cfe42089c88e7b2da4441473b8cee27fc2d647358b8a08a2395ce8b1d411c8e22584368e33015434942c985920aa2383c8370be51c162dc81510b751bfe5bf851c8dfb3c1437bcf171e4d0d2e12d822a85ef19f4314840b0c5a0bdc22c834a8deb35446b346f18b16237a376c4fd033e16da296c52d025d1ba62cf8b730a0911a6420815590fa055444243c595d20f141de858b08d11b961de822d1076175236fcae10c6616842d146db895e126a36ccae910822a1c27f46d78b4e15e236ac54d0e26058428246d395d2162c34f46d1816e02e411246cf8fba1a943ea46cd846e2cd411c46c984521af409746c78fba1aac3ea41298eba1a943518408824f04a40938afa8d8b1ae43e446c394ee2bc429181e5093d1b063e48b8d0f9d1afe298812e8d7b1adc35a82288d771ae421746a982fe0892353caeb15fa) (ReplayFast.packedGroup 6 0x1a5433b85dc8853160c214446d87760e6a235c65f0cc109be428848d16a622d4236826f15c62cc402e806308d62524040856b15c905ee058817b0f092166422884d15f51f9e1808345099a071c688446b891a11b4428826f15c62cc402e813f12be02044ae80d500760dd44aa8ae886f30de42b88ae8808b2b840808b1508d5010e0218045041109be246847708da1aac137885d0fce216457242a588820a92430ce9d10bf1fcc758846290bb008400c87cd101213dc42dc09315c92166010801909ea0824040426f96a622d457089750b1d0186030826e8d9b008400c8ae509ea024c366485792aa159a421c6cd15c9018e03080670411017602e806304110b3638f82cc8ad7008400c84f5015a024c2b5426f80ce015c104826f108506960d2822c90ab008400f801909ea1d321bcce9306f23a52429ca830b652146236848d09c60914572484d9c820c8472148459c86390418e8ae686430c8457346198c320d5a421c7cd101208e241ec0ab09ab21a426a47ff9ace35f23d6cae30a7a1eb237ecc750ffd095e3f886fc849f095c1278afa8e9b0e4c3a644f5848613d241dc24515c920de19584af094913ce1d180b909e520be575867509f920b657884c103ca1272415c8af116608a2414c229081217ac3e448278bce207a269c955114a1e942698228904b263c34a89f2903f22c44ba858e888b111457044f9952e13e2407c3c11162163a3d1c8a50f451a064ac8944880f09cc1fe440392aa1a02147c02b005e03520ecc1d503b22bea0a0c0af01620892045c7f11e0901be045806f09ce136c270846f08f61244247880f0282101c40f840315d60a3c09f8ae2903f2bac458881e851f039c03486c1144e13f41ff8a4f03ea29c4574858f010e0d8c1d488090ff61fe4572828f048e2bec411c253079d1f863f08a230b65207e0a084e7080e123c237806f101e124440f8a7914ee1a0420b8592903f29a454b440795d6263a0a0c5eb046a17b41148867091e11bc0378141080e207c4cb8aea903f17cc425480f94b6297438386e70bda050420488670be6212a383c9550d02108a373c4d3128a21a420446d7810e140a045c08b15d6263a2b7c5ed0bd608a2245c087011218da215c0fb164a03f20adc18502b5108e4af895506c504f62f6813c880711042308366838323a446f408b891e01bc11a808b080e17b42f5846f028208d4114884b10ce17ca0a0c5ed046a17ac114844110660d9a045c42b0ade022c220814101a62b8a045c56f085608d420183fb00de11bc24886e7046a0fec237848b0922123c04586b30836070436b840883831f2c2118417108625543d3408b846a0f4c045869103811b9e3738745152e29a20a0c1410bb91b9e57182df010e022457488430c6d1b5e42588670e0d15be21584e7080601bc237848f0add070654b81c113de212c204456f846a0fec1b3895509a610245348a9686cf2ba41b38b1b06c110ae248846f091e01bc528842b14ee2baa241c0a5063608aa215cae908562c6c1b08441090629e4575448385be2b8c5758a270b86039c20b859288572ba40438362880701bc273846f091e100c527842b0806293c27387a488572ba4434894512be021c1b14403880601bc273846f091e297421580870f4a21a4167836288571e94574413d822603dc09e442395d2021c1b0844101a5100e4588a9714d10dce02c845a859f257c4a240d381a62baa165c9f5170e27ba0ebc04d01fd03b65758a77131e034a037c06f15d225545758ae914ee2294574884101d904f63ee86a50f9503b6574890f0975034e2ee8b810b6d022e3f58ae480ff04f412184e280eb1aac571406f80de17b411a85eb0452101c575886710961e6a037c06f0846109404384e709b61384237848b08f612442478075101e01fc00e801b00d20814103826f0b262974572858f04320b7c57186ab101a1f34570839303ae15ba03fc3d3027e2b8c045807f0d822024147408b827e2b8c5758a27002e2b9c57580e7003a111c225898f11620ffc2c783c112ea2b8402682cb041203b457d80d301a20c3c1af82a708820b3c15a82a480eb022c407807504560dc41b58ae7088e2bec2c9826f0412090457242d5909617ca165c1f7046d075e0268ae6834f29e4534408b8e8a01d4572822b06e20dac573844715f601fc1208069040d01be045808709ce136c270846f091611ec248848f00de10ac1b98ae30dae01bc1788017046a22c440782d501ce2bac40f89451286257c0e5895512b625d40558a2706be2b84053844104560e4c15282b705a20b2c35885330d4616fc2dc8881034e075c1e78a6b0dce13f452d86c0859725d45708ae7009a000c1e08ae30806212c20486ab09e20fd4015830905960a9a201c97515c22b8c51388b110421024360856f012e1aac3fd84f107ea00fc2df82e50e36100c41142d591621b5c17883d3040e0814137880d15c20b5452d8ae504321aac24185ed0812212c2f9883515d5120e45882f1128a250c3e68ae712be25541af80a704560e4c24142d585e2164c45885ed0bd60b52411c4d111f920864cb802c903f22c42f685eb04521e6c425423795ca08ec5908236890701342b742d5846a08a434882d51096120c1ef81c10be626cc575481d80b22b82408c7f90c4d1b5e408813d07a501d609e83d300ea081a1b9c80f05bf)))) (q (q (ReplayFast.packedGroup 6 0x1cc411643d9827e0f6212fcd7304be35d22cfcb730b3d1f9e0d08cfe8f3304fc1e94713826e058438946db95e20cac36d474b940a282457e462d8592089230dcf0d1e26186a2abc62d08b1095e4e589cd04ad0d5e4e389b30fcd0a564e589b3138e1fc41ab874b052a1e642ab8eac8503272c4e6828085ef273417b47ab938e26cc3d54749939a1d222acc9cb138e26cc3f885588c1b272c3064285938e26cc3f882848a5326cc4e385288cab272c32a4465939611920c1c9b303050cfe4e589b3138e1fc419f44eb9366271c27544ef9366271c27743519396271c4d987f106a115764d9855c8aab26cc4e385548feb26cc4e387f4868b26cc4e38344860326cc18040f1936603c2266c9c70999190e4e386428017271c0058d471ab5185e4e589c713661fc430b440b939a102a22cc9cd08b1281e4e58e609407271c6a249fd938e350a4fbc9cb1cc527d602d80fe93e3258c36c49ef95e2128c5a1849a93db0bfc07f49e98d0627fc4d042d7938e272c4d98e2d05ad18e64e6862f0c71279e2648d5c93cb2ba45758841032608a407181690d3d064e0c9819509f9260e4c189e394ee021c57445498a9214b2303c60705c5277e29188410b6d277642089a6827704ec1e949cd9eda2a9c7b749cb9cae22d472c43739ada1122131c37315cd097e131825f0455271e69c81e71a7514e65728d5f1ad614e20f3c1e715c92716720888d1c85270e4028ae0938326343f949bf81163c5a1e5c3cb097526f657589fd0b6d1aa60c086a8838b182422941b5836a071416541c99a9213246a887fe837306e40e482ca937709ac3d049b993662b84645878d060123ee47e8ba911f526d63ba8430934b176c4d245f3845220ac2f946fd95ce11441758306847b13d411e42e193660b8437e49b398ba02d462f49b19aa6359c4bf49af8fe638e2409c8af102526b642482cb0246047c34a8aea9357200407f49a9900e28cc00447b78e821d0c11442e185c203c43db8c8a934f2ba44aa84ba934b1f8c3e6453790d214da093c801024e14124d1c3bd11ce23bc3bf49a193e22e844f9499f81ce13f24cdc185030e0f224cac18102fe0f22416caf107aa20b2462c7df0b2517461718d7d1b210c0e2e885ae85c71fc417142818fe219146b682811b0219346ca8651060611943f986571c7211ac72786651cc623143a444538fe2114a4c6c7f10605192e3f8864a93171fc414042d78fe20b5a2e8cb950b5513ee2e8895d129d02f629185aa80a302f40288032895712ac27d4989807a1892329c6b50619095e70f8e3b130e193c73186531cee195c745846b1d42199443182570e91261e71d879e930b2bc445885ae9307148c53c82048baf153c2eb4981879a13044f648cb91962eb44bc47399a461ce4692497f899235f20d2c705034a16ea480c90d02e624024bec4ad09f5232e46588c90b5925e646588c909f925de4f58bad13d925be486817311fd186e7918f2509da3bec30d4011865e2ba400b80110792255445a800112ce25a4575496b9c82390c05f876c92d329dc2f4472395de1c8c59c84c492cf1b9c3ac856e92cb17d44accb690b75252e08f81230dc924ce3ec87e515f924b6002822c9257020407049298b4e166a493c4090bd10186030885581022152492c24704822bea022c0930089248e13987d082af2b941218157046d0c465738311162a0512490ce410a0e390a489c059060d1fc66cf82731b390a1e3f882870d7e3462143c2871a611afe6918d25167a34422ebc5d70d7d244633f8734920b2bac33c884111eb16b45d684fc91e7148c53b83628c831904323822c8fd70c6457343d983c20f643f548e3810e09ac1028203967e080a342c8810d0a2212167c3a3059d23761cd83a5073e2bea211c95512be108c053835e91b721a429648d995e20dd436d472387aa1c8a46bc181037523560a0800c91a72bac2ee8b9d0b81177e2ef85e30451233e573805907760c1a056c8f9174a23ea042c22b09ea021402ec05d00c6010c05648c59cee3c9c7458f171d42218c04548c399fe15845718d2d1a5e071c688855a8d03038c34048c19066038c2f948bd90be22b62b88e9c8aa32b8c38d86750b75016e2a8805b15c122ae42783069147021c10247af877a08b442489028d5b2bac53b86950d5a03b433a87ae8c8b19146b58d5e91432554452894e912b13f40fa85c2911f148c53b882c911702d43e546639c822254721466182c605242ba465f8cbe198a2a2c5450cc50d1e2a2866085c70b8c1a342d385a634c23f8c2871a65198e3f8866288c71fc4783435588c63a64759434986921d2c1aa8e2890e30d2471247f38692388a231c4630fe50d6e75b835a84cb00fc132456b823a15aa3a6c0210e991ece085814101b91e6e08b879a8d5b1ecc57545e592c621c229bc6ad0bc914d608e8536837702c40dd45318a6214cc29a87a915c520863a185850d0d09de5788a77131e2982006c00d04ed05ee028817a83b722cc0ed46af917a20820adc3d902b5172e2e58ae88cdb1d0433686af0b890aee04482ba855f110456b82ae855b110456b82ac8ac318d42b0410195c2024c0804889952e16aa1ebc3d707b2089243fc2cd0f7521ce578850d093521c62c6886c90df29dc578486d90822a1c46f4865888e2b9a431ceb506b515ae2b58aea90a3227c2d383e88ad7) (q (ReplayFast.packedGroup 6 0x2b7a579ce211c2e2b22576c2290d3219c427e4adf8d0625da56ec5ed0bd615bc34c883990720b5256dc52314ee126a56cc05b0f092b5e57284c919fe0a241438d491aaa357c6b58d811b122a52393cca10c82327a392c7250e4e2bf256ac0f10ab52b4e71c8ad19c9e280a563ce7f0c210a461e4829088230cac20849ed895e021c10449c58952200217ec2fd13d903d65758aef09ce03d44aa886d92d2259c433884b0f3503d657784e712aa03d4569894512921e9443384130452161414988e910d903d667f80f518ea0b842b08aef09ce25545638d5f15ca36247978ea905120a1c6a484c91aaa35ac6c08a9515a22bbc6c48ae50992357c67f8289050e35246aa8d6b1b022a5407a8c7505c2158427385e7137227f45718ae10f1a322c1ab84a3148a21c42da81c51c42261c0058649069238ec3278655158e13b47868f5b1e5e3aa45738e2d08a238d477c8ad518ea290470b89c495ab15c432c846b0cca19f41a082dd0aae18a47938f170116218c7508e7f1d152b464a289490f4a219c5738e2d08a234442ad89fd039229144388e390f3e2b542648cff05120a1c6a48d551ad6360454a82e10ac2156c4fe81c9148a21c40058649069238e432786550f1a13246a48f0d19fe2b8c4ba8c8b06ae16d40e28e211cfe15c477c865708d618e470b886315922b4256ac97515c12b4e2f685eb0d32104c2b7886714512b467508acf94823a2a07acac71abe2b945778d891e5e139c26d80f50bb602ac57387a510ce111c2288d11141e079477c84c919fe0a241438d491aaa35ac6c0800b0c922a541a48ae304d6346405588670bb61e944aa89491c5a3c34754857112ea322c73f80f10ab627f40e48a4510e238e4327879f0caa195c70b8e1f1c6a11ac31c88631d423a2c5018a411cd229f404384af108a2a2a45ec61311792b1e577844b15cd27166888cff15c629f456489c5149e2b1a566c04d00d52a6e6a48d510ac62a6a565ce8d1d411e463c88a7c9593157c2bb8e2d0c152b1e52684ef03892b166a484ef038a279c3fa43b583e20ed2561c955134e2ade5b785d49513008404984f6876b2b9413f83b494cb2a2469149f79e3e280479047299a461ca469248d58cee1722460c013002a2352325c867023223021a4c64b0691262e4c583488c9b192c326440b931619321a0c40b068119564fb8654948327dc73c4a0393ee39da169c2d314050a1e1438a02931b365c4c649fd9a5e27f2182c30515c9249e4588926936726cc5744a3d947a2b8a517ca4115d1277e5178af093971dd44ef494b8256252a40ecae7078225d440e830a9197232c57545d78d6e175a2b5c1210ad5203e1dd880e8e9b007c3a6479b82261e6a4d8c9cb15d109960738264828f039c0a342b380b60aca275cab715c9128e4d88ae488a713ac229427d95c2200413e8afa860b357c29c89b11b2a36444c68a6483af2b8408581d685532b841dd80b315e207c40f78b4307920b9c11284a312aa0aa429183c5060a0b041258a1891c71534282454b895e238a296c54b0a592b0603d85148ae7148c2b98aea8e971d2c7904abf9d4239fc745463995d63be4276808b0cca3c5c31c4abd85820aa23fac7f508a51d262358ea10e9118e62768ab11e4e3d6c31c4a17953e285a55dc8090f912ae66be8606956f357c4d84ab5877a1a542c488de956739fc74345d9877a1a542ec822c956310244b4459f81ce0812294c22d000a13d2171c52905c5146e28884af0109146657085190b3e146a557ce8b08d63a8443186f79e1a2bac77c84ed0ded2ab648685d4944313342b1460982422882275c4eb09921822387c54f0e1d11663148458940f169c22245d9909220fc2ec426784ce0d6a461c8c313f915de7268a0688b312042a9840b0aee0d0422c82dc9557092c4b54aa99c2e0a0254eca9d08a52a9613f80fa849f2114229824f0c112a8e04b829292ff25fc5724aa188c63c5a54eca5f0c112a6e57284c91af92a66248846f04092a566ca898c95273c7c5008f20952334b44fe4a8b924a0822544c4cb1a4929f67258a06853f0a7c34a4a7b8ab6133253ac1e903da0892537c3c1071e2532532c7f305c6095a4bccaeb1082255436c8a870efa25e44d34a63840e2cc41044a61899a354a4e0cd951381297e26685b494b315dc22c4a559c4238d2529ce4b140e39ca527ce410632390a3cac795140d26ce53b89b2949b348c69281d3047e1ca2523ce8710c129166c882e2948713346a98d668e93218c332808b1e2e3c9c31cc6290c7109b6136897c8aab155422946f78cca022c37b87489483210453b8752947f3c7c5008f20947b1c6c33a85be84fb09f41454a3b8b420fa246dc54b11b528e613482969043169c4104a37900a0f445c987cc88c3118416c4a359c2e0b5a517c4b9095217fa306c60b0c1928a641982d49443046c1de85a108cd286e48685ca885710ac5704a19872603fa50bc80700110d461a885710c312856049822a94272a2c2d54a11812e02b22bfc2a3045a15342bf44c79092131a507c7b7118928365478afc941716741f44a09879a1eba4decd110aba26f2502c3bd0b1214024f8c169045127362b28638939716344f849c783d21e624b4c89d12d126f6266879306ad1e567168e211c6a1e520a7c97b001104ee0a7813a9367210427f47f195d620fc4de47298e52) (ReplayFast.packedGroup 6 0x3d457281bb12aa1b6404484130d42135454386d310822b0c5a682db15ea2b7435e8229045e236c1e2869513d21a0c302898f024e05fc4ca820f15c20aa424c85150c5a2602128c0b308d9083e402870e83772b9c57180f515de2b9425581bb01a9049e543895510822c0c093867109a906ee0dd8b09169a083c1f1830515c2104c140420f895e27bc19783310d5212bc0f285ff150e2104245826b08260a045708305027e083c4e341bb969a2a1c4aa82db0d421b643be81bb0c0a27a412883c4841f086c107428192aa20844ba84d51299094620984d515ea2b7457c41bb92aa1b64350884115862a1c0938b390d76104c26a8af5129a2b7411488e50a5a0f1434188e712ed049e26c8775119503961e088a081bf21c471c40d589562b9457780f515c606ec09383a30656021c257836915ce09ac25781e5010e08140738a630746255442082db088e113c06f8a77131e0ffc46989e90eea09b449280e506d613d4001803d156a035206fcb4d03ca12bc04382df05b61b6c182860507c2108457089e912ea179c40280de824f2b9c5718aef03762b944aa80f504a22b844ba85e7024e29dc2f4894f0eba1d6426a412795c62bbc0dd80f515ca12ac1288ae1100a179c4ba8b4d10820b6c093860507c20f8c21089e9050218144f48ae1100a179c4ba89551082022403d85d50a1a24341de822f0efe169c476881307d50a0606f852313ba0ef42a6877f0a0a169c476871310261af2093cae315de06ec07a8ae50956094457088050bce25d45a681e512aa210416d81270112122c2ea852315b612744ca839709b21dd414081e510a10a061e4803b0066016c2908505029a2b7a093c0f515ca2b8c57784ab0376094457088050bce25d45a6844f088e255442081270a4627743a989090e5239fc67f8289050e35246aa8d111a323224078855b13fa35446b68449001619142668a9b131a0d2477c8f5b1cd215c47978d89148a21c41408d1119fe03c42ad84cd099235240e285b51abd0a067108e3b130e193c32a8a030cae3a2c75083470dee0d6c74e8e8715e639ca093c1e513be09ac4f78281132a0e041cb803b09b200cc070843d024d037e3688ae103ca09ac2878a63048a1fbc01d804b006608ac02d800502ea141428c822d0c8e037a3f7c6d103ca08941e48073043e127a128cb4d089e111c0f2826b108202cc46b83bb1556094453b848b155e12a44e2847511ba090413d820d052e063c56b425187762d3446b80b3089e111c0f2826b1082277c128899515822c1c43988dd09162714120827b155109460f2884109b21dd421e82510916148c56d849d10a20f22128c1e513be20041dd826b12aa2104140852313ba1a7c48788cb01ce0834492839f0fde09442fd831d10f52b5e0cc84d8955f079416f8a630792090412388dc955707941f1850d07922b02554c20d031e0a5a428c13f138e086c271428183ca0b7c1e489ee83772b940f28aef0956255416d80f515c63aa45738e2d169a06ec04384af05be2c241828ae112ea253443488671a2233fc64480f10ab62b8440285e712ea15c473f8609155218144f483eb10a2169c1404aa999fe0a241438d491aaa34644fe8d511ada11247ad8ae304d614440438a63048a25ac77c82df001619142648f2f11b2060426c8d5f15ae2c2c0e483491c2e133432887f30b6a38e43038e4f1c3e195471a8aa8837706ec570897512aa179c4a443eb900a08a435e868907d626842a686949553195c53e8aae860b12bc0f288d706ea2b0443942818efe0ef20ddcae316122b9c7168ae51d5233fc1448d4903ca09ac6888d1912aa21045558e7f095603d45848f5b15ce38b45728d891cd23aa42b88cff05120a1c6a48d5509923cbc2768f0d1a2234644aa88410016148c0dd82811cfe39a42b88cff05120a1c6a48d5509920794571826b09da002c11f890d155a18242808c75011226e428789fd12d635445544281860a0224040894b0e522a446a88e171df2132c1404aab891627743a9850f121e242442a872912d62a446a88e7f1eb62b946c48e690ae233fc14482871a92355426484ab1e5e13b478680f500162aa2265caab12410c1667f8289050e35246aa84c903ca2b8c135800b0a1e0814531818f048a348c77c896b1c2e2a446a88280837739fc7ad8aef169a113c2238ae515c636243c68e690ae233fc14482871a92355426481e504d612ac79784ed1e1a344468c80f5001606ec182850d1df201ec2878a63048a25ac70b82811aa22a444fe8d231a4a156c26580f10c12322a182ce7f1eb639a42b88cff05120a1c6a48d5509922b8c1358f2f09da2554420800b09b210f477c8e17161a33fc1448287001635246aa8645081639fc734857109da2b8c556860918ea322c4dc835713fa0c12586cb0b152235441408845124224941258209010225aa585c26b1a4634940cc87a109952aa677c8aa8961325544364b07969a148c53b8adb10e610840dd4b0583e21452255caef08962b9a13ac27509552c0e26c87750e760552378c90d0de1049e02d81268e6b1af439a49c5895a2712580c5fd0c0500b634c802d0451104654b83cd08212bfe05d846c95f31af446d8228833f1dd42db84fd033e055257bc24b0a0d27ce34a869913e52ab62c48aac95eb26445144aaf94822aba1ecc17f07b12b7e1de88ed11de))) (q (ReplayFast.packedGroup 6 0xce400981ed006e010401c8103021e02b2075c3d5066a20da056c0a515d6289c220842d086e05f407580ef087e12b4138814705020ab2004c1630fde114405684e109ce2d6c26d800905e20244569895508822bac513888515c2016444c894514de239405a82a5056e0b440d1827d06120a9c572827f03ae0c4a18ec9c70f3a2a4213ecae100b20c8418e827c834712a41d783f2828b3cbc314400988a2058c57080ad10a2255426d84e100b22b940f2827f064a1fbc0b18ae1015a2d6c228889910a22b9413f81e515d6289c02c8441016a17b42f580450d321984193893710ce1354352866f053a0b6427e85c307e62a1c54183cd00120514228817d037e137c0de81a30436138a0a2c1a5121a0fa404b84790bc205141c9432795c22b9413f81e512aa226402c8a6f0ea21ebc494842b077a128404b83cd11f50c961b68263060e10ac0478093054a0adc16882a707e21fa42938247048213d4241841c862713d43f4414589ea0fb2004c9f90fb21f043e1848513b227444818009053102b60b18ae1015a0f8c0a28ad305d22b04572414588821fbc05683d502c62b8444c89551b120f8c04d8141191603c402c8f5b08a2051402c845107760c4c15282b705a20a9c37e41459d52214415282b7057e0ae416883270296110c1538307028a0f041df83b7129a0d4c2b88e7f0c0a0f545758a270cc23c341f18451083203ac1928aeb144e385c2768ef90cde13f416c8ae51abe2a1c0f286c3028e12e40438e6907ed0c9626a8231044a012c19288970a0e0ef450543538862061c28681ed15822b92056c7ef15d6110405682f115a60d6456d8aeb144e255444c84bb09fe06ec33a88ca815b0d4c3f7816315c2114457588e7015a016421684370f7221440be8185076222642c743b18782207418380eb011e0a9411282b903da110c24d84ad087d0d4e0b18ae10fde0984228805910a20d4c1e08307011e0a9415b82d1054e13045724353815a22644aa85eb0bda1fbc5758441129a13543378352875f12e4572407383da01ca1a9cae513de2bd2156c0db06ca0e4c57b887a81df0d4c07782ad075e0ae41d840ad82c62b843f7826115d6016422882eb07760944473831306a6257c1d2839f0f5e0ab415b82d115c202cc22083cd015a24e440e88850642233c04784bc805b17b42f5802c815b2b8405980ad012e03ec13f8ae4871319841de805515ca0bac57583e9012e1684421822d0bb2090c1228005111a08ac025838908b51986575867513fe170a17cc2f91c821e4204fc09f014a0512272c53b0cc221ea1fbc4c90c6a0a1c6a48d551ad6360454a87f3001619242058f2f04ae29140e489c719fa05f4218850b03460904271405d810201720c9cf2f085a095c0be8b031489058e2208aaf09ce1acc302809b07aa0f8c3688aeb144e22644ba86091616058c3fe880b15ca07940c988990c1225d45758a2712aa181417585e708a21a4c233890b120e1a9c337867509aa0ef4118853b0a1a21ec02a889707ee19820c9c7510d2a034c29586c30cea28220b1caaf0d66026c1ea83e316162b9455781e50d662264304897515d6289c4aa83e301361b4430284e705d6179c2208451129e1b0443488670f6e1a4c2338ad702c62bac513866f0326170c54186c315da0f3400489cf0159058e26a82310a1a061c0198431007e139443d869502c605243184b0b85d61144195838b07920abc02a82b706260b4415383068d27219c5758a270c0a0bac04b85a700e61354352850d0cde061c02a86930b8600cc34a803f10f605942df47af909e0c1a353caeb0d4e289457586a7150613f2359c97511322abc27382eb0bce1fbc220845115ca07941ac8955085a10dc4cd86b30eea09844f783cd0a461d6c27f84bb15d6242c48388cb0cde19d40aa87af09aa14ec0b4887b0d821f2c449880b12652c1e05384f49607072467e89c695f32e9c45380e309aa09e2557c899155d2bd634c82d895db289c34a829f0a7618c40a4887a89cb24245758a270882034c4e585c3119a097433a84e504860914001877f10a208aa14fc9f913f60a7a0a3caeb144e2b7c21f82711006051c1024adf84d6068c1024ad780b601642cd4ad383d207b41744ac384e61f8c06b4ab58a0e0ef429d887a955f25d42f3858e95532a1c576435986b20d0c24d4a2b95ca13040af82328fd32b9426087e894371f743db87ca9433079457247ff9aa21ffc52249c78ac2161c548498192aa1354537492995c22864189c09f014a0c4a022cae102120112473ca2b086d239604f80a50611214604f80a5062120de22887b9085a204e0c28224897b0a9c25b84bd04f91fbe575889d08821cc65138a7712aa17a43ae875909aa21f457a8533156116a62d48bb10b490406570810902011c3e3e58b7b0fa11bde3ef86d38bb61f2a35dcd7d131918ee0a1822a8c5b1fcc569458b8c76038216dc2db15dd146663a89b88a2b393c32a44ab908221f2236c3bd0e5e0a621a0ce3514a50b761a082dc83bb000c39881dc8843035457543eb83ca20da140ca8705010da66af82e28553201435a86bd0bbe24a2140c58b143506ee3a981550975049e74e835a81eb28744fc85b681ab2bbc06a845115cd035657380d501ea2bbc0dd8b4d024e0e8c195825115c2179c209895512ea208426a894e824f2bbc06a84ab15c6) (q (ReplayFast.packedGroup 6 0x385c6c48ae50992322c0788635050e002c6af8649081609fc0f2878d0ae239fc513884102063aa477c800908a202d42ed85eb18ea1a640c18661063a06146ab85391e5e24dc26a8a950cde1fcc27e82d90a562a1c0e48a4501963c3405681a31cd20cbc466819307e500c61b683070f5e098c21580a1012e025404981bb08ee02742508039072608ac145803104ae05020ddc1e5113225545758a27108206fc0dd824b0cea27fc1c9822b0b5a0c6c018831f0a4624941f984b914722bea12bc159037906fe47d83cd09860fca0ddc90d1569064e16483cd1205032e51589d713b62842063c17d037e06f2062c8d7044902b670b80f10c6a0a1c005878d03060c746ab8645081638b471c864f1e5e3be457584510a462a1c6a48d511ace35f45228e1f0f3e068c71a86551cd2195c043846b0cca19f416e85570c523c9c78b808b10c63a847458a4106a616d43d58cfd02fa235c2198a7515bd014606280ad15d62104513889907c209dc1f1814100b201444aa8451014a2b940f2827f008a031c2288aeb144e25540288277015a0f841f1814107aa226430288410cc202940c28f2f1abe2b9464580f10c6a0a1c5848e7f1e1a36243c68ea91c2e176c2f58c7503060c746ab85391382385c26480f10c6a0a1c0058649081638b471c864f1eb615c457584ed0f1a289c4aa884102063be443384d50cde13f45438d490392291470f879f04ae38d432a8e690cae0c142358cfd0c721eac43185b51d420d4c56740c786da0c1c3d7826303ae03fc21580a10456025c04a84a10a1a00e41e6803311f6032406380c30196243415640c595e222745758a2712aa210408180c4830b210423482be815b11445758841015a13b444c805101da322c07882771b1201647548e171df239fc2b88b0915ca357c0f2818503ca22644aa8aeb144e210426085ff0a4612bc4d3869f119619d433783bd037614ec433887b0ade0db43c141859e1a132431a82871a9235546b58d81152a1fcc7ad800b0c8a102c22887b9085a064c0c288d91cd10afe1de831884ef014457080ed91320292062caf115d621042a0827701da263c4e9864b081101465758a2712aa21040818451113203143028313018a181444c8aeb144e255442084510cc20afc1dd82f715ca0794555818700a200fc255887b1272098c44b8507077a240448184110ba90afe06283e307c21b44302889912aa2bac513884115c225d457281e5057e266c1c583c908fa0154019838908b600fc44b887a857f079444c895515c2179c4ba894f0c120f8c1f086d10c0a2bac5138841057e1a4c272431395e229dc13785a50eba10240f686af06262b82062caeb0296114444c895515d6289c4208731064e2b8402c83bb016610b44cd82510f16098457281e501fe09fc4f78adb018a033421585730976087c3da88ca864f22644aa8aeb144e210400484510bce25d44a7842d1432266c56d86db093218dc25d83cd11960c9c33784d4828f1f940a3431995ca09fc02c81e5129a22141e0881d0f5e10ac07f8319012e0e4c47d83cd09410ebe575867513fe14aa1acc52904b906ee57c81ba86a729f45798a4f017e097c0e24343913229fc48589dc867712fc1df84b08673264441c43278462169c3a78836864b0bc44aa894c84fb271c13e82e082c709cc0b143218e3e16fa0aac84114ee12ac0aa85330cfe20ba189c84f119d0be649985f4820f031408342f7909e233a15fcaeb0d2a0ad429586c30cea0f3415cc3bd098e08b2140ca8705010ad657586950b821fc4213428195d6289c482427d899e31d2113c50502ea0a7a02ec4f500ba08aa105c21b044e082a13cc57516f6150a101c7e3040509be5758a270cde26641ff42038ba61f2a0a3c961028d0026004814b15d507b62f3897509aa22820d1ce1f130e38ec501864f1d16195432e874882c7080c20b414b95e2227427c414794e616ca081c86904f103be57d892504d20822075c809124502b657588e7150e19e447a40a592ea179c2c7409990ce1eda020c3c5077a2ada01cc187102500de3ba8432801300241a188a90132058c5708059006e0bc417582af12aa0ad44a6833b07820ce4020803901f609fc572403780120d0c454809915d6058c5708059088211441578a27056e0b4401b87e30a7a26c44b1887b155a2144052845b060e0c8c28382a7049619d411585db04de1c8c35585b8814b258c2ed836c806f00241a18099055e0ad419d88a902c62b8402c8451006e139c23b848d06722144020803915c22b944218479021613d201bc16315c2016401b845b08a200dc7208e1702c62b846c48c8b01e218d4143800b18ea1e340c1831d1aae191420580090686026415782b705a215c473f8e691df201643f78f5b07163aa47168851083e19441538f2f0e46119467e86570f5611ac6a98d6d08922a543f98e391c9e280c7458ea110c6022c17b8f0110be3a747438e7305f2387c52284a31abd00de4aa80090686026415782b908860ad419d82bf02960adc16888a902c62b8402c8451014a03ac4aa816315c23624004834301320abc15c8443056a0cec15f814b15d6289c70b85711cfe39a44548ef9191603c43f78f5b08a20e2c1df83b71d520ce400981ed006e010401c80ad0c0a0f5423e847112f23c342768ae51abe210c12383f681d70c1c15383d501d6) (ReplayFast.packedGroup 6 0x124423d801501f6123c13b8ae5158202d43558393013e17ac2f681d11162032402f8ae30d56139c4af849101f6123c56081d1002a22c423d801903ae01bc3d8822510ce00d405587350c4a1f4434881f70ff1032627a822b046e015c0348809044a1f44029875901fe13543d8409f810e074407d802b002a123c237836706c60ea457384e712be22c402f8ae3091e11ec24884db09c22b9442a8ac100de0ba4112814100a6027c1e0892901fe1094064409f95ce014c572858f129a17ac43384d501561a942e28691046e07dc4928447013e08ac01a85ee84ef017c57184e711621aac0fa4233872601bc1158225008e03fc57241f58bb616440df875d0ad1074645884e7014903ee2738ae111620292048c4e71162029202bc01900ae13da015c02b0122044c3ac875d106613e2048c02b0eb222c427384090ade1e92021cae5091e11ec2488ac1044a01bc0348245046d00ae01584e70226045c08c88b112aa1354325894d11e229a453b8aea8057017c57180910d820744048859304e6123c021802b00fa2c14572402b802a0504112822f00be2b8c04886c1101222c4273802b0452163c57383c100a603ec2bc88d114d22a5a0e8c80515c105de15f8ae68087017c57180910d822024237847b092201bc03486ab0f961f740218232812315bc015c05f04de2b8a00ac05f15c6000401580150122000445884e70eb210242b787a481231b04137856e802b017c571802b0122005c00080151162123c23d849109ce2d6c57382e90c7e0b2454b81770bda17ac2b787c5095905de57288070596202423b896d02ee1d7413b417794d2164c53688cd126623f40e8852f13d50246289817680570004458805f15c611bc23d849109ce136c27084eb14a207d4155808f01222bac015844115c62bac51385c313f21aac5758a6b14e22b8c51382ab0002278c29487d90f820f3c2c745298f961c3c2dc85ed0bd62b8401f89110d222b9411b84f503ee17ba015ca790d82176c05a85e70bd62b8435289e30fa209cc5728803096602143b185ef075200ac0778865062107d62758a510002017c571852916b6005400b8ae705d2123c31f82c909d60004458805f15c611bc24884e709b613845288a4b0d560b2c1d087fb03ea15bc5728593083609cc04387e513da12cc1af824112be0ea457d8823129114a636085ed0bd612b42b744eb80be2b8c0bb80011162123c23784e7010e0d7c4af80ab14d22a5a0bbc44109fa289c575405f80be2baa055ca5d12cd017e275805f08de124427380ab02ee14a428380e710d2219c2048ae7035e08c433f84d5095914a64138ae08a4f21441b380a901460c4218ac315124907060448802835f021c16f80c482ef139c247805f09d61244237850301120b7c0bb882715c102ae275805f091e11bc24884e7116206bc275805f08de124405580870bce2b8416f8ae7018a230404a8ae48157124423784eb09ce22c4055826b010e200c4f6848f128a1c1c21180670382209c57041af95d2140c4aa8089035e0b7c570817795ce2b940bb80c48a0f09ac45144f9916220520e0c39300be01bc11581411311054e2c782930b0a0702062c2e90189031e0a980c689d72bac3a284c689cb01bc11244c794f2120a02fc05f0e8a2bac53c848289872b9c4078912890722c42f444338eea10ca187c03f07e9068e407830680bf120c57480870906123c237849109ce136c2708b5b14c6017c5318ae9011e02441558ae709d62b8426384e5098608ac407804d060e0c3c223803115c9017e1af805f06c2034400b801515ce0ba455e88b115ce298c05281a289df1af418644eb8bce207a272c24515c9137e4ae84cd84d600f41fa44c794c6090c57241a395c2130c40781a309ea2b920d1cae7009a068c18f803115c9068e18584470345130e2ed80b504d6200c3f6822a897b176c05a87a887970a641e544ad8d121cd2246c26b09ea01740a184e289072bac27388a5161111e6512831888b33c347818f130c363ca422c44779292231c481405f80ce017c1b0444385c218d468c8a9109d50a8657186ab054110fe29e8a270db910ee1d18250884f1d0c2bc441d8d7210b20bbc1f1158105ce0b981770b95106621d843087ef0bc444143f19abe1fd21f6c74b1e3d0ede570809515490ec65708c8b0f1a15721c4cae706122d34187435395c6103c35582f91266256217ccae30d56103c17c432795d2229c35041d383a6161c57140fb812e187c07d428b95c2016440b880f05150c8e5788a9713090c766a48ae51abe132419f431b98ea2b84645878d15890c664ab88528627079457242e385c218d468c8a910ab6133454d8d4909de0b8c4f38606860b0f041dd86de85ef14ec3dd428185022baa15fc009057e226442b42d9944e12aa15fc89915d6002417583250782179c570805905e22b74572823504fe0ba42b6842a855b135427d42778eb2134a064c0c90325098e191876c84af064c1e441c98616028418341bf8fc61b4a0ddc84f060d068e4928ae4832702c4019418588ca195a065caeb0cde264c27e40ad946224ca028c013002e014204ec4d5128901461f1883680130024575814a806313d418d892480130144273895509b62d6c2708aeb08a222640528ae100b22b940f2827f10da00c402884e711322bac4aa8b5b014a2b844368f5b09da))))) (q (q (q (ReplayFast.packedGroup 6 0x2b92048c07d160901be746865d08d6199433e82dd0aae18a47938f170116218c5598ea280cf19bc1f3406182fa10c202fc775085d015e2918a7913dd011654885871185010e6888ae319fa161c53d4035922a247457e402b906a0b5200ac01500ce2b8200ac46f092200ac3a28ae5002a003c00b806f008600d200ac02b15ca1d143ac875d15ce017c57186ab1162123c237847b0922139c5ad8ac105d2005405a814100c200042048057034e20f426a8533015604a413987cd15d6289c20640358a4a215200ac03501222b9c212849100561d142478ae515820ba43ac875d14b622c423785db0ade00041128053032613545148ae9010e0054073825d1532091406780448123124423d846f00be2b8c355802b0e8a2b940308ae71162123c273880f0dce100c211809103ae069a01acae7092200ac2478ae515820ba43ac875d14b622c423780c90bda176c2f3856f00020894029803515ce0004112805305d202fc2934035892200ac3a2848f15ca2b043ac875d14b622c423780bf15d2021c00a825d048a00d2064cae7092200ac3a2848f15ca2b0417487590eba017c57186ab08de11ec273806101922b94573880f0122075a064c1a709a6149a05fc9811156192a015cae700be2b8c355848f08de11ec24884db09c22d6c186813d005608c42f5841b09e22b94075806f05d2068c73f8d8900be33f40648d1115c6161c35584e7037e31d41868c8b0f1a1eac07d8e2d05120a1c68c8a911aae354c6b68449152a21c471c879f027a00ac2f5841b06361e545208e8b1a922b942648ae71abe28d473a8e871d46002c32283490c9e195432e8ea910c61514118849108f611bc075806f05d202fc0268e17101e0c740eb81d11d3e050442f84631e063c6433d81f91e5e11620d1c1a70402050411280530346014c21284470326203c07f810f01862a2a0d1c02315ce203c0d180a100ed08065738abd05562bac574896883f32b9c22582c7060d04f602f8ae30d56139c0df8ae71162123c237847b09222d6c11785ed027a13c457280eb158201bc11282e900ae069c055cae7009a1e94434880f15d20b3c043828f06be023c1c44057957a0aac3d28ae88057017c571847b092202ac02b883b0055015e010801f0032017c57186ab08de11ec2488056815702ac57240eb8042007c00c805795ca215402e80eb00ad07ce19f81d18c320a540ddc5711cd502ae02f8ae30d5606fc18688b1091e11bc2488ac115d619fc0dd8087002a039c3378679040e08a412180aa83772bac33f8ae914ee29a413789dd045223ac35741a795ca13d411584e300e208da01ac243006a13d20aac759074103ee2218a448193017c57180c915d20afc57340d195d225545758a77144e2774517815481930324247807d160a2b92064c47b0922032403786cc8193021c273882708de123c573845100be2b8c45880c905d2149c02c847b0922136c2708ae504fe03ec1c980d115ce139c02f8ae311621aac0fa8827016a00dc2f6846f091e114406482e90a4e08ac01a84090ade0f9c3378aea81a30a2c2c7841b101e130c0a081bb103a10ac04786cd012e2a5c1b0835f045623ec068831f06ee03ba07dcae504fe1282064c05f15c6027e15f8ae6810b09cc043820480cf139c45880a4802b021c03380151162017c571848f08de124427386ab013e2b94582824515d6289c0648ae3144e1aac3a287dd04b2189c20d8a79010a04f444585bb100e17ac371891110ce20d44e481f3081e07e44a98685039a2532064c41704860ff42dd84050a6602ac20487cb0fa217ac3718910815701bc458805f15c6123c237800110ce20d43578035044a213c115842314de1cf43f58ae700a60e2201ac01d00de22c400088670282089411980350f621eca04fc015116211bc2488207013e017c5718015092211bc103847b0e8a04f44088691083617ac3368a4b15d6289c3c4409f810a2baa022c243008902163a281a680ef0c44185804d00a608ac160822480cf22c402f8ae309ce176c2c880670eba15a2033c05f15c61f8c3014045960a0d8c1af8225014e08ac01a87b2806f09fc022402b90b61d1431388090471005623d849101f601dc573809f03a203ec00a848f09222b9456080671b12017c67e8289050e2b8c0e88c8b01e2271c6ab80fb04ee1e3463a87ab1aa635b42248a951abe128c522887109222b94264809f001619141a480871cfe00ac735846f09ce3aa426d84e1016a385c70f89871c76280c3278e8b08ca197401b8451088e112c7978d111e1a161c2298ac91ce63a1c75188630a8a02141c982fd1c82032413b80fb09c2136c248846f010e027c5728037088e02141c980b500be2b8c3ee82010156036a064cd4905ae184474f885f08c63c5c33d84591c5a0a52033c067044a014c064880f0152028c1c440c980ce050402f8ae3083612442478ae51582017c571846f08f61aac064880f046501de0388077046d019e23d849100de01a40338236819321741398062810b0dac1b88aeb01de1d142634037805603ec248848f15ca2b042378037004201bc0644037802a03ec13b809f016a12442478ae51582021c02f8ae308de11ec5ad8393006e02ac13987dd0c4a0214031803509c900de1c980dd01b600fc13981f7046e01a411282e9004a00dc20240c985d2149a055c05f15c6) (q (ReplayFast.packedGroup 6 0x116a0ccc199035916b668885870b1116a629c8a948b4b226445a8ae9095e0fce24f8b5b07e5010e02185b4867f0cfc0fc4035806a3a4a2cfc64f1c5a38e22ccc2e703b9156e170855a8b1b25fc52245899a322a422c0c3bb15cd128e2518aea8ae7079457243238ed21e042bc40bd810e08244f680bc85cb263c19141a181ce0684172456d81121b5a2b4c8f515d501d605a826b00ea06da2a1cae9113212ea29ec847106217ca297cd6b1b0114a66918d250e5a1ccc57e45279a9213242aa45258b1a183a28fc52313c60d7a113c22715c10a7e5708695053e238a14dc3bd147608b20dcc869025d06d642481b9036a0a6a0e1c04f038606f228ec799027e082a247c48f15c5144e57782eb098913e6341820e89ef2bc426083cc85230a44578417982b205e2155c2ab1579139622784e487bf08a426a83de86df3a4c1b78e9489e325d415644eb8e1a1c0c4d044e5897e12c2261cae71c5a25ac32844ad95e21d6419144a38b6e2e0c2e144a1928e2ea44a2449b8dd22b8201ac0351d29126657186a5144e19e43d64495954e2a5c2ff44918b02076a247c53d0b7111ee402840f0e2d11de16d835a88e719e40f7446f8d2a263c2ee4461971a16f222fc78709aa251a1b2c3a306c9116607b84d503e111362a6871f07390b1e449872f058d11260298ae688872bbc174842c8873079427140d38b2e000c0fc40618b6e034c3ba806115c510de3ba84d887bf20ac1d542f587be0c8a0bdc2f502f5106e1f183c887d7255425543ad8656139c02b439b95de0bac391435790be0b665638e9e857b139c17581dc855f021c1028983095e16aa0f8c6b10d4507be57186a50b71077e577844d07aa10d20eec32b087506de13987cc835b09fc02c81bc8093012411241ab8afa16642bc419f83de07c4174404385c2010a074c7ab06ae2b8a072c12302421e343938ae081ab1324572408d8b9e16244b186330a7a1f8c307407995d6106c03c82eb15cd01e644e807910ce02345758a77124d023644e8ae705d621a403ccaeb1082181403c82d5156101e6249849507c60f84368807915d6005406a83ad074626cc04485c70bda2b942b6894e80f30f8c1f086d10926005444e80d507c60f84112822f075a1b44575884101ca0e8c1d68aeb108229dc3a9808d07c60f84112822f0da22b8c354878507460eb4575884114ee1d4c30283a7033e00fc4d9808907c211cc24a801500f2104c2c283eb0451039616c887d15c61dd4354803b0f0a005424a83e115d60eb41d189b30112210453b87530c0a11cc03c84130b0a0fac11440d5873603942f38ae107762b9a046caeb144e14ec356407995c62bac53181ab035a023403c88d3036e10c434a80d501d2077415782bd03bd03963d180e507350f2e114854f0d910b4e1698d23050e0a2467f8cfd16763492158c03f05610d3e1e58ae885930d3c164407780ee2b9a211c0f9095901060208ae888372294584420187aa08021a2c345088503ee1a280fa85530aa45704037806e2b821d5c991005502163ee808480a30144577432585d60c9213ac3ab04e903d607a8aea882f1cec57544039466285a1fec4af0ae50fae44d8a2887cf277457443cd95e2117c24c43a995e216c45d585a48743299c5784091866202420aac6b502a9051e516814686870d0c574427984f22b82176c2ed0e31078e0f18ac085df0bbc46b4387913e20820fcc1f91d250df64448af086e3139c577436b803a00640e94367807e035a1b0c52314f2278c16f435b95de10b459c8436869719ac469431d86b63a7474f85711cd61842163ca310be1002600482c685172bc42d4400980122bc43ae875909a906c64c7888880131aac163828b15ca06c40018aef12720e5c1c382f1016a0d2c13987bf016609dc18e800915cd0d2e05983fd15c10c76570854d0a0a05841ce428b816a1f743e587410e8613520d8c92f05162bbc0d88ae5127224f4575834b02420e6418e83bd0a0202cc570875b079a0faa1a6c1e7079a295c24c434b87c20f8c368431d95d212bc1cb83870166021c57083630b42247c23341b195ce06c45728aef05160e5c497893d07320b1c18e834b0eba1d6426a434b83ce27bc29186db09fd06c65728aef05160e5c1cc8387016a02cc05c80b715c2110417883d107fa1f643f2834d00122bac0f388050a1a06c449c892f127a21a420489ef04c21b6c29183cd15d214041be857f13520d2a1a6cae9010e04f21a5ca31053106ce0d9822c868322b41ad433f8496165a188ca7f15062bf213bc27715d10a2e1888af105160c74577428b86220b1c0f383970732126c434886709120a2c36d846115d10c761f183e10da1010e4de804286230b1c0b4875909a9026e04d86d0858f02d416342fd8b522bc2164c441069a167c27e42c78166270c36042c195ce05f4178845108590a2e0ca89f084ef12bc0f2825995d2021c1af83631006029c02e42439e463d644e6423d95c610e43878533081108ce220835e8403005426083ea83f33a541bc834a83a32b842a785e30a3d06fe0be8ae283472b9c1758451119d019657483a300fa068c2e6836300ca1f4a0d1cae9074601f41af413d95d212bc195835e80df0d0403741298f9a2e4c3e440eb944e2b8c57786a900bd033e0f387450a1e2b92064cae30fc61aac28e40bf95c61aac2a840ab847a) (ReplayFast.packedGroup 6 0x77e0be81df08ba0f54160895510822b9c15f8469095604b41588547051a0acc44c85d283bf1dd40ef445d95de11742488ae3057e2b9a248c39b15cd11a60a486e288bb2ba41958aef0cda2b9209bca8710821bb44aa889908d21bc434e413185d610ea028c5db00a21c243ef813715de11743ef87cd0f9e04c43a0874309aa1a0222ec4e70ed21f3a09bcae715de01440df813682672884398405180a22bc43a287090fbe1172028c0510266139c57743d3877e39ca033cd190d4d01460338aeb07a604cc57480670e8601442488ae087a72bc453c8a971172263c1d0405195ce08c4028859880cf0f4c3a084d515d62bbc30587b7093208bc099874515e22b9457380510e9e0f842eb806687a71c243ef86fb0fa100ae43388af005504ce38487df0bb6120c09988670f6e1f3a0ccc15903320f4a3b6c09101891da63a28af08e67357c3998ae48ebf1d1426347558f7a095232ecae30dde1d52063c0c704550a46530865c83fb2bc41ea84e7052102ee0fe8a0c80cf2b8405d806704491d3e175870e8bcb39ac568456b94fa18e2251caeb10822aa209bc95d0bb62bac09b8841150e22642f283bd0ad61d3c20b42338946148c119406f899601ba3a8c0df0e790dde74983771d29149670f85248e67298439946d394c2288232acd510ca9149631986d2826f04dc09a85248e9f181421b455394b23cbc2a9406186b61814030474b95ca00645444749843e085407e473f95ca357c2648a9c8e7b1e5c31f473b89921ffa39ac58714c21cd238bca310e2d1cd66c48ae51abe1cce6b3873189921742358cd490d610b6616c885e88a7114c57242f795c6289c2a882cd05ee08b2397c44d05711cb62f38a368e4f021c3fb404795c202c402347198042007c00c82730fba01721c1c2f112be0e0c4a2470f95de11441ad405195de0bac02846279c3e189a292c7df0a49114e570878d18ea322c6c48ae30b0e33f42298d5e8e1b2b8c166822d0a761182383c94505e21c8c57342a195c61f7415046e98e362b8a09cc00f0d1a04e22afce210abd1b8e09a88808bb3017c2b442d98bb20b6236fc2bf05da2b8a055cae5142a02aa36ec96b15cd1b3636686348daf0b842d68cfe8dab161c56a8a5e8c9f344432746d38c7e1b367168e34820b2b841dd81d6815f2b8404a8059072602bc08246c3900a1aac2bf46bf95c6289c2474203822a045c3ae820281c72ba407185008d67079c40487c885c30b8454889fd0d7e156a1b8c98f06e22bc21b2c08706c91ac651085d10bee1ab6264866a8d4f2a443ce80f08d47254c4a746a194be1e742d24693944e1cfa13ec0f104fa322a342c4d5090511b6485872508d9083e35b820e88e72b8c5138472863f0dd4336403180620c7c27a4315952a16ea018c315006115ee2bd82cc849b16d429c419d95ce0ba40ce8224847309ec12680930471095612a891b122e08b233dc6b7146d19b626081e508a911ce29984728b87170c2e4466b9aba297a32ecae51abe132432acd670d7503c60788a9113fa1afc56a464f8bfe34644fe85ad19fe2b52325c56114c2161c67f45a98c8616a2307c5630b6a191429c860e830717fc0c1463f9ca2280a31cce51148118d672886548b3f21c42cf463390e238ea314c7f30b3d189e3f98e3a8c4b35fc4c645f79afe2912169c2d31aa9177e1698d5680170b4c0054287850e35522dac2871aad158e143800a81d303a42b145a581d216d22b0c0e91aa50b8617085608a7b0b8431a40f181e21582211c53d04510f2e2d28af085eb0bd457843698bbe0f2a1a2c34506d1046608c84228b971aac3fd87d90fa90d2e4c9834a88331064577417f82fe172a0d8c1b115e10b961728af08a3f29dc28f4459950a1f8207cc0f908b10c0e1818af087e70fcc578417983c205e20dbc0b5036d0ce644d8338808b36241708635050e17d402285f68c3f20ac052461b90ce182e45783aa8bef17dc305447395c61f7423945a98c8a16a2305c98b0c162a52307ca95131516a62d4898a8c17355c29c460795ca357c26486488bff03c431a452f95ca357c264852e8bef002c6ab86448beb2b84645878d030511862308ae28bdf12fc49241bf857e06fa283c6b507a1120e4ae85db09410ede4b28ae280cf2b841dd83b6805b00b40f28ae4805b2bac458802d0bde25a457484830a46131c2838aeb116200b42f780668a0f2b8c28380e702a900b62b7884b005917be3ac856f10961abc57544878d12121a2f4c96f0ba9085e3fd82168bc7021c25785e183d20b7a1dbcae100b20eda032c06507461d8a2ecc6131159011e570822b0726011c07f45d392ea25322dec5bd15e10b66735861305b115de570854f100a126a258c8bb15e1115625783f3002a0f5425243bf8aee38b43054223810e200a110c3bf08aa12c210ecae10ebe1b5411642178446088410e82170e3a24cc2fb446188c216fa2e7c32d066a21bc574434b93fe0d2a07acaeb14ee03d22e5c3e30f31171e5038ae08967021c25945c595d6289c1d741ef95c6044c07b8a270a6607ba2e1c24915c916f61ea84f68b77167c70b87f28b731e54739414f900a2a7c0a74419888e10620a7ca33029d116e574845b084116ce0a18438862f0c5c18a45b1810e0386085803d01c1116e22084fe835b21a42eb41a3821224aa050cae703460bac1dd80590142))) (q (ReplayFast.packedGroup 6 0x151c0bf82b08aa339ac52943f19e4615421aace7f09f90d163698354826735240994285868a0fc47108284856714f4159831680cf193c2ff8066852b0a54781855889033ca424041459e5205122a8cf290ac905fe793817e8a8f3c9c0a2451d9e02188228ace210c65060e7978182834b3cbc0d2450b9e5e18aa119c515046513f631a823288cb119411944eb8a2a195a263c6350cad12ae28a865886e718d432c405180a20dca1dfc3bf0c71129e1df8e74894729f473a43f784e61f2a099c4a30265071e25181c68797112c1e543b58fc60fda06ac0d515e104e61da8af080871a8402141198226046200bc0170271128e022864a893329ac5468a6886e30dc45744491944e1542239caf114d62a342d5446d95e222dc4cb83a088d31c74390857a808b011418b44638ff62bf20e3c6b1038e025222ec6fb055111665788a97131e29dc44e83a088872b4429281d302562934399436d8a7a0b842da805106e62a542928ad106da03ea1abc0511acd06ee43081bb06ad10fe08e8596886b129c25c83f286af184c1ab4433956608e2215ca6306c62c1c1af4427857e33fa20bc8db04590fde38d86750d5610fa1e5c2db13d103563ae88b90b5d02566a48cfd012a174406a41ff835607fa1e3c0a306110f162d08444876b29b450943ad8b061b921d4cad10e7a074c0d5825f0ba10dc6502822c86db074c0958a4c86ab1aec3568624864b1aac4d242799e0609e2099cae5064a04cc3c980948697022c27643258e622b92132c2cd04c90c5e29e86d685cf177c29c42439e4e3c04789808b04850ace15982e085831e1c2c7428d8c220a32006c00d15d5041657080b302090ace3ce8588856305ec16e42919d0e0474529404581e21e74022423b9e0208ea146ce9d06a90a2e231866684f3118c78c408b8116199a11dc08b1e3108e67468ea284673a2c32d41e19d163a8a0efc6430c91072e2b186448017002c32241a59eb219f20c3cf590aad060e7ad867c82ff3d6c317417b9eb6155a0acc943039625120a9c1e10a3904de483846c82631c9c574411981ee11ca018c3170061041e45883ca81f3045408c40e989b6077a05dc23915c9025602880e881270d2c575407d83d205fa037c5ed01f101461708560801b0034577404583062a42019c96d0d4500ae2328658801b011400684e715e21d1453c83a906e10036037800d0c0a01145738841150e0bac22881bf136a13f4338805115c20e1c26a8136801b0254573804515d201bc0288ae115ca00ac1f083e30da225d401982ed0a1a1a3400680970a4100ce0288ae1008a2ba41d18ae705d60cac2f3806f07c20f8c3688975005618145728ae30fba19e40a4861b144e03e414e87b700fa061c02a8033007e1dba03ecae315c2143403e823110161b3a03ecae30cf21f741f08ae90c0a2b84286868d046201f400686a50466025c0d289f913f6024a04ac75f15e1024e31e827880df01bc022874f15cd01be571806f057e2b9a037c06f008a2ba41d18ae30cf2289c57283ad065615a4220872680df1d7c578405180a2024c0374007800e142a049c045012605ec572827f016602ec1f083e30836143404a8b0502622b9c1dd8059020e2bfa098c2eb15cd02ee04980bb0e1e2b9a05dc04505d62b9a049c05115c60afc573406f95e222743a28a87051501460228ae900a21d7c5784051865604c4573402b80a200aa022caef0826186c2b782c115ce2b9430d84130ade2b8413f8059008a22644aa87a506da0acc1144045851a104c30d875f0ade2b945738ae1008a2b9c572861b082615bc146875f15e201bc3af8af107aa186c5438841113225540a982b080df2b84177823b07aa09fc0ac8ae8808b3c3464585ff00b209fc70b8d891e5e3d6c27681c71d5239ac77c80bb01ee1d0c4598a0f0b26163c63a87dd078217d40228cff085638b45488519012e024c12687330522109c70f852501be18a42be86cd00dd02ee30d84130ade052435e822909aa04a446d84a10ff61bac38488070e021c2c4a9869b0d9221e443a88770be22bf405d8a81078e105c3aa822c858319ec30f42b3954610aa158c45102fa215c3d2843309450a3657187dd0cf21aac1db86eb15c61f7433c81ef0826186c3db856f0d8d08ee572815f076908ce11985c083ff047419f415995ca1304336832f15ca07941ba869702b207fc11d42758016181a09cc3e30271077e21e827483331cdc39c819880930b9c02441d38046008436e411d82360474490412b824604ac49041ab8032006c36e402b95ca07940154199925a074a0a4c95b08b104d62ce857d084d01860a4813510f500ae577802b00c22b9c22881bf108225540d5406195ce2b9401582bf15c606fc377895510822a1c44c86f10d2a0184570870303be0bbc22880910a1a06620efc3c50db219dc3b885c880c3226415f8ae308a225d419280608357052409a887b07ee26d2015c02b15c61f7451386790cb9027e34d88d280572b945748ae70056027c1f083e30eda1534570409f805605f45728ae708a22ba42a681de80572b94573809f15d20a3430283e107c600ac3b681ab15c10a36573845102fa2b9457481df0bce1c2437d81288357179c209854f09d620ac11487b703561a520efcae10122066621a81990885027e577809f15ca16f43a284c6813f2ba40ef809f15c5) (q (ReplayFast.packedGroup 6 0xdc622882eb02fa039c4da8568836306c45784099801a09ac57884e700f621cc286809880f72bc403d8335016e01cc104821f07e50db61de85e9045901165708c8b0f1a01120c6c523095e1a7c0c683e686c312cc3c740a791e6029c28f4131814e04c21acc8b115e106c645881b086af07241c941659c5a037a0a8c0610e2205940a8406386c61d8c03187d2869f241c4b883e885631cfc158434595d6289c1d7433f95d61a541d783590a55066e0cd839d08ee1ba202bcf0d09da00b402b415182a221ea193c51315cd0c8e34a82cd045a1a0c2e142e78e3e01841ce408d811a31d20e0cae909961b7448687530baa148c0e0415795ca13040ab42a995e20d840d8429395e222fc3ae85ae833f2b942648d5f1a9217fc143852f033d089e35e86b283b703c468885870ac1067e078865482f335242ff82870c9e14e46888ae319fa161c56a834482930b8437a8a431a9205242ad416b857e344206dc0810212036a0a7c441091503ee570878d1372322c09980fb02930034688413595de0054391412995d20e8c0984123810e09c425a8208823304840918370813305e41e44057937e0fc201acad114a600d2003c00715c900d61aa84330c5d001e5778007006a2b843a08aeb0e860f7c2f3867a806b00d4575800715c20e1c30d84ee806b2bac0a4800715c220142f3897500ae18140a7861b006a22cc09a81db0b4e0c8c14f877d11a5015e0038ae715d22b844ba8aeb029220142f381290cf6194c36287cf0c3e139c195843700ae100c19f861b0b3a076c2d382a9053e05ac3b587730efe1bcc370856911aa100201acaeb0826052457085e7100a1af411487d10a9e1ddc3bd822711a5001e5758007064e00d435b86b507bd00d6003809915d222644aa86d90ece1de43e8400795d6046457382ef001a0d5c3558cff0d6a1adc1a78ea91cfe03a404c878d1a2236240a4855f0ebe186c1ef856f0f6e067c4ba8293191638b4735864f15aa15941738a95069216ec00384e1141e1f3c3eb80351df2061463a846b1c2e26bc1b68621063e3c32003c09105de143435c84d91df2385c4d780070ae5067e1ab86b70c361ad42b7882b069e163a003cd89001a34442b2840b0c52067c78684ed01220bbc28680e9079a12fc25c8007030a11ac332818305ba05ec2a389bf10c61cac221437785061392149cba910822a1c149400786de001c01a4357813204a42f585ed067e2baa1a7c2bd15cd0cfe20983de858f29540ea411995c61aac04c87dd0fa21d043a18aeb02320f7a158c43f1d0d026604c8aea826f38b43a8412d868e17ea04cc09915d222644aa800d100e1fec5c784130c3605241a1832710822a1c2b783df09aa150c1a7852d026e0ef45188a1d0d061c5409683ea83ab385c1df409981322baa0bfc797098d01ae3958863137e151c0bd82dd02fe1994235879706a900d67498e9506f20dbc1bb8035122a246448f891d04a628c44fc8a1d058e08b44008afb067e092c39281d5009a00f403540998826186c2b78ae7057a16147358d89001a34444028c8b0c9e0b9c54a85ff0c1e2e3c57385bb1cfe38b415e809918ea186c209856f0b7a1e346af83570b1a1d4423282ef02921d7c2768ea9100e1fec77c846b05620c7c78642b19df239fc33282b103060b740bd8547137e218c39580350cc6175a2c2c9551132210454384a10b1e1354149c29311d2161219dc4e1089e0cea2ebc79714a516f657181191435120e68885d680d701ac131c2630be1026624186f710d202620cfc44b07aa16f40cf835a87e305fc3ab83f089372b842a6871309350886141822087e30fc430546238a4a1d943958a5310c63a1c31146218e56218c4df834b03061882311c8610c4517ee33281270c550f4e1e98acb10c6151477c85fa8c4328fc31046238a8a2a8414586228c5f11ac43186650c5726fc311c1830c41154e55086228a17142c2a94625868e3a1c4df808b10c2188e2a387570a16188a240c5470902188e79185538aa60b72310c5470c1705ec16e46079c5a1d922fdc72b10c626fc334818305ba05ec51f854686270c4c0ab4557816a176c2e64239847213b457542b19df22bac21988630aae26fc78f834b056110fe70b855881bb0374574443b8d5620143974435886a2bc20f5c72b087e154206ec37b0875020e041862301ba09cc0f545f7811217ec1b345bf95c6287c39085be8beb00fc43f45df8b4e0f7a2ebcae319fa1b522e9c8990c1113a62a384ec8523115c16341e19cd214943b28e6915d21cac0f0829109d114ee571853b0e3e1bfc190456195aa1582190c32115c517062a8860d10c6129c4df8e870a8e06ec2e042c192ea0b021abcc8b0c9e34441d883570f26290a2e0c7570a163c8c2a982dc8b3b20ac09a83de864314ec190458592aa161446f424f8ad6093c1df426f95d2229413784d501a116662b88aca8b072b4471689ae8afb294c12f81c484873c341214145828a3be43ab424395422bac77c84ed048508e6743823910c61514430828b15420ac22bdc9bf0a8d002e169800a8acb177c005456380ce177a2b0c6d30e6219ac2fb425f83a606ac12f45518e5610cc2b88550863b128c2198e8706390c4618886928abf25cc20141b38e8e06ca2acc55f07a50dce2b883728aaf26fc334818305ba05ec2a38f2114010c7e1ec831e8563) (ReplayFast.packedGroup 6 0x6c2047caeb05c901963a28a7905f900ee458803b016622d404c8af109ce226457485810f1500ee01d8ae1100a24fc1f28507105500ee5708805127e24d445a809903ce22c45788007007608d4572803711322ba201dc82b001605bc45881e715c2201449e893f126a22d4089822f0d6e153c1b487cd0a0a00fc2fc803b15e2139c1d184af0d1621ca01dc89915d100de1358af109ce2b8425786db006e01ec1f0850510e61aa43688ad8803f039c237400b8076002c5788aeb003e2b844ba81d10812186a01dc00b15d60b9200fcae500162bc4458808f05fa02b401e803b161e023c032838f072a0e140058af1116202cc291801f15e229e4575401f819e007c01081090102036c02e85571602031c28b85790202000411340cf8016033c2f585ed05e9033e0058af10b262bac291856d014e18ec0b140ad811e01941ca838500162bc405980ad0ada2baa063c5e70d0e141c27840ad84d6068c57888b101c2035c25e88c50c060bf42918163028608ac0538aea811f01941c78395070a002c57888b10166079c3a287590eba09ac0f1808f015a002c578856d15d502b607080cf04562bac05381b0811f09ac26a8109137602040d180db027e155c01f803b12ba08944a7800112ea27d4364406580162bc4458809915ce0bbc03281e715d602260a582a901b901961728aea8017005c68880071a920b4c297800b1b122a541a48ae503ca139c0328aa7020e02240478c891c5a16ec063899502760f547868aeb1df22a5c208846709da2ba47348909121a241c05640c7811e2b9c04488050bce2b940f28065154e041c2738099029e02640448975002e20142f3808f0b36016c063800715ca13246c48d491abe322432786f50ba23444169852f00162a541a485bb1c5a1dfc0f28065154e041c73f826b09ce0cac1e4841b15d239a409f83d90ae206143a887a1152e3c3439584670c1211dc23f8ef9121229943618cff15aa0ac4096414f827618145758a970822119c24f8ae91346148c42086ed079626d209dcaa704c22a5a063c18101721e12047cae70166022457281e500ca2a9c08384e70132005c15e83bb05de0ddc0638ae915560e044ca83c90832017c1ad823500fa2bac16d84950d22210430d8523138a083c24585cd04522794214408980ca2a9c5728ae115ce0bbc063899507922b8400382ef15560eec2738377057a0794553810704d6026409f807d092a148c575869f0112106410689c50422023a063c2ef15560af457484e7013209840c78250811f08643ed406595ce023c1958e691cfe2ba42b88d89002e34440038d4905a614bc54a800b06922b942648d5f00ca322c32786f50ba2167c0c28ae1066a0ccc4ca88b503ca09ac08280c5027e0f641f1813b0f423c3436e822b000a2bac716895509da1d443958ef91c2e1d945298e87025a28bc0be4065811e0cac574800709ce0e04032833506660e2c45a8ae503ca09ac04c80170bce20144ba875b11f20fbc42780c7011e22d44ba83ef06562ba43ad814f15ce0cac574817d15d5053e04788b50656005c19a8333132a0e2c273809915ce25d440285e7029e1dfc2a68161018a01f41f1869108ee1c420a7cae912ea23fc483890b11f2213c1f7875b100a39a400383bd029e34446a482d30a5e002c6c48a950692016c30a8c891c5a16ec183844b039d053e29080c500fa0f8c34884770abe1b0c0cd8711032e1074392895500be2bac54188cb08b5031e222863115ce03141bb805b027e0e24183803105b61b0c21c820d0842148c0a7408f802e34440038d4905a614bc0058d89152a0d2457281e509ce06440038ae509ce0264063808f031e0944573419195c232242f3880512ea2b9c71685bb0b361dfc2d181d1042625d440285e7116223e447f819103861024425421387b600dc7348ae9113223fc1f781cf832211fc0e78f0d1df202b63948ae5099236246af864f0dea174468882d30a5e2a543a8855f01be39fc2b8890b02fe1cac0968e87087e1cfc56a8cff015a203201bc1e504d6139c1d186db095e00dc03d850c815b02b436141c389ce1f2437986f915d60e6c412418f8746257c44c8aeb145e29dc1d3890915ce05f603c84e7013205360168969131e186c3ae840906b61af41e58416811f001c063889903c602cc0f2826b09ce026457382ef057a09441dd8aab10e60e941cf837704c2277c29183fd15d60f9c04488c906b6111c46e89c50bde09ec106829701ce063c04740c7816609ac5748061074616c204cc2eb15cd023e57888730a1a148c2ec4065887a09b2030cae9074609da01bc0b9007609ac043858b09e5005e5728aeb002e07940f382e4802f005c573845115c2041405980a100b209fc01b80c6802f2b9c030801715d501865758ae705da02644588a9708a20bac006826b02fa263c2b6850f0412081416f80e700c202dc03284e7079201cc4da821904260ffc0e18ae907460962032c0b7046225d422c84ad07422ba415685cf00c901860068ae705da02642b682df04d6263c4588a9712ea1144175822500c20bac273850d06b5018622c84ad05262ba415683a306f609641af804f051e023c20f40178a4606c429185e712ea114417682eb02fa139c2578ae9113221041b88017136a25540c683c908620d6c3028aab0a1a272c05b80730d2a025c030814d0ae9)))) (q (q (ReplayFast.packedGroup 6 0x289c1ff409595c225d41e240938a3a1202047c00b15c501f60f381e505c9015e57187e3091d014e57089df135501460e981ab015500ee57285e7007605c449f894100162b8c570808f15ce0af40688ae715c2023c15e8ae915d6250419c8ae1011e2b9c15e8ae90ae200ec03e8e7f1b12002c67e8289191603c42da878d0bb631d40288a95012a39a409b872b15c60afc6888453087e3a1c093858703960d242cf81851df20d1c1dd810505d62bac27384c91a921f1c3e185ed02e2079c49f8931016a08a411a8d5f146a005c1a5805707aa130422583db062607f4447838100a602640e4809281332ba4484853e811f2bac01d85ed15e2102422c808f08da2a5a049cae304560e4c11f85f501b1023e01d85ed08122ba404c80870eb2023c2918ae1007601f40058ae3010e0e8c4a087590bda05c433f84230f8e1f0c2ed81e7016a13d4103825d012608ac1c9823f04ca036204cc10515cd024e01d8a4902e217b420487590f8e1f0c49f89411276002c1258093035226dc38281b2812719fc2f9884a811f00ec524852315d20e8c0b8867f127e250449d808f04b6240c425408f86ba11042f9884a81131024578407d800e1da2032c339045219bc07c40618c260d0201dc00b15c617b42f5803b0bda17ac34483df15d500ee5758699090a0f7a01bc90908d21c5c14c401795d239a42b8828c8017005c578800b131e2baa005c03b002e00dc1cc809915d60b940f380610016005c573806515c2179c5788aeb05ca05b400f844b0b42186c54b85df07961af40da841680c30d6c1cb8b2715e206c4154809b0a3d00de5758017006e005c578898f0ada0194570800b074612b42ef86b7011d00de22c8ae8803f1d64283401795ce2bac273806515c2002c04c8017011205b400f823500fa0f8c348803714ae2b941ec8477041e25dc4258228806f00dc2918007003e178c5748841027e02240f3826b0076018401b801f07c601f4005808902da139c0328ae1007616845b98ae5043609841c0839701590186245820c806f007c1f1800700fa04fc04481e704d617842b6849d04162b9200fc00b011205b40f384e7002e019457088050bce026400f80b701720e5c368850d00020d3435e85a116e62b9401b806515c2002c044801f016e02e41cb86d115ca16840b6801700021af4273850d069a079c40285e7007602642578ae900c212bc574806515c2002c044816d0eb207b2030c1fd08ee126c15c868309f227ca01bc8730ce6296c4d684770439007e005808902da079c6c4801700ca32243278d110ac6001c6a48539152a16a42738ae10bce00ec2d08b7315ca357c26486f50ba2167c00f8523095e02b41d38ae91cd20e040c789090ae20f6c276861b018a04747168921039e024c06b401f8112079c005816d04d6139c0328ae1012e026401b80c7079201cc00f8873019e2ba201bc08903ce0194570800b15ca2dcc2d0800704d6139c40285e701320174011800503a607e44fb80c5065600dc03080790299035e2bb8228819f1d640f640c78302012a062cd89002e0194644864f1a22158c0038d490a722a542d48ae100162b942648d5f0dea17442cf85a11cfe3be42738ae91cd205f40c2839b1e1a38b43a8872b025a3a1c5298e170ec902b61358ae1100a179c29184af07ce1a7c57488c90bee157c30d86bd0372279434c848914460a7c2ee405d89ea09ac2d9805c8113019457088050bce002c3e48ae10d6a1adc2ef401f80ca2b8440285e70016025c04c83a30f16021c1e080ad0112002c04b800700e6178c257850d044a000457580c5018e2104003801700ca2b8440285e70076026453b8ae50a96182400f847715621adc24d40c793de2b92062c0990016025c03980070a1a12bc3c583c1010e0e8c0328ae10bce00ec0628ae504ee152c092876301ce171c0aa82ac818b27bc5724089810e0194570800b15d6022435a86b70bbd02b62e68535035a02b4039850d15d62b9c1ad839b060a0b6c2ef8695022a1a2434c89a0815b019457081ad078200ec0058af109f6219c20485a709dd023e2d384ad07be1354298812e81132bc40328ae10bce0f443ac800b02da079c396809900760e8c5728aeb0f160f0415684d50ec60d9c450812f06d210ac33f879b0a4623dc2d5406580ca2bc4062806501320224291808f015a2bc4003826b15ca079406380b308921e12063c3c90836054c24e40c595d20af457340ad80ca2bc4059800b012e01cc05683e107c6031457340ad80ca2bc4044852309ce27bc572408f8112148c0328af109ce02cc005809703022654039850d13de2b92044caeb15ce186c047803b00ca2bc4003884100160af40b9863702ce022427782bb0b2a0f0c161408f80760194578895509ce002c04c816d15ca023c0328af103ce139c1ed8995064d023e57382bd05de0f9c55588ef11da11dc4bb868909aa0194578803b00160ce4573856f057a253c47483e68113176c2fe859280cb02240328aeb08b10226044806515d6124c23a8497066a0ccc195800704d6139c005809914ee2104281856d01d6059c10282df133e0f24117867e8113139c0328099031e0944573406595d2019415e8ae680cb00ec04c8065072a2bac17281e715ce0bbc04440658076023c0328aea811f2ba4059826b0746021c0708ae515d6023c0f3842b0a46) (q (ReplayFast.packedGroup 6 0x2c5718aeb116200244af83a30c0226cc57488c90c36289c4b4810308110026008800b15c6005400484af04dd0026575800914ee25a4008800b15c61aac3ac8015116200b40268ae307be0f9c46d8a270a6628f41de404d80da2bac4c78a9700122b9c008800b15c60afc4d686ab1162001c0f28087057a2b844ba880d100a101c0b1844d13da039c3ad8322801300440058ae30d562b9c0088ae9057a2b844ba800b15c600b40038087095e0cac1b18129002a22c454b8aeb00ba0044574832b0252110457382bd15c2021c2578363002a22c40058ae315d6263c016800905aa121c406880506d21b2c026405d80ba09cc3e684d70c3613541ef8549144e07c411e84d10c3a23fa02ecae9010e12bc0f28ae31006081403180e70fc61afa026c00715d20cac09481e50f9206dc52882c8802b0044573800b15c62bac01680f7022e1d7455886c115d20af44028ae080232b9c00886ab104e0134574895515d629dc35b86b507f600b442b8ae3171e1ae44c7801500f2210451786e708ee017c38785b7012629a2026cae315c20bbc003826b03ca00b400a84af13da178c28880910eda0dd428682e90556203c252805d072601343a44011904e0042023cca1193e03943238322802300b4570880f15c2033c0488007095e079400880470bc609ac0d7851b05de0ba41ba83e10555011e00a8ae106ee001c06780870abe22c454b81e515d6263c0168ae3008e016c30d858f144e07d4037892712da02b42048983017a039c12080b8808f001c0168aeb019e12bc2af88b103ca027c57080470222043c0868aeb15c6004400a8377005a001c0678087095e157c45881e5049213d410b809b048e22c413880cd00622bec223830b11ca0c2442b807481370814073858f03ea25b404d80b8813f27b412e827307ee1f343fd809b931e00b4528809f0dcd01d6051835c808f2bac0368011002a2b841bb802d000e033c04884af0abe22c454b81e5131e03fc058850d008e001c0168ae303ca1d244f6861b144e02b2023c4a5018e0dd401181f90136011c157827107ee01d401887fb0712213c165869b0dcd026e11b806909c5011e00381d31b1201b46a48c8b0bfe0a1c2978a950992357c0ef834915c6161c67e827d0dea17442cf8e7f11623be47548aeb131e13b478680e71c5a037c275846b0cca362464585ff050e14bc54a8ef91d52026c73587510e56218c2a988611d0e362421f873f03ea1462008c01500da001c0678e7f15c2024404384af1b12352464585ff050e14bc54a84c91abe077c1a4878d1df207947548aeb09da3c3400c801b003a0dac0d5804d0216075c023850d01822b840d5836b00da001c0678e7f012212bc6c48d49191617fc143852f152a13246af81df069222c477c81e51d522bac2768f0d002206bc5718cfd04fa1bd42e8859f1c5a037c70b87650ad60d5423586650b821cfc0fa8518818312943a489ed14c6030467e8e1718ea1464314813302ca1cfc0688e2d14aa0b1c306866506aa036a068cae1021606ac1b5801b000636240038d49191617fc143852f152a357c26481e51d5213b47868ae319fa385c13e80d10dea03f42e8821f0c4e38b44f68765018215ac06b85c081b70c7432f40d78a321cfa068cd89000e00b46a48c8b0bfe0a1c2978a950992357c0ef834904fa1bd42e8859f010e12bc570878d11622a5c0f28ea9131e13b4786880904fe1f340db83251a22058c4d680bd18ea0c6c14280e706461454090856b146a034c0f584ab09460c7431240cf805a2bac57489690eba1d6426940c783ca01740d380c515c502e6571898f12d212643e58ae91266094c2df8361061d02b6571827307ee1f34204806f0a661032049c69513aa0542036c0ad104e00b40498e6b015a001c64581e515d219b400884af06622b9c57081af19fa067c6a485ff050e362407885a90992357c37a85d10b3e39fc57185870172146439f813708ca031c70b855908663aa4431854502ae1304174815d046e091436e8e8705e231d4355878d1176163c1c1856702b225cc716895b0c1a06ec036827303ee1f340ad87fb1a2207cc13c83ed0516151c2858f230a3a0a5477d849101a501b600384c103ca057411b824915ce024c574866d0662004425781af15c61aac04383d5002a08141fa80e700da00fc0d08aeb05f210dc51e8a6b151a0c8412a89fa818f024c056800703ca2ba43368011095e0cc45738ae1035e0f5400a8ae30d56055c2608221010e22ec225802d018a163c407807702ba08dc055803104e20814036842c815714241fc82c5009a069a03bcae1028201dc0ce82fb0155020e42a8109048a0cf412e8082818b1c6442e40b995ce02b4003809315d219b4198801103ca12bc0d78ae30d5622ec0fa4093898202b400381e5099202e45718cfd15ce0afc6888e17051216b444e86ab03ea31d42ad873512aa03143038ae10f1a161c6c4831b1a920a1c29c8a950c4e07542d4862906e600b47168571113a1aac0fa85871b12001c4aa80c50636322c5708c75028e3524754858f0dce357c0ab896d12e61f242e582d71012129c3a585990dba218c30b854510c2031c13c896907da3bec1458092818f39fc0f940c58bce1b9c18640b9913a2b9c09a8857005902b6575800b15c608045748a7704de03dc08b892681570d5c07f409b95d6) (ReplayFast.packedGroup 6 0x441f183e10da2106c19a82f315ce012c27a800f15d22bac420847108fa05040f286050026001c246843904ba2b8c2e28a270ad20a74295889515061c344fc823f045601c43fc801715c2069a00bcae3002e01744bd835280271aac0058ae280232b9c17584e7085a11446c4801319160104008800b000e2b8c67e8d4903b5004600880071a910046575801309da0bac273842d08a239fc0078e6915d215c42628d111916158c6c485a90a722a540168ae30d56167c0c2889900be385c42089550a4a1cac01b853b002101060f28ae4806f2b9400284e7028e2b841dd80b305d610b42278447098a3c34217800f15d215c47348e7f006e0bfc7208e2d0eca294c7438ef9025900de07f8053072604344e280f300fe200c46e80c304ad00b670b803680270bac273842d00be003c009802d00162b8a01bc629006d00b616d845115d21aac40282a3089a0ef457589750abe22642e9815d0ec220fc5538a8f015a148c2a182b512ae25444f0847a80270794572400f95ca139c195800f154e02e2007c4e715ca0cac00783e1095e0392007c02d001e004a016cae7057a32240208d110ac62b8440282eb15ca0cac2738d890da2002c003878b15c633f46a4817907720ecc3558ad503ca076c0a180fd0c0a11340168899068a0132016cae50656001c3368f0d09ce079407e812f010e12bc0058ae315ce0bac71683a31cd604a43a8844102ca00b457584ed0c0a161c0038d491df239fc6c487750cc2165c395812d1d0e10fc39f402d805a03bc2238430805b09c4016404195ce0bac19584e7057a2b844ba8ae515d60e8c002845103ca12bc043866d017204bc02080fd027a0d8c25f800b007618141f082a50c360adc16882a708620124139827104d2206c20f805b100a11740da817505ed0126273800d15ca079407e83e307c21b4402084af15ce0cac1d1827700f6012201bc52503361cac01b4061801605dc571404195ce0afc047403782ce218c2a280b6804322642334017889a0a6a008c2a1008100160058ae3002205dc572800505d62b9a002c01112aa157c0058ae30d5622640028aeb144e2104573801706fe0e441dd8ae1100a174c0ae82e705ee2e1c11682730fca1f6451e85f7006e0d942804017800e00445758021003a2a4c77c8d49001633f414482871b122b8c2d48539152a385c3148d111cfe037c44c802303f2074c00284e715ce38b40e489af00b6066400b81210ba606345708c8b01d607740ed8f0d1cd2078404640179c2e36246a48cfd05120a1c5718539152a26bc26486ab0b0e344427382f7059a1f8c1ce8c75100a03ec5708c8b0636357c3b2878d03ba28d416381871cd2129c0308613002e0d1c04540df95ce0b6c2258d89000e35240058cfd05120a1c5718011057e16b429c8a950b52161c6888e7f003a008c0fc81d31c5a16ec0b180df033206bc4028126835f074c0038d49001633f414482871b122b8c00882bf0b5a16a429c8a950b7638b40b180df03321aac2c38d111cfe007401181f9000a0574093c00705d635240058cfd09ce36245708c8b03ba2b54734873f0ea210fc3958e87024e151405b408d9b1209d42058651030a0d1c332812d024a3a1c2a38a53137e1d94431816302ce02320d6c25f0aa906a62b5806a834b061409841a3895e088a08fc11f15c60c8417b82730f6901ce1e48073044906866c48d4902c506762b88abe8337149401541999cfe05b2046ccfd05122b8c03382b30b12322c0468198832f390c43581c08323074c0d5848c831f15c401541879cfe1caa0c1cd1108a5060677c8863068e02da0bec5871abe36246a485d102c605240788c75099e322a05bcf0d15d63be427680b682f7079431f856b1cd2074c0d5851a82e73a1c0dd41718ad615420b7c56b0aa2218a0b6c4eb046615c42f2416780163aa20b2ce6b1cfe11920b1cae51abe1cea008cae9010e12bc19583a3002105866c485d082bb174c2bf40a991ca0d7405483c682b724cc23c84630f99056627a812301dd05565708c8b0f1a0b8a05bc66502a901ce05b807282ab15ec092401380260cac25784e703d2035a045c08b047604ea0a9c28b0277151c09240ab878202ac5734125827604940d2409d92ba02720a8c2eb05e22512004c0090471053e18182af15e1046e1b68ae8823310441ee40f982360462053c0f9014e2bc200fc01f15e104ce0e38132829b0a0c19d407580ea12b20a3c1e50012277a0a1c5390b520c52099cd110aba04ca09dc13b05b9050619b84b0827f3be4096413b830e00240bd407b801201ea029c00900a504d600483d2825b0024096406b801201aa098c0090c4500d60048034825f002421a41258012060a08ec20315e103d607a8af0822700241f941118ada2bc2087c8b115e1042600484f6820307d457840fd80121b6a07cc9e315e103ae004882c81cb00244f740e192ce2bc206ec82715e1036e4508af081af002443940d1901e2bc2067c6af15e103364148af08183002434740bb8b222bc205cc009082902b6004849c8147265c578409f8eba2bc204dc8a515e1024e4c78af080f329c45784075933a2bc2037c75915e101b642c80bb0db9018e29e824d0a5e0c5c143800d1a9101762d0834e809b182421d400980122bba016c4dd12f9005673f8571148d00260048ae4802304c41b140098022))) (q (ReplayFast.packedGroup 6 0x55c062832f00ed00ae2c780b5016e130422a808318ea39fc002800703ca13245758d491d52357c0ab8a350dba129c0f9801504f228fc0a9401395c62bac51389551082040c004869915c62bac00283df0cde22644aa894d12da25cc2508a270d5601943e183b706321c8438e84570621004664584c915d20044571858719fa03c40038d4915de2b9c15f8d1115aa1b4c0b04011800a001c6a48cfd05120a1c0e58e17191614e43268ae315d22bbc57382bf02f218a46888aeb144e255442081030ae239a43c684c900121aac2c38ea9006a066c0ce88630a8a13b41ef866f1abe015c63a85550ab2005414581250a8e3be411d4009800a001c6a48cfd05120a1c0e58ae30b0e385c5778aeb022a045c45982c115c2322c3c68ae71c5a14e4326804900560014575804909da3c340038d4919fa0a2414388b3022e04541608c8b01e214e42f58e2d15ce385c5778e7f1b12058c54a81430012189c42b8e6b1df2004a004cae5000a2bbc0038e7f095e01244598ae7022e04541608ae1029a07946a48cfd05120a1c0e58e17191614e43268e2d1d52067c31489af001212e40298199002233f40788007034100463b2817110c6151405b4009800a17ac459858f1c5a385c67e8117022a0b046458007033e26bc6a48289050e072c07885390c9a18a45728aef1cfe12bc575804909da3c3457383c115c208c457186ab1d5206843b2802d15c2001400381e5095e044c1978d891c5a385c67e8c8b033e26bc6a48289050e072c29c864d0c52357c73f8ae7029a13245758ae3144e3aa426d800908a2111c2128483049e071427e8011000e12bc0f2803105fe27b411b843904ba09cc0348405009a0892008ce4102e218344318545094e05cc020400989b6001c0f284af15c62b84089832f018a2b9c0a683c1191600240188237087201c40348076801336240028e2d1c2e33f4003819f135e35241448287039614e432686291abe39fc25784c915ce3aa4720881d002215ac0cc8483018e0714011860d03f2129c004402d81823be4058801303ae39ac063857103a606a2015cae91cd215c44aa82bf009634440bc8c750c5200b40aa802b08a6385c3b28571000a2bac7868ea91cfe04d2029c087108a21340e981ab02b1013601f819280932bac00288b300922ba44aa804b18ea2b8c2c38cfd022e04541608c8b01e2001c6a485eb0b1e2b9c57782bf1a222b543698289050e072c70b85390c9a05e431484a110ae15c473484ed15ca13040f284c91c5a2b843c680f70d563aa46af8161006a066c29381870ab2218c2a2804d02d20fdc55d874b032e183445e828b024a151c13c8d8906a1013600381e502ae2bac574884112aa0d0c5738aef089613044b6897315c6289c35580e3129613fc486890f0a462a0c17b82cd10aa1f6449980ab08ae28c4131404b95d22b8c1da80f901920eb2024c00515d613b42f588b30b1e2b9c577844b07aa2b942608117022a0b04570814d000e07942648d4919fa0a2414385391c5a2b8c51386ab0b0e385c75484af0212031473f8d8909b605f454a814302ae189c3b286dd02e206644318545009631d44ae805702a2012412e404b800a001c0f28ae102ae1b746c48e7f1c2e352475489b90e7e18342538e8703760a2c09285471df208ea024c031015501065508669028a049201bc1d30356001c27a81e51c863904448866315d6064412e8ae306a6289c4998318806b38b43a8402d9a2233f40bc82e30ea10096327842701e1008611d834b09d2049200bccfd05c236240038d4902c5004e0028ea90eca1cf401a81ff00d500461e08975103100160028aee801f352402181330eca15f421f400595ce00440738ae5000e079400783a3000a139c07e8087065612bc1f183e10da20af4570860515d60464336800b00761ae4009802501ae101c03d401395c22b8c5618a2700ae0edc0da80bf01b20b3432080948023003c57281e5057a2b84257800b15c60214406400f800e2ba40058ae3000a06fc67e82890b5a35246c4816315d200140df801100162b8c4028cfd1a22003c2ad832518e9003e57485711cd239fc6c480071a92002c67e8289050e2b8c00281bf0a722a542d4859f030a3be4572800f00221ae4402844d0ba611fc29180eb1e1a04dc395812d1d0e002c5718587000e35246c4873f0b7100460038ae5001e148c0758f0d1b1235240058cfd05120a1c571800515d206fc29c8a950b5215c47348e7f1916076c2cf818515d613b4008800b19fa34446458ad51b122b8c0038d4903b639a40058ae30b0e001c6a48d890e7e10fa008c1371d0e1cac09f400f800a002c35c8ae912aa157c44c8ae315d62104513834307ce02643a98569120e0bdc33a87e50fb224cc14883bc800b003c5748061000a002c571400580162b9c008800f15d21aac1f083e30c0a2b941a28021002218140078ae9068a0bac3558ae503ca0f8c1f086d1000a08bc02584f50026148c5758ae91082289c4aa80cb071a005a009cae5000a00441f183e10da20bac02584f50c0a003c574834505021aac00981e515d60f54089825d154e21045138955036a15a4295889506420cfc54189f911322ba41de811b0a02062c0c48217079d0086555807315c2025c402844d077a008200bc4bb0f4e1d4c08f83bc8027004420d800f15d22b9c36f8ae5000a) (q (ReplayFast.packedGroup 6 0x218c2a285eb009e02d4016827f08a201ac1b58cfd0a321cfc30682d90052135403140298f6200a40de815f00ed020e571826b0fd901be1358988804f2bbc0858ae1004e002c026402f80de0ab2013c10b15ce2bbc57182bf15d22b8401383a30099009e5738aef15c6042c5708027005e013c2288aeb00d60134175830b07222b0c406408192be137a001c00307b901fe00181b080f7000c0d840798006029a03bc0030485007e001801e80eb000c239407380060352038c003027101be001811c80db000c07a406b80060442034c003021d019600182e480c7000c03a40618006053a02fc00307410176001837c80af000c08040538006052a028c00301c1013600180dc8097000c06d404980061b9c578404780060342021c003019d010600180cc807b000c05d40378006150201ac003011100c600180a2805b000c1ac402b8006027a012c0030135005e0018092802b000c03c4013800621ba008c00300dd003e0018768800f39fc015400595c611843dd80e70109000e6c48005000e003c5748e6b000609ac70b8aef1a923aa45728d5f099207942a5851103be27b477c80e71cfe102c1248011152a18a4009846508d600545708017063e0bbc5734017801e2ba45728005000e000c13581e50a22152c07389ed0492004c77c8ea915de39fc7358e171b12357c6a484c903be102c0088a950c521194235801515c212cc07480b710c62b9c395814d06de07e4018803d03b2042c5664015800a2bbc73f81e515d63aa44ba80a5116a22bc45981070cda2a9c05b855f10c61cac7498e9501a62454470891d13fe1a0c16585c913261c944ad845e802736240088a95000e003c57484af15ca079400181911cd6385c5688e2d135d00460038d490a5e018c1438c75051217fc67f8c8b100a0c92007c005000e000c1358e1715de35240768ae71c5a322c2ff8025050e14e46c4800f152a26bc57281630eca05ea007c0051c5a385c0038d4901da322c2ff828715de2b9c29c8a95135e050c00784af00062b8417785711d5206744318ae503ca064418f80b70956197a007c005000e35240768c8b0bfe0a1c573853915c238b40018e171d5239a4007886315ca005c6c48a95135e2b440ce400f801e39a400280071a9203b464585ff050e072c70b8ae70a7219345708e2d00062b9400b8d890ca22a54316818e801f0014754865f016e39a400280071a9203b464585ff050e072c70b8aef15ce009429c864d15c21e34716857100063aa400885db18ea00545728d5f0992005c37a80431b12194435d816100260714007819b030e183443182d90a8a00b430c8e7f0c2100b613c8aeb09da054a00bc00703ca2bac4208955113209ac0e981ab0322070427a852301021d3448783e6802b2b843c68c8b06020ec40b58cfe802726bc6c483a8802300140038d4901da322c2ff828715de2b9c0128899000625543838d89028614e454a84db09c2163c4b98aeb068639a45708e2d0ae2385c572816303ca13043b285250336055c77c801114a600dc254806c80230014754846b15d610cc0088863047613b41a5813a8023001475480148007000c57240099a9215640d68a528007002400280071a9233f4144828703962bac5718a270d56161c70b8aef1d5213240f28013000a001c0f280091a9233f4144828703962bac5718a270d56385c5778ea9000603b405285370c3e101c5748e6b116a22bc083866f13da068c33684ef154e015c190852f043608540288e7f1b123c340ca8c750c9a2a5427681b5002e18a41918627024206640698e2d0261000e00880031c5a00b2009cae1191203b405285370c3e101c5748e6b116a041c33789ed034612cc29c84af0cda2a9c25f80570642357c0cf864d1cfe3c340298c75029218a42768699036a0c8c02381210b4a034c7168ab9034900466c48cfd191603c40038d4902c5000e00280071a9233f414482870a72362454a8e171c5a26bc0d58e7f1d52000c3b2816e80070044002800703ca39fc6c480131cd6352467e8289050e072c70b85390c9a2a54314852502ca06ac754865f15d62b8c51384ed000638b43b28a531d0e218414581250a8e3be411d40038036000c5718aeb000e3a4c74a80d31232247c33a80bf064609cc4f6402d800a3aa40038e7f1a9233f414482870a72362454a8e17002639ac29287650056218c0e5864d0c5205942a280b7000a2bbc0038e7f1c2e1d940098e6b005a294c7438ea91a9233f414482870a72362454a85250056218c0e5864d0c5205942a281e500122bac5718a270d56161c2608157020e07e443084ed051604942a382790c321844306873f0a32176c04e866f00ad00b60028ea900222bbc0038e7f1a9233f414482870a72362454a8e17002639ac29287650056218c0e5864d0c5205942a28087095e07945758ae30d56211442681d3035604ac27a8ae713da048c0a6827301de0bdc05b84b7047e069a015c55103fe1caa009ce17000a001c6a48cfd05120a1c645853915de00446c48a950c4e072c32686291cfe12bc3c681e500122bac5718a270d56161c754857111322b9c71682bf0eca05fc688801309aa08d4337805718ea060c163818710c61514015800505e22b9c0488d89000e12bc645878d03ca13242c38e171a923aa41e089371abe28d4253801500823c34260844b08aa) (ReplayFast.packedGroup 5 0x575806515d600045718a270056004426a86ab002e000c2b780350a660014012804b12aa210401b807100da07ec44381cd02b5001600880030ade00045718035005613542998aeb002e289c35581e715d200b4019805d00ea157c2918015081e0012001caeb0c3500060008aef00160132000caef001600440158aeb09aa0004012801312aa25340288031008623c402f400195d6004401580010bda0f7a000c0011a2209d40078d4905a614bc57284c91abe322c03386f50d760d2470b862904d62bac0358e6b15ce38b44d7800d02ca005c574802b002213545708aef0016059c0f3804700120064004800f15ca35246af80011a22322c03386f504d62bac0358e6b1c5a385c26482d30a5e1aec4d7800d002e2ba4015801109aa2b843c68aef0016079c219802d0006157c02e868500ea00cc030801518ea0fd429487e7000d00660c080690896000c02e8685075602f429183f5099a00fc27a86c900b602a2006cd8907510026015801109aa2bbc005895f0941001e64581550eca0022000caeb15ce01fc5728aef000e0134006800b15c601f403580010a4600642918e1715ca2bbc003804d1b1200346a4800b19fa0a24143852f152a38b44d78ae3057e2ba41d18e6b05d611440358d5f0992077c20586290002008c0e980a100f207e45688c8906520e541c5832d095603c473f8039085a02a40b1872b1df201543b2834707ae294c13380b6803313d410482731019001e016800115ca00345778ae115d601ac03e80530006018c00b806500f6186c5748073006a148c2b784d5059e2b9c2288059008e02a427a848d0412097413981ee80032bbc000803b15ce00640058ae3057e2ba41d18aeb00d60e4457281050d5625d40168007080e1d8a00ccaef0002002c5718ae715ca041401d804f15d61bf44278043100a1aac29b801f0081001e01e802e80032b94573804d035639fc00d80191abe00346a484c903be385c64585ff050e14bc32684c31c5a362454a89af02da000467e8aef15c60afc735858306d609f40b18765000e3aa4431854514a62bac01686ab00ae146439f860d05b23be40104001809a009c5728ae7009e000407f80b5005a2b84575806b010201240324001809a2b845738aeb00d6011c05a85db010601345708ae7008e176c05a8ae500360074057802715de0afc574806f005200e4000856f00c500a670b8e2d009a36240068d4915c22b9c02385db18ea01140b1876503562bbc15f8e6b14a62bac5728e7f003600646af84c903be322c2ff82870a5e19342618a95135e05b42b580071d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400048008806000084080000000000000000010004010000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400048008806000084080000000000000000010004010000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400048008806000084080000000000000000010004010000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 86, 100, 175, 182, 187, 205, 206, 215, 219, 231, 234, 250] 0x400048008806000084080000000000000000010004010000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
