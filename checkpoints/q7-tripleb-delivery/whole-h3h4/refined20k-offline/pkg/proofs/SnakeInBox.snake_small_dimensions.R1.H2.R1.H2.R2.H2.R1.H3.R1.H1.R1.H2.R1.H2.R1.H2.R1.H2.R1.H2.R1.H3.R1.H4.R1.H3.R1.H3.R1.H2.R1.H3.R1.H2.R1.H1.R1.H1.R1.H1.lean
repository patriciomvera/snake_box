import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x151872)) (leaf 0x1e22c456831)) (.fork (leaf 0xea1642a845) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b4558a3) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b3)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1816fb2a8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x114197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a6ed2a4)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5702e)) (.fork (leaf 0x1161ab) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x101163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1568fc)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6789f)) (.fork (leaf 0x11718d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1776e72a2)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x184f022aa)) (leaf 0x17a2d459835)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1b43582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394628a5)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111d9)) (.fork (leaf 0x2022043e879) (leaf 0x130830))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17def42a6)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7506a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x112a23)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023045f8b9)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744d895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1722dc59837)) (.fork (leaf 0x1b21642b855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x129822))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x176ee62a2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19224444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15587a)) (leaf 0x1762cc49833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14e29451883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc32835) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2c45688d) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239452865)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1101a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x2022043f879) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x153876)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e899) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x6704e)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c71863)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x188f0a2ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181cb)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1101b9)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x10616f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x152874)) (leaf 0x1762d459893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x15e2ac4582b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61742d853) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1171a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x185703604)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11218d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xde1ac3182b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x1a626c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043c871) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x154878)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43683d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x116a2b)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1518f2)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x1722dc53837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc588af) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x181efc2a8)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17aeee2a4)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19231c62889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1887092ac)) (leaf 0x17a2d452835)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e2444788b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10f1cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e75cc)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469853)) (.fork (leaf 0x1e61cc29833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1857032aa)) (leaf 0x16a2cc52895)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b45282d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39462865)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043e841) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e6f52a6)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae15c29817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xd219c32829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x79072)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc568ab) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee65ca)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1722d459835)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15629451883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1101d9)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1538f6)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433865) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x72064)) (.fork (leaf 0x15a2ac5288d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x118a2f)) (.fork (leaf 0xda19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a89d)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1528f4)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1181ed)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11518d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c841) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457831) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1548f8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227448821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45582d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x18ff1862e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc5582f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2744c895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2b45582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f1c28e8fc8832f40740cb901e85931d7c54b42c7915e1ae437242c598421162107c20f17210b0e3e78c510fa10b062768c1309dd0af614482028577265c0be42b9972a0ad460b83a6856b0eac5ca42b3832e17620b9c1730e922e5a158c4b904062e6a157cb9709d213c4048851903090ab65c881810aca06d2155c18d0e761cd2148cb3516350a3e5c8875b0f9d0a2e21b8433030908261048b9085132944529817c84f7272c13d427d82a626bc13dc9cf030d09e65c887d9189a1f4a13bcc07106909d614e8bef053109ce25c8a4f172d09c64af8b9482a726ac0a989ae84df0f741ec816a84db0ec41db818484d740fc82741bd837a3a62134c1bd1d2d099e0de8e9484cb06f47494263837a3a420cec19d1b61097e0ce8dae84af06746d64255833a36aa129c19d1b5106860d08da284a306846d0424f8342367a126c1a11b39092e0d08d9a835706ac6c242498356360a123c1ab1b0109160d58d7e848706ac6be4241801635d211fc1c31a4108f60e18d1e8477070c68e42398386346a119c0fb19fd06e60dc8cee846306e467641bb837633820e2c1bb19bd069e66881c5034e330a115c1c5197d08965c4874a84472e1c1a2405b9716016a103c34311f62e5a102cb350d0a20d2101cb4b12162a5a100c0a5092a04820fdc9831316122c22b41f988ce11620f7cb910fb230f43eb41eb87d205aa0e9c7550fad07467558ead039b24341ad8b94837b3a340008e8e836b081c5c840278242009c0934049870201241c441af99ee1a1c67c41ab9af206346bd41a19b2e36640c1c76103062e420cfcd8717d236220cecda50322369a0cdc6c7172504066b28d6317c234ea07ec1011a9d002e0058d5f1a9e043400581ad0386357c07e8d111a4234cc00581c301f6357c07e8d611a8e352469d8d2f1a3e0734687410d9a4a2f7c69340fd9a9e341c5e88d088017074407e81c31a4606b468a81bd1a0a06e467a810d033a067c0d081ab0336002c826904b1909002e0058c928337066c65041ab835e32aa0d0c1ab1971067e0d08cc8833b067466c410d836a339a07ec1c3035a03ec0dc81bb1a6e34e46928d271a4234446898d071a0233bc670810d034e067c6608cc3197a32c407e8cae821b33440868cca83a3070c0d680fb1a96353469d81c71a66348468981cd99fe33dc5e48cf8838f34ec6928bd91a4d07160e28cad031232ba0e2c19f1961070e68b818f1a3106b607d81bd1a0503ee0e181c5035a069c0cf8cd319aa33346608cc3197a32c407d8cae838b06ec67141c3837233c20dec1bd037606d467241bd837233ca0ddccdb000633720dccce9031633aa0dac19d035a335a0cec1a1033a331a0d0c1ab034232da0d5c1af035632a20d7c1af036a412c8248c82836b002c64841af8336327a0d6c19d034e33120cec1a1033a32d20d0c1ab0342329a0d5c1ab035a41248238c80835b002c64741ab833632720d3c19d033e32ca0cec1a1033a32920d0c1a1034e411c8228c7e834f002c64641a18336326a0cfc19d1946067c0d09043208231ea0d0c00b1911067e0cd8c96833b06740cf9045208631f20cfc00b1915067664c819b97163252005cb87190d00260048c35001506660048c330015065e0048c31001506560048c2f0015064e0048c270015001e0048c0d001500160028bb7000d06460028bb5000d063e0028bb3000d000e0028bb1000d00060008baf000506360008bad0005062e0008bab000506260008ba90005061e5c68b89174506165c58b87174105f65c48b8d173d05ae5c38b8b1739057e0058b8500110576573800a82b32b9400541579246001a0aac921000d054e48e800682a3246c003414f9232001a0a6c915000d052e3ba800682931dcc00341478eda001a0a2c76b000d050e3b48006826b1ac400341338d5e001a095c6ad000d047e355800682371aa400341198d4e001a08bc6650005045633080068227197400341118cb6001a085c657000d04263298006820f194400341058c9e001a081c611000503f6307800281f7183400140f9800e182c00240f7800e182400240f5800e181c00240f3800e181400240f1800e180c00240ef800e180400240ed800617fc00040e7800617f400040e5800617ec00040e3800617e400040e1800617dc00040df800617d400040dd801217cc00540db801217c400540d7801217b400540d3801217ac00540d1801217a400540cd8012179c00540c98012179400540c386de001205fc36d000902ee1b5800481730da400240b786ce001205ac365000902ce1b1800481630d8400240af86560002056c327000102ae19180008153066c002409783320012049c197000902460ca8004811f0634002408d83160012042c159000101f60aa800080f7054c00040798176001203bc0b9000901d605b800480e702d4002407181620012037c0ad000901b6055800480d702a4002406980f60002033c0790001019603b800080c701d4000406180e2001202ec06f000901260368004808f01ac002403f80d2001201bc067000900a60328004804f018c002402580c20012011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22845c940bd831e02f2276c7d3172113ae3ec8b90800f001c47044e98faa2e42273c7d7172113963dd8b8e832b065457544e394e62e5a270c959172906660cc85de89bf22745c944dd91322e4a26dc0010659064e0c98a4089b3256c5ca44d789d22e5a26ac18d02b513360c5807e8997062401544c989e22e5a263c4e7172d13162768b96897f13bc5cb41e383c62e3a0ecc1d9171d12f60ef8b8e83c307845c744bb8a622e62259c535173112be2998b988957063439a4321800e0c82254c5391731129e53b8b96894b1ee45c744a394f22e5a250c19916e50eb61d68b94874b0e945ca449f963a2e6a24dcb211735126658c8b9a892f227c5c9449394de2e5a246cb231735121658f8b9a88732c6c5cd4247831619c211dc8a1172506ee44b8b92821b00242f140c7848e031c6b681011ac635946b787131a9e354c69f81bb1a4a066c69340c7887208ec6a7810d0872031c0dd8d411a5208e41fa81af04620714203822b19762ef465e410d9a7634fc08681ba818f34940638d2689072e4c44c8c55113911fe5c988af0651076e0ed8b8e88fb2e6c5a6839688f7036406a816a88f322ac34286e885b70b6c5c74477972206dc0bd81b488eb2dac22b44738626013c090446b9bd21f946f5445187a20a2c206444d896e05aa0e9cb910fba074a0a1cb9104f2050c3f08186889714dc5cc4407880e333a11dc23b1aad0c96192901288930c948084439847635620d7c1af19f50fd61fa8d0a886b06a40d881ea88670294189829288631f445c843b99dfa0ee477f43ef83160f741f744279c6e219471c44219e9a27447a7441d804e061220dc381016e0e0a209c7f3045e061c208c0050309102e739819d1ce110267218e451c6e38e47158c091c450ea64ed8ba68637115c5eb846084831b4c44b423d8ade2b745ca423387122eec1c2420d9732130c2b2852e838f08345c841c3972e0d042da84e8835b27344e48ba683572e5c19e851909d906864bd8b1e833f15b40d2853a833b2e4c18d88cf172105ce5c8875f067505c61d48b9481f705c40b98b8e8017067c204819d034206e46ca81ab047a08cc00580fb035a070c6ba8d631aee34940e382411a4e359436c8cf8848333fc68982411a4a358c07f8d06848334846878d1f1a6a351c07e8d5a846708cc69782410202350a11ec241020208f46a38d5d001635da204c1b31b7d067e6e98dd1081237040cf8dc2881306e46c8825104be09260d98dbc83730924204823b1aba06e411e8d48881335cc11d8d571a9e35c46b28be31ac508ee0dc8d451a86071c0ddc1a71a5506e60d382331a61069e11d8409081606e40dd8407034d102e0d78cfc88130fd468644079996015c66644019cfe001c74043ff9d72001475d43fb9f0612647c043f987f60fe45cb8fe315963f921fdcb8f1fc6155c7f243f99fc60d0c7f24325864a2e6a1fbd02f033240c211fd037001240e211ec2331a6a08fc1fa81ad1a2108ce11e83f7035e08ca1fbc3f51a1d06ce6d981b31b662e4c3c28db483672e3c6da81b317310abe5cb84ad055d0afe71b82bf1c710fd668380a71a110fce6b18d650e3e1c640c343f19dee3c2c7868efd1dfe3bc460d8ee687df021c03f43ed8c461b921f3c18707c7063c0c243e1896a0ce427943db86a60cb21ebc6250f750f563aa87d4879b00041e643c192ce0f021e6c33706590f2e55d8aa0879311c434086e8878f3f1c2908fc8878325b40c343bf931219ec33843bd8de61ba21ddc6810316262434482d2876b2e443e98143022a061a1d9c9a918de26c21d5cb9714ea318453b414397220cec0a187d2874f0f3c1e28184873f023c04e818487373d344f08f4e873308bc0ec439797362c646378b2083d70f940f543939732158c29c437f86fe2e5a05ac423016a10a21c8c7b5171d0e3e3c28b9286ff2ccc5cd437d8e1a061a1bcc235046e05aa1bac38900922e5c27884e9017e0dd21bbcb2f14862c8a1bac09103090dbe45982f5171d0db6059818486d72e642a781a90a61016611b807e80af016402b8b9086d32e5c2a384b509d10d9e28c851b03090d964d78c6113610d8e136838286c329c45cb408f85260a64047835f854a06121aec71b0e3a2e9a1adcaab154e2a9455481870e2a1c5c5d343519f8e2ab47e4434f84f610941a5c9dd13c6061a1a4c7ed174d0d161418bc7050d0d0e2a48b9886771f3c5c843338a622e6202cc0590c8a2e52139c2730a610cc63908723174d0cbe33d86e486571fec4008ba68577266415d432997261e0444c4327a02a175480b431d972622bc18e4325a01a2cdc80743239726232444e431f915e226218ecb930ef61ae446588a084172fb41054319955e2ad45d34311874e2e52187cdef1c090c3671b82a91c710c2e3ae830486132e4c3bd88a0860f148c5d24305969a0a24181ca9b18ca2a7a17fc78105fb1cf439a42fb973214bc614853285f314bc5cc42f79fee06547fc42ef9e9a10e47a742eb9f8e3f2455d8abd030d0ba65e6812485cf116c60f845685cb3c8479a42e39f1a064c7c742e1a0320b820cbc19720450b860cb902085bf2a9c5528ba685571de43ad82aa85bb2d245a18ba685b722bc35c86e685b32d343ab8a9685af2d9c5a488d116f10b5654c8c7915390b4e35a867085a31d0c0c342cf8ef6230c3ef87d6859b1f7c3f18ba68597)) (q (ReplayFast.packedGroup 6 0x25cc4b78ba68c132e5c2a78b8f0e8e2b2c25343c988de1c2c1e4460791520c22302c23d095d180e14b8bed053118063bd88a28bff0db42f945fd8f1606ea1dec67b077a0b4a2fdc1bb18a6137a2fccb9115b605ca1b7c36f09bd17de1518177041517d63c4878702f917ce2e08b910be31e2c25d45ef835205aa2f6c32f0b9a17ae31281de8bd3122c06284628bcf1e0c3c0817c82671e8c3d4836081972e4413c87e30fbe0b72003c133026a001a041c3e90196020a2f2c38318220e1a2f1c2a5013a0a5a2d4c47b0b510bf63c082fc8bc31a0438586e88bbf1b4c50a86810e1622bc37445dd834a2e3c454838f0475176e2a285c08bb3175424c45d782d60de40ad45cd95522aac0c345cb834a2e3c1c7831e8b93067426f45c7971e085c2e2c03b03b9082e14d8bd3053908265c8820b0411170e067859e8b8312ec5fb84a8889b12d422645bd918a22942774335866a136a2ddc35709b5169e01985a68b730ce426d45af971e154c0b781d917e2076a2d5c213042e06122d4c48b08c5169e1a085530701020e051808306b9169617a83228b472e3c01d82170979168652182730a8a2e5a2cfc031037e132a2ceca4b149a05f22cdcf5b1eba0bbc7a085999e4a3cb22cbc545173212b41c945958a8a12ca2c9cfa91f7109967ce8f7904c916467a98f648b1f3ca47a1458d9e523cf22c5cf031e3116260e88eec8a6b3b5c77644019dae3bca1ffc40107fd14ae71e8e508a5338f472b449d893a389a291ce131c4d14867098e2c84a7094c70241b38366378228fcdc71bc114760d98dda8a37371c6ed4513881614ac7aa440b84c614a479f426384c6148c7954263849a148478d424d8462147c782423183a2102c77741d183a208c412682631d4507460e88ed88463143c118851d1cd1143e284851b1ca5142625c85131c7d12e624e850f1c51127624e85091c29127612984b91c0d094e12582531be1092e0d9824b1bb906ce12181b31b9100ae0c4805100550f9e1e7896b12ea0f141f344138fd6089c20943f997261e2446586cf112d0fde3c38a47031a1d6c39f873486170394070830a85ff063452682fe868f235c3a6405f893a017a192c5db068d069e0d38534838b069c6a981c507f235aa121c1a704860fdc6aa42f785ee0c92298c2f70a6114b629685308b0f3f147ea45859f863f522c1cfc51fa516067e18fd28aff3e8c7da457d9f463eca2bdcf7104d115e67a58f608aef3d247b045759e963d7a2b9cf491ebd15c67908f368adf3c8c79a45679df23c3a2afcefb1e1d155e77d8f108aab095c77141bd9cba06f22a5ce5f0379152671a8e468a8738cc723453d9c6a392229dce0d1c3d002e0058dfc8a6f002c6fd45359aa6090a0d3c535034e34b229acd291a8108fe813823e84bf409411f4251a04e40aa124d0252055031e0638de48457031c6f1400b818e002c6f341b98456372a063c5350492097c12880c70372364a29ac22b1b9d14ce1158dcc847f40a411f4197a036065a192d00b064914c680483248893401c224452fa00a112217bcfe105ed14b67ef82f6880f3f7420343fb9fb6101a1facfd907e909a67bf826884cf3df413342e39ef60b8c1fd8f8685c70b8c7c9452b9e7614a679385239e2e1486780851f9dd6102e0e88ed484af3aa412b42559d4e0952127cea5049d0ffe750824c83a3098c20583ff1d3e074475743ff87fe3af2205cec71d9106f673781bc848b39b412242399cd608e2200ce670461098e28e8263080239942058e7488031004741451d9c9e146e71d85139c4a143e70885099c0612e66f682539bb2092e0d98dc4848735a40e241b387f206cc129824b1b16359c12141b3836636da1fccd5107ef34a469e41af997a06ba135ccbb035d08fe135823f07ee40d211fc23f207909ae13583f907ee40ca1fcc23f20750bde17b8ff507f23faa17bc2f71ffd101e2038ff307f23fa2203c2f71ff90fd61fa8ff107f23f9a1fac2f71ff509a613483fb1f1509a61718f9684cf099c1fd8f8884cf0b8c7ca426584ca0fec7c2426585c63e4212bc25704ca074475b426587fe3b1212bcec71da1095612a825703a23ad212bc3ff1d8509567638ece849f093c12a81d11d6509561ff8ec0849f3b1c766424d849a093c0e88eb0849f0ffc75f424d9d8e3b2a0dec1bd049a102c73e424d88023a2a122c269048a102c73d424588023a2211cc2670472102c73c423988023a1a118c2650462102c73b423188023a12115c22b04ae031c6c7824e845706cc6dd41c5838a095412682451b1907160d98db8835f08e41fa81af04620714115840686db12e45248b9686933fb411e8fee865b3ddc2388f74800300041c4804906da0cb216dc9cd13920d2413d41a18b6e068202cc18b013e016201ac031006600d416d415b831a06dc0bd815a87533d347a7839b07510f2e48083ca8a071a044ec89ae89eb062c33b867087ab2e443ee83d489e70fac245845684832e4c465824087b700041ed43d788de0f221dfcb8f0fc20f5a1ccc18b077d0dde5c7803b07310bf60c682fc80ff062c051807e86bb062c02c435b86ee2e6a197caa5154e0d741ad42d78d7a0cba169c18b05a50ac625682b08013002416b44f18852306421541df8dce30fc37641dd971e07745f281de85d30ba409442c185822e5a155ca5305550b3e1678b9089df) (q (ReplayFast.packedGroup 6 0x1e3e59a84848f1b2d3c24247858982130c0b5477f86da12b45cb8b9b165e127a3bec27f02de2e3a3bbc6c5118e16da3bacb9b12f62d2c21d47738a8a12ea1aac4c106a91dc67b6826689c7138c5cb473f8eb21cfa3b7c6270701138e2e6874509c51cfe39f84aa8edb053c0c342d38cf60b4a3b5c7e109d11da624784628253049c5e081288ecf15ec2be47659da63b6a129c0c1034600ba037c24b04a60c3c10d8dd480d701ac03782848ec73d5c3b0c6b31ed20b8a195cde9065637aa110cde9044237aa03ac07300f20a12038c07100ea0a123a9c6e9186e1baa327c7e10c9d1d366b2813b1ac519fe5cb8fa51f563f042c3852d032e19a4170852f0cfe0fea250cb3b0941188631082668e973bf460d8efe8b231644132474997261dec46384968e6f3e9c7d54735946228545064733971e078c5df81e08e632e4c0dd8c43092d19d67158e408c371ac430d43f187e219d21afc2a306bd0cfe5c8875515b610c462a84e8855f2e5c2da833f055d072603d802303910c4652185cd153d05c65ca8171182a0c422dcc35307a616e2397cb4b06b50f1e26085ba860f3f1c7e483c7060d08b61c28c0f070508a6114822d17491cb605084cc8de314940c28abb0de11cae7ad8fcf0e533db47df82670e4f1ac47d747258d02061a2cac56d0b291c460908bd502451c0633d88f702f90c7e5c985e7063d037e07180df0e022e4a37fc6ff172d1c3e5508c4d15351c1e5cb8b2f14861bfa382c8ab0d0a1b9237bcb8f0a9e1bda381c311056a08f40e68a968e0322a42f384dc8dff138c62484a28dfb2d3459246f9800610fc0c246f7807a076a378c003030d1bbe47b8b2f13650dd65cb834106e90a6e46381b4852f0a6c5e682968dc70e3c25946df833a231c36f46e195b6080a36fc0a505251b765218b4b16491b6e0528122824b049403681208daf3b9c7848ed30a691b56097809b024d08be6f48deb044e08bc0c246d1892a1b3e052842286fb1c2c1be46cd868215141c046cb959612ba364cb970a8a070a363c07500e209fa35fc191030d1ade0cd823a8cbf2cd432f466b8cba26b230ecb930d8a2dac241432d8d7208ea135c26b065a19ac7868f1f1e0e18720dcc3491bae2e445c78dc3043606e46ef8df28c2b09ac30a457b865a15ea132c66b065a09921fac26b07e90b8e19682e28a670d2429943ff8c3e0ffa0e8c3490c3e06bc0e88ef2849f187c12742558c3e09522aac61f0aa908ae1a4822a8d6b0d240dc41b3835e0d240d940c78692031a131c1af0c3e0d241318f3c84630d2430f81af046116260d783490c3e162224ec349035e127225cc349035e12e2205c1af0c3e0d24205424d835e0d2430f824d1e3114760d783490a39143e1a481af0a1d14260d783490a123942129c349035e094a125c349035e092a121c349035e090a080c349035e040229dc00b0a7514b6135852c85ef09ac17b453184d614c2203c26b080d0fee13583fa8aff19ac2bf457d8cd615f2133c32d04cd09a61968f7304d11ace3358f9e8d6319ac7d045cf8d7a1b040be44918b9e1584248831702191abe0bf84d48d5b05ac0f583570845011e0ed804703c11aae1868e428d432e3c1df86250fc21a82354c48708ad1a9e0c385cd12022a72352c987131205f2328cb4d08772cbc32840b9887602e40c246a3971e1394350cc4907211a7e5c7803d05e216ba1f3cefd07ce3bfa270cb990ada06fc17c4441972a190c56d84e0887710ec2208ba48d3b2e6c5a784988d2f35943898d628d2b174c0c082948d27173452183028d1f2e4c19188c918a6225a346ca430b9a129a344c59d0a6e05f233fc3511f9d19f647c81868cf306bc1a4824b061e094c2358dd68cef12ec61684ae8ceb2e541dc8f0a8ce70ee4783467184d63f0410f85870a620fec337c1970a5e0b84334466788de0b16162845a8a6f2e5c59788f706c1002e1a485370cde37543368667001519be115800a8cdb086c6e0466b97323e641b68f9a8693361c07d8d8884d70d245cc41af8cd606bc313826a8cd72e3c1358041035d19a6816823e8ccf06e4063466588d6370a331c9e31351053e0a78a9e805f00bc26546618e1e1c445d3465f840e1a144d5465d987e26ca32dc15502a226b2022c02d008a132a32cc69505a5195e1a18b9686ab0d5426d46558066132a161c2c31721053e0a78a968637121c18d465397221f743a981ee8c3b3c747998f450c391946521849e8c9f1f740c3421f9f9e3f441658fb71f7507166f4821f1bd5069e2358dd70a3504060d3810103891936783864b9db63bc2324cde90fee37aa323c8bb0409086e6f4821b1bd511167a684451e9d0b6e16d8193174d05265c88755153e052427346459f563eea31fc0a5024118b65c881730ebe18b231acde90fe637aa1a5ce0f1c2d04d67a6834b1e9d046e09a811b135d18c60b784be823f26cc08f89aa829705140a582d48a2f37a43f58dea8a2b145c28a462f8e6e12aa316c10909cd18762bc859b0af63db42be82670c3918ae255817c8c533d147ad46219eb63db230fce9b040e3a7230ec5811f42185430dcfaf0c333efc7e74617891e0c6a30ac52d07f6065c297824905c2097a28ac5151749184e43081868c23385c71545c18b822e62307cb990a8e0cca300c68511761b922dbc8af0c010dfe2db837e8c1b174c0c084328c17) (ReplayFast.packedGroup 6 0x16440d7856f85de3c92297cfb71f761eda289c52f05c10d2617a84dc80b7015c02d43278f660c9c2b74265864e19a2037ce01100601ba0d7c7b31006380435882650c3e06bc1a485131ec906f63d98327037919fe193867e8ce30c9c338426b8f660c9c13546799c02200c33c4615864e18522c5c7b30b15074670088030d6207422b8c7b30ae10b963d982e48367200c0d942638f66200c70086b104c516264018e010b1112764018e01093912e64018e010971102e3d98e0110061ac4205451d90061472287c8031c02143a284c8031c021422125c803049504064018100861f3804187453b9c0214ea005ce01001638347104197864e065a170c32705c120ae3d98f1c9053380470548279c023822412c7b31e3d208e1bf843890430e2402480bf06bd0856176821503c1202e40583888e6722ac23c873303bd207e4858aa08087010c265481d891e115a40dc45917ba1182405ca1f1015184e42f86128f23026409147338082135650f838082cb059426a402b80660364015466f80661f4209bc301026e1e42294c17509a9093623d8456846338043d988030462162c40b824c850f0c9c298866e81272e3c0b4873301260a1a15bc2b71749030e29482388153030c054818490332e6c4c1878e8f8b05bc3e248179dce1d2c77448158336123c17346ab9732153c2e045f19c4638bc35544c986da17c2262c4c917d613123d3cf570f4d204e19b847a845b00ec1db822c86c700ec1b148118e4e3efa407c929125605f2251cb971552128a2f7c1b10bdd203629583fe8083189c0208b8e90170104372470f972e2aa437f442d88562f4c216414d829a055c38746759c1e0c3470b86749013123c062845a900f1544257410f972a125402a8b950ada0e9207fc803021e03fc6a78d630495056e0b3815a900b0d7c14e42438486200e692819b1a4d200670c8e2b0f791ffe3598ef48c632e5c2a386308d2f05ac05184228487090c08086971a9d1ff634d89c68e03153c25743658cd61c041b24061807e01841c247fb806e00941c247f9972e0cf40d58beb09911bae37586e90ea6010417a81da8dcf119437346bf887e277435f46cf8ba61b3a3fbc3590ba61b423f6cb931156120a3f2c35f050d0e9e77e83a71dfd1cd605287348fbf08e47208e5487b73bf41ed8efe8fb7017401481228fb301f414947a78ec23eaa39ac423183a1092122c6850e6908e63588238837b1ac429e8e31037a390c2aa8e590ace091417286b30ae63bd43b38f0b0b023c7c3d3861487ff1ac41ff47d78d6209122a5c6b10a951f5635881bc84631ac411845898d621622126c6b1049913c624583d1014a13c4013828a8e6b2cd44d546bb8d761cd235fc6bf03091f4e2a28b988fa3036402784ca8f9f2e4c3c3824089672e6425685470965019e033806905251f3623383d108c51f2e5cd8b3512f6127a30dc56d05f515be76d8ef707e2155c78f856f1e6215cc7a287671eb616043b8861b0c290fc677b83f085232e6c4c182908f8f2e6c5b5898f093119a67968f470af21d9c2c0852d032e19a4170852f07f63f3c7df87270ee23d6c2cd840988423ce21a5ce430812109c1a547c58b6a0a021b6c36d17311dae5c8863b0ed51f0e6f487ff1bd51efe77e89751dfd1ef61868e408dfb2e643bd86fd0be5124e2a8854509251eee54b8c7515311ee627c8fb68f6f3f2c7e683511f4e164a3cacfc71f922af41e944eb89d6139c02b823d074913b631d87e109d90ed649c83b48123024426447258e4a09f233ec63d0cf91de64e587948e7b038407287790e7a1d643d846fd8a9e2e3a153cb6b0df90a8615382a1174917861f584988417082c151839e8aff15fc61b85e08e37029424584228e2b1c5438d82ea8d63398c17a8e60818f1ac406387b51bbd031e0638df68f6b37a46f58dd717f637523d9cf1507d63c4a1e9cfc707a63f223d8c59d0c551ebe63a83608be317c45c946af846a130c35747ad97fa09fa123c545066e0e0203acb9500aa123c1d240718cf6091a035c07100ea01ac05e47ab8916009a3d4c467068201223d3cf310f4b3f3c7a28fbf1eb61dc439347a387a2121c34647a188e226ba3cdcb910c8619f23cccf571eb2108479c858c8f2b23e433546e788da2e92346c46708c119f65c888d302e515fe340870b0dd515265cb8b2f0b9a1a3438387430cf914f62a4853d1c6e38e47178c091c45046637381190dc90056008801503d60d4c24384228afb07ac24580b5083915ee2bd857e84d309a42bf424f84d215f211cc239049d08ae1158df68d63031c6fc457f8d6215fa171c6b11f61095e1718f531ed5095612a861f04ae3b92381c2551dc11ace12a8ede85c70b8c35942679ede099a378c1350fe21fb41d442f585ea22fc5c742b985721c0a271c0f109c516e60b5844d0b71194625b8651172d1a363468b968d131a245cb45958b2a2e620e4c1f503910cb65c988cb065910ee21d8b9a8cbb19445cd46098a8a1822303c607172517ce2f98b988b7b16f45c9465b97362cbc5218b1a8bb7176c5cc4539847a14e2129c04f04a50f6e4b583a712ea1afa1e9c5270de1055625a83d306720f6a0a8c15102aa197432d44b189620f941ab83cc8bf717ec5c9473b8e761e0425545978b2e2e62111c2070445147e299851e8f270f4c21747918132049a246cb4b0919)))) (q (q (ReplayFast.packedGroup 6 0x1a9240ccb9b16d6206211ec23d17311cf6785857084c72034213873c835f098c0d748e384260f9a33ec67d17211bde5c782f10ded2386237881a91bf063423d48dd81de04d246dc8730461110e5ca8ee90772110a459c1eb11652366137888e91af09ec3f881ac810302040b548d58b9e1fb2469c4b5097521de76d8876847f3bc443a4197832e08fa310cf2d0c4111065ca890b146e1102468c5ef09751c6e0e6890b0e35233e7ab8266918315bc13348bf8e063bd2357cf5904cd18f63578b9082e72e4446387890c7a05ca315c5f50c551da623d876891431a0445042a7965e0a9a40fcb910ebe18b427387e7030d0cc66b283311ac5058e0d481628d5f17d40be8641118e05ca309c613106913d627a86ae829f1d7c0a7425f9696207a124c24904bd20a63af88288eaf1d5c07948bd972622ac30e48b98eaa2a6245bcb93118e08ea1e2ced3110a20ac77e8eff078a14d2459c3c710fd1fa618782388fcf1f9c3f48ba6916322ac19648ad8202146a452cf0b1029223e233881a854f290c153482996aa242c3dd48279e8e3d6a412c0a5025111ce23d84728e7b383c25c830d10191a6600f8099011d104e07a80ef0e490afe35e8698856f38dc71c82bf056d07c62098de883472e3c0d181f08a9703b439e42558a9609523eac7d504a915562a5855484a31f542aa4197832e0942124c197049115c64128570903b20947994815904a3cc2115c22b1051031e06388288faf396c3eb48019bea209a275c1ef09d51d76362888e8c37066c40e452b8d8a205210ac215171d13fe30d8b9889c703d427142af803e006c15744cf86da133a17ec4ff1f6d0896523875d05f902a607d822480f301e405443ff8a560ffa11cce230be2200472c8e550fae08e23d9c7b31f91025604f812080b3021c02c4081812a0202250ca1d0941142628483fe8cdf068c33748a3811602f2433c8b5114e0b7a431c8631f8d202e5598fc88f231d9c7ad8866827704ec3c847fb90160e12061ce41018518867a3862080c31fec03082e8822304440ef428180ca0a0244ccf2f1132163a30ccfb7172e3e941a886189143273c4d8489f861e1482295c49d061a14aa0dcc1b9104d20ae784882a913b067424b489b943611e222fc3d108ce117a44cc7a31e49225e6b2813d1ac501c6038817c8f7f1efc1ff43e39f8e3f2417585270a4a0f8a44ac8391ead1a9e5548901154107b60f682928b0f0c4c09040f381f203cc07b86a6850f3efc33885871f563e9c1a8828691230b8c7df488f8336122c22b488d9dfa25bc77f43c592d60f141ff88730f7f1afc29547a784ca3cb42cd8fc71f923d043b88527157a1c9c37c87a70ce11d2e7698b951dd20ee442b461f9dfa3bfc3df861e8217042c37246d790561d2c36b44439de2221221ecf4d1e9e10f42218ba4832306440c247b98ee211247ad45c59cb21f5a114cb8f0452171441c44518116114227fc7b909fe1312444c03d10a9221e6f988268d2f07ac34b4413882637aa442cf0710551a2e189820089eb1a2c27a43278a360c3a11cc6b304720c9a441cf2d1e8108a67a68f4f1072110c21e822891032ff414a4433846a05ec219486390c63f2243fc48b08f6115a30acf3907ce1be4142cf0b0ae620943b38f310b023d1430a428385062f9414240ff9a7603fa43ec30f1c311afe187852288933d347a784450d7d0b8622482e08b1714d41ed858a90f73b7477846bf93c61afa43bcef11e8221d6783882b1e5919ce339882a856b2e541a683b1056921ce6f48deb045e063c35746158e561852438c03303b521be7a0876290db395411c44cd861e3864715408181021332435c0a300fe02d4040818490d300ec1db838490cf1dc43b6c5810e4e3efc143cfcf07f60a1a26dc35309b51936326882a8a1f143c1ff414982921db2432c0d50142048230cc5810e4e186430a48638a4a149c0c24861814a0a8418082948ca72e44463865290bb3f1c5568fc890b7067446386df17fa029414a4799818a199a276c4ed172115be7978f410f3215bc7ab459f813604a2060c04f0182167a388c0a50e2121663ad873a90af14d42c5485588de0e02429cb9b166a10e2428c45b05ce1e82427c3010dcd116622c8c21107d21362fb839e8c173bf43058efe8fbb189438681de8eb31d6425546378ede1b92262c4c5172d050e0e98b91030e18dc0a144e5971e1f743a084e490970df40ef48378d021eda1c8cb8f0fc218941c84757989e1d5a240cdd5106e2e42085c10b0dd102ee240846508b502ce05980ba909302d4047464d9dd22e5476983b90c99116650f8a1508b1211e50a86e483e300cc32a81f109791a6634c807090870bd411d48378a3a20da40ec6c5103920fe50f8a1508b520ee2038286907311140c2843f9e9a10fc7a74837861e199403746739dd22e5476e8ef10ce51d5e07980f70ead1be67a68f4f088a1be409a46598cf6196205dc0bb0849128e5cb88f909451fae5c887eb067d1de63bc87248cc71a0433148338baa0d6a3f9c8f713551abe3f587f3030d058e0b186ae8eaf1734550830312021d5c0c3483186fa1ba2417c757060520b6245863e9007063c0c347b783be010426ac4d50dd11aa61f589830d51010e0a9811b030d00b601680428b1316242c547b395662ae45d346b18c820cea334cabb030d187e4b58186835f) (q (ReplayFast.packedGroup 6 0x21b47928edb05ca0fc440a8f450af2099c0da82d30cf61bcc3db41b5918a3f5c5cd87810f061a947db90010bce19844838f630f2204d422483a91562013456881b505a90e1e02988af11d1099e0b8844308923cb42cd8f4104cd0dee2ed829c86e70f8c17583c900910dc61b8829d010612d43e48c290ada12ba1b8c0070536020c479406b82da01aa1b0c8cb0b6d0d560cd86b900aa1a2a195c59d08710c965cd8289121d0c6e50f881a861f1d2c2c640918122135a185c8af11cd0b4636285ca836b06740da429d972e0a7402a8b9b00a60b44472868b014a066c1858989130e0c7a185c833086623ba168c0530e5d0a9e5cb88f90e1d0a760298b970cb62e6c0298989130e1ae418f429b87ca136a04ac3b1012908e64c182a684230b942b941819452203c506413d834a16ac10840ff8c921f0c0c340b791521d1c25240af972e1d0c55583aa812b0d341d64067862611da029c56d173640045b58b6116ce3d8c04a83eb04720a6c05783d107d23c943e482fb095e2e5c2a887750876197479c8b430baa04f47118d3b048614cc063800b172e0c342a1836d165e128c1a88fa5115e3f5c003856d0d721f742a481a701ea063c2bf83bb0792370409a80b11436116405b86270c463b4c1958e1d0be20e1c033855504da24040bb82a300a60a547db80ff1c961fa209ec13d03010a6e04a856d09c20be40db81ea80cf1ae45cb8b2f115e1e0403385e684732e6c23788088303015434540fb863a375a04acb9b1fae2d9c5b08b6b0ada0a74457861b05a20db404a80fb096a12dc12640fb8c3622bc3ee80fb0a66031c0058fd71ec640045cd80070ada2e5c7d2877506a2069c79c8dc1090e1e8c05b845708c23c9470e8a1f079214f43a885490e0e1b2c56388f9071e3b4c0c38e4b063a1ebc2de82510c92375c46483a90a360c3c11c8fb706aa060204ac48f1036115c50f80d501b211345cb87510e0e23dc0d38095071e179c36582d70f2e0eaa04ac007091e115c06c80d5089a2e5c5cd8707012a130c45940959da6392c07d8533018e002c6e080b71c3a14f4128868d1e4a3e9440d8a1f00aa353c1b6861b115e3d8c2b686a30d6e06741858353069a09343e4809500fa0a6a185ced311f21dd479c835100aa40045cd856d021e0ebc1db844906363edc69d899f0dca188c352830b0c5e08e41f98678863710ec2ea86d0858f192430a42ad934e2694233876f058d06060ce88c90ba6014a033c68911ee1d0c3cb86ff01620ab40ef40538302130c033831d00a50b465cd856d05f206dc5b5800709b6093214ecb9b16d60c6a148ca1b0599088e5cb85cd094e128c16840fb8486185c69d40b1915e212a056c17705460a52003c56d000e125402a80b101f602b414e856d092a015405880fb015a2e6c5b58291172e1e8c1b88223075e0c941ac84d1099e06dc257837b08c20fac20a865d08650a761ad8b9711ca025624a80550ada0294189868b0246025423d807d010a0a74108805d06bd0d6e02a84b708f61a2a148c4b709fe2434126413397362dac1484007800e177c457856d11da23a2003c5df090e03ec1b68b9b040e2e5c59786ff000e0dcc2ef80fb0bda2e5c41980ad0866170a003c8af0d721f743878aab154a0d842e6837d0d0215fc1e481df143a286c099800707d61182003c35b05ba231400387a3135917b64758b9a8bbf03ec0568b9b16d6177c25b84ff037e07ac12645df97362d9c5b08b6b090e03ec1b68207172e1c1c59785df17362dac06286668bbf22bc35c832f0ea217b40ef8a1f143630fc3d1813308c20b7c1f588c5000e26b21b9c8c9173603ec056836d040e15b423e8b6b16c22d9c1b986b90bbe23b43d745df915e2e6c5cb8707044a197419787010d490dce5cd88eb063619741f48b970f9213fa1b8c37306e212bc48284608baf2e6c59a848486c32e5c2ef870680d70d7c035818481f7244402a868b01f6056c40940fb890e244402a868b06262194457819b17361e3406c856d172e2cbc52180fb0dc6137209ec43308f504ee09d813c81f7081c2b6855106e60d841d780fb0156175a488c56d11ea1e3445788e8921f2d2c1cb415b846a056a486c1bf03d524260b5837902b5170e04185c302d524161f487c8920722bc481478d973615b45b584e105f212a424381b703d60dec23046bb97361e32330c80f0d750ab655f866080a71f240b580530559240e2e784dc843b08740c24901833a1eba404cb6b10111e3e5cd878e8f233b6c1f88ef7102a155c7a285710af21e42397cb9b12f61cba44ec89d02411ebe45786b909dd124e3d7849291db0e3c17d47c9837e23b20dac1830f9206d214fc177053d23fe05b88fd8cda221a47dcfd707f51a8e31281df02261a8a3a8c5ed065e1a043a947018c46077a035c08900d5069e0d28700833f153c0cf40b78a3e221c0d38800816302c405b83ae82db0a8c0b6462f8ea218ba47ac38f05f123ce2b684e111da0be2405c80b1f8d05c602683b702e1177e36288af0bbe1f742e648f1814a23be00a847a812b06fc0db816b08f60252126c48f049923b60db816a82db05b41a245c380a6170a231c48708c523ae4c183eb063512162428c79087123a626e8c45092d239e36284dc91cb2e6c521847c8edb39043eb42679eae093c133876c8e8b03c43a28612827b04f40c2430b8616) (ReplayFast.packedGroup 6 0xf44145445587b62212229cb990ada069a109caab0eaa0b520e3c5d5093502c60bb8213038d02be15380af01610b1e00e82c6877b11ac5c7438194861a9a1aacb990ac60be2192c36d0411023604681e485a3267438242bb86fe189a159c48909a908b6243846084331dcc5cc416182c214a20f3c23d0c5d067e37e8b910ada067c47a8b8e81730b445c9409d8a9e08b203bc9830fa60aec5c88b930da62dac04e846f089e285c1688077000e1f6423f8b9501ce198203bcb970a8a2e3c03b816f06f2068c17d409d93061f4c5cb854505762e445fe8b930da62dac04e87d3172e08dc1aa844d0576185c5c8409d971e1a7c0d2816f0b8e085450a807706f2062401985af0f9e0e0420d81dd056616941b782f3030a08642e483bd064a0a242ec809d052a07a40f3810d0caa02e42298455085101de5cb8b8f066e1edc03b4355846a08dc15d8b911726001c5ca87d700220d523ecc5fb172622bc1de831e8faf260c5c986d316d601040188a1508fe22bc16b86608fa72e4c52185508f9f2e3c2a7821303b91f364c1865a857708dc15d47c7972e0cdc03b43f98ba61ab215dcb9316d609043bd8b8f0a9e1b4c24182f507f21f3c15d878b0be61f1432d8b968f8b2e3c2a7844d02de21c226dc33709b51eee2888fb689cb03dc07780f506fe16d4392897b173505165cc89830f7611bc34288bb143e290c4c383eb13121d1c598848b09e610345c980d901aa1b9408585e709ca188c32387b10d4a1d6c0a28b91030e1a0c15347bb93060fac40d4683889a176a272c98307d61d1c4548b310d0620d4095875d07ae206a249c4e509251ede1bf89830c4d18ce5c887e10c6613a2107cabd1171071e5c881c7178a083a324c649100607123d9c48b08bd1ebe1f2840c8f5b2e6c4c381b4814302843d5416582d611340b247a1814a20123cbc3eb0cb91b0e4c78a29142a1b0c4958a0d16d62e4a3c8c20711410e8600e83e685272204149412187460e84090478d813a228a3bec06d03091d3e38a83728e8b0044007805708f619523a1c8c706111ce62e986968e6f2e640d38007171d1cbe5c8864315b60a3a004cad700111c3e4c483bc801328ec004448980821bb2086c489021919e65cd86a510a50c9e121832680df19e40378b8e8e0307ac43f46ff8f42081c1c046f381de03d413d897b135906860d08b9a8d6b122c3e6422b845637a406386b51b8637045fc8dea86872e5c1a18acc8dc708dc435413b8e2604ea1aac7c906a91b764818b928d9b03e43a243b5926e0ed2365c8d517250fbe11b83ee8d7722bc5c944a7894e2e5a14ecb4b0539133e2678b8e85a722ac16942b3915e0aca029c3eb00a5025604a8b9486c31ae41b0430b86162e4a354c7af17251a8e4588b92834f069c5cc417182e22e52350c8d31731104e07b84128d3b2e6c24d8c7108711a3658e8b9a82b712dc0ad468991d22e4a15fc97d057d17362e68f4c8b4f119c2d3448d891a2e6a33ac01b002e071200ec021003a0712338c5d30849199e1bc88048caf060c0fb84e8885b0c4c034428b851610b21f7c0a307dd01a605287aa80c7018c034828283872e5c0b78553038518be5cc82f917ea12a2315c545009112165cc84b50bb512062428b9a810b02143ec432789020c9a313c4851735185e3e985c08c2b1d3c39c862a86732e5c2da83388bfb2e4c46a4339972e0ce403b4125891e04922f6cfcb200220ea2efc16f0b6a1eb43e2459f854a167a2e6c9d11e9d170e0d28b8e8b7b2cc424d45ab8b9e13ba03acb950ada01d2160cb97095a1454160459f811609fa2c3cb8f115e1dec350457f97362dac4c786bb18ee1a722aecb31093d154659783ae8a932e6c5a6849e894f1d1c59884a68a834004171872f0e6e19c2284c08b05051396565865689c32e4c35c87ec89a31e2c5c943279baa2e445c78dc108d60c9a267c8bb09c9130e56d87ba894b1f8c27542a39eb21d8214fc2a3053d128e01f8025024508ce11987fa86c7153c00b801906c504f60bb813c88ef06942fe8b9086d32cc44c786dc809b2e440d2856d009901de5cb816f06d1019e5c8856d00aa019a036c07700da10a21a5ce170be238c41a5445d803a005c04d828b085110be56d8828882b0bd426e440d8336115a1f8c34108190f262e9842e877707ac367412582d611ec028812487630d5c367421d87f608721d7cb9b16d6260c21c43ad82ee0a8c14a85c887571504257438f8aba12ba1c3c083045d04be097859e86f7388c28443738f663f1a1b8ca370d22271a04fc09f0b0d0d6e1b6849e86ab1f440b5432b972e12b41b38630845f1134484421d8a62144c12441c59bd237ac1178b8f08d62e440e2821c85a70bd4457877c85672e3c17a816f03b50ab623386cc853b175405280b4842f0f442d4420997362d2c3e3404d842e013410440539306122c22e40079736001c45480530bae261c4c485e709ba2e6c00380530bae066c35441b597362cbc1954007836a015414e8007055a0a6c345815b08f50ab625a835a84cf16b415941b580a60dec1b6847d061a383c1b88d3b048614cc0638e1b1c4638bc721853b0a7a3b4c2aa83b9000e0a741aa88af0fba30a41b984ad1f6e40045cd856d0b960d841cb8dd716962d246ef8f3911fe19d43eb86b30abe0e1c3c187810d4a3f5c32d84851c9617ec7d38b2d055a))) (q (ReplayFast.packedGroup 6 0x1e760608700815f1e743cf80ae8db7388c36d473783ea19b443e42858fea1f342e282848c0318045cc436996d60da209ec13d03091cce715881c813f11ec04f816a8e5701641174711910a1aca376ca651f490c6e470831a8dcb3b6c23f431b86361b9236dc87d10511a665b580b88d2b21f444f4107933a11e206ec10701b918062b687368997287c23c44a791121cca01fc0a5007e137223fc5230d290ba623f81e397361a942eb41d987a2223a09dc48b014a1c4436d843b0baa10cc14981eb02ee206c14e8a1f02761ba2060c48b018203640df84cb08b6010450f8600839f11ec3d941cd8b021caa0ddc9890bad043e144847c820b2b1c25340dd820a1bb202ecb9b14860372023c30315360734087403f8336122c44e4029802e1a62012cb8f00762e645c780250a9e011a012c02517322e3c0cd81c10052073c052809b033a06ea014cb8f03c607645fa8b98804b2e3c012802903c607645fa8b98805300a402e82e8804b009401f82e88743090c4068ed310ae0e8411843f18b6a0fc23dfcb9706ce19fa1f6c0e101c60fb2046c16901191c76711830d0f7d1c5638a82eb0e3a0dca395c72b043920a6715881d861a1f7a388c48b0e210e2e1a0838a902f108479c8f4080272e64009800f0352122214cc19d118e0a6240ac74d0389204e0cd8308901f151c0d886768ca71dec32948098a361afc4068ee7172a215c3e18230900f287c23389aa90033b7420042c9969a0b223e9cb4d0fa5085e233821680ff08dc03f44d184861afc3a681f0838307042688b908ffb1ff45c947b5971e151c0234735971e06942a785c68e073ce42b7461f8ac612a22e5c61f07722e5223bc73d040215c21b0c6b90b962e44465836108ee2e3a366c1c90d9a370a01cc46f007114261ac85d3092a1cd2152c2a50a111a9e6ea86a68d2b22943818201902e3bc2013c0a5004d0146028820082872e44465877b0285039e07280e70db9169615283670b4919fe5cb84ad098902fe05f84c68c1b02943068bfd0d2919a654c820f0cd107260e4888710021ed428d4039807217921a6c80d038a1afa145c89f061a1f7a143c2e3050e19fa00dc48700360d341454805890e117a401c6bf0cda090a36dc3130db5065656381948ffb22bc18447fb939a1f9c46b43ed8b9e22bc1f640b7816e2e3a3fac51f0be116ee10385ba8fd3146c35f46b18bea1ac23eacb990a9e23423e7ce23061a38ac3b640d781ae221c40087b511591a9e3fa8ddf10021b346e188ac8a7714ec35347cd8926147c29e85f10fa906ce3fa81b28e073c3440a46b39e1a20722b8cf0d0ae1155e785881c8a671c0c2ab45238e063bda290c6b30aad08ae1158e1c801708ac00540c7818e386a28fc0c71c39124e063800a80df01bc290424380de148a0fac06f1c310726121851e8203090c29940d78202147a040c47b0101032606480d6828f124c5cb405f86da051a02dc1f50046072402f805a891312245cc40df81be2e4a3bbcb6b0eed1eb652987e887570eac5cc45bd8f9e2e42259c4b3173115462a88b9a81bb16f45cd40db81ce1eb2069c7cd1735033606d80dd01a60334430405981aa016232cc9890cb103b652680ec8ff30364016449986da126206fc6c101bd1a9e29e86a68fab17143ea46a78d4e1f522a1ce23061a150a3fac1010a651fbe1f285e88a53388c18685288fb70dfc34645c3800e170a397c16307f112e652181c68137128c3ed81d880db026c036812285632e443c38b9111961cba131c4b904c501661ee8058813f123c04f4147895a051c15840b3867a02cc1c247ed97222b6c3b54147828e097a3f4c75b0dc1183e3bd878b0c1e2e3a17fc75b05fd0e961d28b9486f72e4456d84ed03a6061a131c26306f5000619b8000813f015404f44118e9a225c20883f28c7b2e4456d863c82cb17bc0b2468b80aa1a2a2fdc19d0bf5185e30b8b908fb3170425485f3047a18b23c6cb9b12f62d3c34646d7833613ba347cb930d721a3a21bc4430dae2212137c2a5086e1e3203acb9500ea0154345835308f5072e3c5844a810307ac0404129813601b4094405f80be072a0fcc013001a09bc0fc47d79736051432e47d38ebe130a29ac8851056205c29a465f92f6197a2d9cb93063a001c5c8455d96aa1ff2234cb4b0ab906662d982f308d20662244c44d0c1d04ce5cd813318f220621c1c48907051f3e2768c4b0ed51f0e6b28d630e9a1c641ed41278916049a3decf4d13b63d3a3c7cb9b12f61e3a3cdcee9172a0ee42b34773867a06121d5c55b0755176632185d88e130694139854714862e5a382c48b07ca115a369c03d0a9e11bc20d46cd9722375423584d28d4f0d2c2e2411b82a6046c3274371939e0dc22b0c5590ac22e92193c3270a4502c60588b908d3f0db42ea868c8d37229c45a8ba68c93060c2ea8a968abf201c5cc45578aae157c40b8ef4874b01542b683a48c2f2b6c3cd451b8486146a30ac69b0bb328dc38445c991561a1459f86cc8b5f1b143f642858d66159c77a82e5050909663de886c83b7096412d81da83231d3444b819107e5134e6ef888684cf3f1c1a884d3172d03b607080e501da185206bc0d70542099a259c1b109650a560ce88c7052916963fc835e8a5338bc721444795822b0c5d340bd8272111c05e44d59bd237ac3f787f5174d126e3e186488517) (q (ReplayFast.packedGroup 6 0x41e3cc803f173625ec59f8b6b0901040e0b08184818318e4386861481631f0c12140af8e9e1c5c38a40ad972a1364634827080eb2e5c0b787b709ad019e41a8f2c80a70c54086404d9f6e3ce42b7858d0ec23eac7dd821f07f60bdc12482e107ea3f2c2978fc71f9221542c8403f807e1e640994047840e0f1a021cfcf0b361ca201fcb99007e15945cd88ab008e2e5c0268747028a081402480430d7a0e64422883d0efe177417c404380ce2e6c0238b97009a051401f88ab00921d1c1028b310916010c0cd86c10b3a06d424f8893108220fc12287b0808704cc5cc80670d0a2e6c0238b97009a051401f88ab00921d1c102885f1662010c1f283e900a61f2410640438636206c3128a1f0085019e09981d8809b2e6401f8565034e2e3a024c3130c19011e01f8469173100fe5cd803f1fae04cc7258b350c022e5477380470092013418e8dd700ce011c35c8b990bb6121425b805280cf2e5c521814511561a145cb83511a7604046ef86190f9a3b4c3fa85c50a421ae43ee8b991ec607647929001087607b42ea851b0866370402980af07ca1c1414286b6809b392c69d81010092370c0e487f50b8a00fc5cd86010266011c0268ed30f9a2e5c1a88b8f0d56069c10d8b351fae3edc7b188ab03b20c4c0528f252002073436d851b1bae0cb41fb81ff0f120a4c352869e80a71c04027879c809b04cc5c78485105501267258133173600fc02386b9166a2e644558b4d0cb223242778049028e179c2ed898706b5012601f8b99173604cc72580470d7223242ee85a10c022e545c7854f0c0a01240998b8f090a20aa024cb970b921e5c3ab848b06fa132c23040478c022cd47eb8b991f6e3d8c69d8101092622ac6a781d91e4a01245cb8a4306a201345cc8b3500922e5c1a88a431f4a07647928d4f0c023b9c5ca86851fae2d845b38fb71ec634ec080849311563ce42138b4d0b921e5c3ae881b0636287c020810b08f204d41978609008e1d7c80087d7171e370c0dc821b034a3b4c28f861303ba238c0de404d8626029402981450e8e3b4c2a182512002127c2ea829303061cec0268dd703fe07dc0fe855f00ce14dc2e740678d0a051418980c1027501367118fa51dce2e540808f391bbe18643fa85c5039a01343454053972e0d447d28d4f0c023b9c5ca8fd71a76040479c8b8f1b86086c0e48ed30fea1f342e29001039a1b6c125804d912e1c7c3e1826a8093176c24284b708e61c0201fcfb7173604cc4558e4b166a00fc35c832309c2137c02488ab173600fc35c84df0d122e641748b8f0bae151435c88ab0df6129c23c81df066e287c081805311be078a024cb97009205143134049972e0d447d28d3b0202375c6ef86190f9a3b4c3fa85c50a4206745cc83611ec63ce45c78dc30436146c36d8edb0a4611dc2ab87670b023f5c80085d7043a3f3c7df87270ee2012435c86fb020d012679286e504ca3d1402680b110723d6a01fcb9b115600fc5cb8a4300ea1374024878101be19e2024ce4b173600fc5cb88e51a7604046e181c90f9a3b4c3fa85c50a422e645c7854f043604cc245883b14860e5c14e85d506a23edc7b188ab0906375c28d86db1db6148c23b90011fae019c24580a50852119c22e840300920eb40c240679e4a0994033885280eb23940528313091620ec5218397053a17540cd842d025202b40c2403f97362cd401f80df021e0c4c05282e90d7a072a01fc83b0eba3b4c0998b9b171e01d47738e4b1a7604046e181c90d261fd42e287ff0926147c29e82510a42388c5cc88ab0a8a00fc05281a502de168c10d8b351f6e3d8c79c84831bae146c36d8edb08ee3bc42ab8287055a010416885d6850f3c943dc8fd720021c4c2cd8f2d0f4e1dc47a08fa704d20a1c25c8761075a2252174c0df05d11c4e6a788350ea62212349cb9b171e2e640d28b4d0b420e5a345c1011bbe186428e87370e65072e0f182890e76071c38940759732151c189848b034a15b402a868b10ca0364226844a807f2e5403a856d00aa12dc03381cb007d184e0e48b4d10fa07d428d8d651ac61c7c6eb87190ebe1a4a0a3cb970e8e1ae445586850fba2cfc30982a711f2051c2ff47538f860ffa359c3390e55166e79c859b04023d122abcf390aee15cc7a282ef1e4a1b92100c55704021aca378c39b0f7a1bc238fcd650e3e358a142c81b0df6287c3a9426b88920a120e6cee71db63bc479c85210ffe1ee41728f451f4a3ce42bb8767039a09aa132cfa51dce3ce476d87b91de23d141328577110a1d9c0e6cfa5172e15e43e5885d039911ce052848b08e5215655e85270df11f9e6b28d63112e1c7c22447a79e723d142bb87671e4a1e9a378c7e70de10e8677383a11729073622481cc90a723c4345484b807a154c19b885490770fac2eb471383060a4a280c7130259108e2808422848b23dc12248359dba3bc421b42a99c720aa471b48338042007c1d347cb81de03c42e540f981ee03e42e54579802e00641d34469895a176a163cb9b148611a20f6c7ff1f4a3edc79c82e503da0b1c36d41ed8ffe1b9476d8f451de215e40f647b99da61b92381c59d0f19186647e81c8879f1c0c3b041ed9f4a3edc13587671dfa3bfc30c83cf0f7107a60f481ec83772e6c5a587ca821f06ec087482b9732176c25b879e9053227c40e45358a6a3cb23cfc66f0e01) (ReplayFast.packedGroup 6 0x2e445ca819d0a2a0a4c0c186e11e723edc5c988cb1a9e34ec0808e0f018e129c1a582451c2e1f3c12a83351c4638ac1868fd71dce375472587df117e10cc08a82f5115e2e3c6e1816f0a36009407b844907c63b742b985310b36093c2c0821d032e07dc1fd8fcf1022233c7a08f2d1e4a0f4404585de822b3b9c45f84331e723154465819d09ba18740cd8f6300d211241f185730ece160422f821d1e4a11740cb4113972e12b40b7863106560bb4363408b880a10a2001cb9300062dac5b088791116392c5ca8b9115b62e545c98ee71c1e34ec2538e170202031c1a587cf061a388c7158b911196353c38f8327018622fc3e586351baa147438e8edd1de222141008f63048a095419a84331f4e31544668fd7011618943b581df0306216c2e98fb7015e02b42108419084e206c79684671e49022e5cc8b9517262e5c7738e0f1a76129c70b8101018e0d2c3e7830d1c4638ac5c888cb1a9e1c7c19380c3117e1f2c31a8dd50a3a1c7476e8ef1110a08041228255066a10cc0788fa7118623347eb8b8f1b860e84797808b084225ec5a587db0052109c7db84ad0ba618c427e885a81173cbc5cb830d1c1e34ec2538e171c4638ac5c888cb1a9e1c7c19380c31f4e0404063834b0f9e3ce42cd826511823d041d68fb70596022c7928ed30995000e5c88b9515b6000a056cf390b36099417b4029901602bc1b981ad1436064a001ce4b172a3b9c7078d3b094e385c08080c706961f3c1868e231c562e445c988cb1a9e1c7c19380c3117e1f2c31a8dd50a3a1c7476e8ef1110a08041228255066a10cc31d800301de03c45cb88c318aa23340ce8fd71732122c052851505260e5c0c1876b09d22e3c6e181130fe204540de83a1015a12b40bf848106fe2ca4596863106562e9c27b80291436112c11b81b107f2271416d40ad9e5e3e9c5cb8b951f6e080c79c859b04ca3d04460824f1022161410e819703ee0fec7e7821f1f920f4c7d58a83088a1d8c0568f62832725b4512819285db0bb417945158baa0e5a250c19b0b9e1ecc07687788903232c0ce869d08720fac24580a510b60ec405a817908f601a43be8126835f0d4469d83af1ec61d8c4488fcf041a065c0fb84071f963eec7d58fad1f4a06bc52f888d0c16219c25044159f6e3e9c5cb8e0f0ee2204413a85850cea15e438e8857090107b65c78163172e151405284b108f601a40f6823706f210542f78870890316341518fab043e3eec1068479032e3f1c7e481f7157a101c09a82ac84eb3edc7d38811172e11241f18763090107b65cb8545095a07b413a44819f9e3eac24042f385e604e428a44819f4e2e5c7db83e3090111a67a084688acb2e4456d875f0585157e4c18660875b1d9c3b888110b0a0bdc10e8fc71f9209242938abd03ee1be41d644cb850e108426542879e72155c2c6876705460a1a026cfb71db61ffc2ab859b08e61d9c3b88fc71f922044293858507ce215c026453d9dce383c29e8ef11da63b6a29fcd4f1a7618a41288f411e5a14fc41a454d9a9e3b9c7078d3b0a7a3bc47698eda8a872e5c2a2874d112e1dcc3df453f8fce098a29ecee7172a20d444287c304c5134635c88cb07f90f167738ed3094e385c71587df1db63bc45ca8dd5172222141e287c30a390ff6348870b0bb10ef67738ed31db63bc41868e23172a383c41a83c5077a1c7207bc30d1c46383c69d871d101a145c12184d101ee0fca1e3c6bf061a2032173c5d307a2122c05282e7103611ec1ab83c707fa1e4a29bc8c7115e152c2e783088a633b9c77883c5172914be41a88828a5b2074414866500dd147e76982308a27233c174408b8922022a156c59105590b2648382c185120abe56d82c8828f0eb40fb40bd8ec60a8c222858b0b1902665a78adb12161d7c1448aa28117051c5cb8547055e058c19c816f0b6a01642f7816b0ff20cac1af80990116167c17680bd0581134e3918318899715d43b18767050d129e08086cc89273f3c7d584819f7611e614285ec87eb3ce417783f4825f122c097442d8b0a0874124842d03ed11ce76d85570b360bda22ec45d03ed0fd62b983f488d3233c12782e8871f2e6429f838e88c31884408445d87f61ee43d242e385c6072222ac6bf102a200a100c765040110ce3b2847687eb1d9c1fa442d8b9a0eb2168c575104e093c16844278aea209c17b440384ca163412786af05d10b8e33684d28267035c3368132820f00fc0838b9717362d2c4bd8b3506b6176a170c58505c50a1e7d5828704e2087c10e82e087eb18a416843d98b0a0a141658fb6875b1d8c1fd8fab043d0e2e7d58270866b3b4c290432384ca3d043b3825105a316043b8821d1022065c7e782d0862b18a417bc7670ee20ba62c0881105c708747e782e184920b461fd81f684af3d5c12b42ad8b263f32143c2e30b050a16393858284e31c9c7e0426b9e8e3d72132cf450aed09467a28f5c848b124c29e400b801614f210ed0010a590836800853083ef400428941f596d62e6a0f6c5a5172d03464e487fa8193034406440538ba2014a0eec7431725073600884728397203c5cc41bd8a8e2e6200dc021003506e630f8b9883670f6419a41998ca62e420b0c677173101be09d806e828f15340cc40db81c6036a09dc1c903e9030646486b9018104ce0d9888682530b942ba410f88aa3cb2086c5530715))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae451b837109b205341e0815906fa061c34d8110809b163c439851e801b3e9c5cb8b91172a2b6c7db80031a76040470780c7094e0d2c1228e170f9e095419a8e231c560c347eb8b931dce375479c800d16d63d8c0308b8f1b8211ac3bd84ed03a6146c09a86bf018622fc21981930ae618a417b83ad07c63d042bc8ed303b23b6c792823e801b000c5c98023171e14540018b9317221cc43c387890d4a208c5c98b99172e151c5c887310f161a843bd816f0916086425b847b001a1b141b787b50f8a08dc1f480930dc500365ca8b9317322e5c2a38b910e621e2c3508219096e085c7928dd51a761dec6e1851b1dce383c2538e170202031c1a587cf1c4638ac1868e4b0fbe22fc1228255066a10cc0b78fa71fae3d8c380800d00661d143e284bd06de1fac35c8d4f01ee3b4c1de804c80c33ce47738e0f1a76129c70b8101018e0d2c3e78e231c560c345c98e4b0fbe22fc1228255066a10cc5b5819304ca3d8c5c88fd71baa076479280611a9e0c746e1851b031101865cc8b9517263b9c7078d3b094e385c08080c706961f3c7118e2b061a392c3ef88bf048a095419a8433172e151c5b5848b1f4e2e4456d8fb71baa010c6e188af0ef613b4409831d01161c1423a83e307d2018413387d483133ce47d38b971f6e3b4c1de8edb01e7166c7968f410759010e79c8ee71c1e34ec2538e170202031c1a587cf1c4638ac18687df117e091412a83350866064c1328f631f4e2e5c7db8fd71baa2e4428d80f7022a3b7441a8f410b360eb2011cb91115e1dec24b400380061dd45c98b910046174c42d817f119631540ce8042816b122c5cc854f02c210d41d8887e8087122c28285110a1a0eec06c882d00d218bc176402380062e4c2a88f631722232c6a788c3119a34ec0808e0f018e129c1a582451c2e1f3c12a83351c4638ac1868fd71dce37547db87751e72008c5b08e4b0fbe22fc219819304ca010c79c8ee71c1e34ec2538e170202031c1a587cf1c4638ac18687df117e091412a83350866064c13283511ec63f5c5c98dd517221c7c31a85870a3a1c7476e85310b361dc413482e1112202d40ec8f24816b1f2c7738f2d1e820a8c2c68ed310ad010e0ca8b8f1b8211ac28d81d90e3a3c9441a80428047000c3ba8f3906a22e445ca8adb1f6e02945c9848b0aa23d8c59788cb1a9e3154466819d1a76040470780c7094e0d2c1228e170f9e095419a8e231c560c347eb8b991dce071c21c80db10b60fac0c180b508521c6c079821305aa0fcc19380c3117e10cc0118ee71c1e34ec2538e170202031c1a587cf061a388c7158b911726232c6a78b9515b6000c59781c710b6060c079843907d61c6c10983f3064e030c45f824504aa0cd42198dd50a3a0b5455283971686036c3ba8f3906a23edc2a88f63118631544668fd70c6a161c3f68dc31c960e842878edd0a6208042cd88c11e5e099413483231e8216047d28a650956173c26e8ed3116a0ea40d74023830e04d434089e30ae6008c5568989165e071c052848b14c6299425587b10b9e06242a2831f09ba2e3c17a886702de026c50d808f07660de42da83e080473e943b38581043a392c0cb880d03ee3b7441a8022832b3b9c7078d3b094e385c08080c706961f3c7118e2b061a1f7c45f824504aa0cd4219819304ca3d8c7eb8b9303b23c941e2804386a22e445ca8adb1f6e37547968f4104d61dc413482e111221d8c15184450f7a10fc224813507521bc42c681c5088e225c109833f0a3e24f40ca8dc28047010c1fd4003972634ec001802316d62d841018b971dce383c2538e170202031c1a587cf1c4638ac1868e4b0fbe22fc1228255066a10cc7b18fa71722232c62a819d1fae2e646ea81930ba6216c0bf82e71e4a0be47d38ee71c1e129c70b8101018e0d2c3e78e231c560c343ef88bf048a095419a8b95086610842ba876712f605e45cb84ad05962e444658d4f118623346ea84fd16961f6c24f863116522e3c6e0860b08d6146c38e8edd1de2221479688270ee20a1410e824903ee0fec7e782711f561d8c179858e85f32e6424584ad0596392c6a7808b0f7614341dd80d9039620b403482ec85e7150c28f42ed80b60be2101cb9317222334461800300462d8443c888b004a3edc7738e0f1a76129c70b8101018e0d2c3e78e231c560c3472587df117e091412a8335172a10cc5b58f631f4e232c6a78fd71baa022c21086e10f8237ac0c984270406383c69d8e23061a076479283c51e59080e6e081d90a363c9438e81bd906a3cb20c9c7b903b23c9208ace0f1a76129c70b8e231c560c343ef8dd51722146c07b8edd0a623cb40ec8f2481173d8c7eb8ee71c1e3ce40ec8f250f72099417b862904a2111421f84491e82071444b8f2d0a3a01ce38e8834804b0bac05783730d02286c374402380062e445c9819d1a76040470780c7094e0d2c1228e170f9e095419a8e231c56029428a8293072e022c0bf848106fe2d2c0ce80a505262e645cb848b1f4e232c1868023172e12b417a88af171e05bc31880250a320d9c27d835f0ce201cc16940239dce392c3ef88bf08663ce40bc817f173212b4165848b18aa232c0ce8fd709ba18740cd8f63105a01a427884491e4a15cc3dc87670c521dc4142821d032e07dc1fd8fcf10221eec28683bb00461514225408b814a2e5c24580031f4e) (ReplayFast.packedGroup 6 0x2e543d68042804702945c9848b172e00346e08b91171e1dec5cc8545008e008c2e984b1033a232c42d817f08f618fc3d5805b02c1011e5c98b91001a2e3c0018a5314a2173c3fe8b911726232c0018a5114a63edc79c8fa7172e3b9c7078d3b094e385c08080c706961f3c1868e231c5637540068dc10a362e3c23586bf018622fc1228255066a10cc7eb804316d63d8c0ec81931c963c94132871d0a7e14bc1d640438ef61b72006c00314860032013c1b109160294380843506ae010c4e883c8801b2e4c5cc804700060db45cb8547001a2e441b586fd09761cc40d88b6b01262e4c5c88b9506da1bf43988b6b1ec62bc457c8adb03863c944bd8e4b1fae1eb4528890b0b9e1ff46e180271a9e190c51b844107fa13640a883b4808f2e645c98b970a8e0034001836d17220dac2ff808b00c21cc2021c1d910fe16ec335400d8006290c0068043001a2e4c5cc8b9702de2e444658c55033a1b145b5830b03d9010e5cb8b990396058c049400d801a2e645ca8b93172e151c001836d00862dac361807505120cdc023404380060db45cc8b9517260dac5cb8547097600345c88c791c96070c79288cb1a9e3f5c7b180270086370a023c18b0fa900a60148024808706c44858b9115b62e5c2a38c55086a1c0440d87c7066e0f3450f84e5098a107c42d81830fda19a2013cee71c1e34ec2538e170202031c1a587cf1c4638ac18687df117e091412a8335172a10cc3dc84210aea3e9c3b3890b17222b6c7db8b971baa146c07b88351e5a209c21387711f8e3f244088525041e2aec21683f3009900365cc8b93172e151c0b78b9111960674001836d09160294006849102c606ac2e984b110b611ec0bc8027024e0e7c0c2811302720de409b85ad0b621584259400d8006294c5c98a510b9e02942458b99172e151c0b78b9118aa232c0ce836d097606c40068b6b0f6e0c2c03a83490f8e026c19e83790fc900365c9800306da294452981c31e4a2e444658d4f18aa23347258fd71ec6010c6e186dd16c23edc7078d3b094e385c7118e2b061a1f7c08080c706961f3c3dc8ee7117e091412a833508663ce41328fa71baa2e447698189078a147423980af1ac9000e06580c9165e25ec24f8b911726000c2a8800d022a2e644bd8b2f02c6153c0b081b111b226fc21a8701008e19aa08acb8f0b0e1dec45786b712f62cbc4df81d908b21bbc25087fc81972e545c98b91000603242a88b2f001a076405a8b8f0b0e22bc3bd86b709e6116421c849f16ce2d845c8877b165e2b6c0e982ff152a2d0c16184e70c820b341b289d70a06061a05acb9902c602d2064c003001a032c5c78dc100462e445c9811517321dec45786b7172e12b42a280c9095103365cb84211ec63b9c45f8d3b0202383c06384a70696091412a833508662e4423582cb1f4e3f5c6ea81930d6a109c7928f2d1c960c742a640c98ab22e5c2a2897b095a12445a585070a1a13e43ed84c5097e0cdc0b380bb058a033443f86e7081e0322011cb9705962e4c79c8ee71c1e34ec2538e170202031c1a587cf061a388c7158dd50a362e4423586bf018622fc1228255066a10cc3bd88af0d6e3e9c5cb8fd70d6a3c9401187b916d63d8c725831d0e3a353c29f88350ee23cb47a08ed310120a1a08ac6c516d616da065c00d17322e4c0b1800317222e645cb84ad0dfa072c3988b6b012712c4380408b816a1bf45b58730801b000c69d81011c1e031c253834b048a385c3e78255066a388c715830d1fae2e545c98ee71baa2e447db8adb001a15441a887751ec63ce4245811517262e44001800d172a2e640338b6116ce3b9c7078d3b094e385c08080c706961f3c7118e2b061a392c3ef88bf048a095419a84330eea122c79c83510aa22b6c7db8dd50126370c457877b09da0c743fe86b71a9e1ebc3ae84f3032a022c1f484350876057c7d287d50222032a049c1d91e4a3b9c7078d3b094e385c08080c706961f3c7118e2b061a2e5472587df117e091412a83350866064c1328f6306a23f5c6ea8b910a3601cc3b8826905c222440498f41077a3cb208acb8f1b82161c23588af0ef6074c28d86bf0d6e04d4061845f032618a445f84331e4a09943b8826905c222443b18f411e5a20d44068e4a82231d1422640939e4a2e44707876305463d347a784450b1a278c0f883db0e3a3b4c42b40739c1e18a41288f4d1e9e11147a089e303e201cc796406781b6196c39889890be900365ca8b93001a2e443708183041210847d38b971f6e000c69d81011c1e031c253834b048a385c3e78255066a388c715830d1fae3b9c6ea80671c1e34ec2538e170202031c1a587cf172600341048b951696388c715830d1c961f7c0c98ee7117e091412a8335086602942458b9112f62b6c12f86e10eaa0e5c5b3849f1652024c6a78b611ec6060c2108fa7172e3edc0018fd703b23c940888dc3115e1ff4409840d01760b1420c846d052603341e283171e5a0c1c21341119dce383c69d84a71c2e0404063834b0f9e388c715830d0fbe22fc1228255066a2e5421981930aea3d8c5c88adb1f6e3f5c6ea8115084e209c7e3880b075a0f2c29283310099019e5c78dc108d622bc28d88130d7e030c45f8433032602942458f631c1e076405d8457058a3c9420c846d0526033418b8e4b060e1c74033842681272e544858adb0c86)) (q (ReplayFast.packedGroup 6 0x38ac6ea8dc30a36207429982e508423b4c37285751db6000c1dc830d1f6e2e645cb85471f4e03dc20084371e5a209c12780c31ec6008c774874b0b1e233c17485411f8e3f2406682570a4a2aec3a688730815030e7d38e0f1a76129c70b8101018e0d2c3e7824504aa2e445c78e231c5637546e1851b103a14cc1728ed30dca15d407b8edb080210dc796882700060ee41868fb705ee3f1c7e48abb157a0fcc061402980062e645c78b931722375469d8dc30a363f5c5cb80131c1e129c70b8101018e0d2c3e78e4b1c4638ac40e8f25048a095429982e5022a2dac052854702de3b4c1dc86e5029e045c014836d04e618bc21a85690ab60e7436884db0b7e11ec2d4884f024100a65c88b8f1baa34ec6e1851b1fae392c70784a71c2e388c715881d1e4a0404063834b0f9e091412a853305ca2e645c98003172e004c08a8b6b07723b4c372814f014a1254014860f0f1612d417d83ab005611ec2b4839d03d61a5c09084630b7e213a014c00317322e3c5c98b911baa34ec6e1851b1fae2e5c0098e0f094e385c08080c706961f3c7258e231c562074792824504aa14cc172811513062dac1dc8ed30dca155c76d8523026e1b1450a8f391f4e353c07b8401086e3cb42cd8f41049e00a456d813901e6067439840f3814a3edc7d38b9701e6053408641178d8a28545b58983056219841cc811706c21bd4375414f9e723c94774864d00e600a20a6c01f087e218c289413992a2251c5064137846e0aec3e383790bde00aa08ac115086a00ac0f54115972e093425a84da822706c40d487008223233446183a8821b0294079808f0c921e82079c363089e1eaa076c71f112e09d2021cdd500862e4201dc03b0219038e1a08467134e18da066ca1510c61e543c88868818715d47db8dc3171e3e9c5cb8dd5172210044428f2d084e209c7e38fc901862aec29288db0b1d00a679c8f2d1e823e9c132824f1da63edc7118ee9172e383c01480e30e96033431a871c81c70ba420188cf0196215a066ce0f07c619d41e340cb9c1e111421f82a906990326452831481873e9c5cb8fb7075902d6769864d1db6024a04cc8970461024e7db8f391f4e03cc5cb407588f60142001c0031735011e41980f910e5009e2e287b905521f7a001c0471732153c001807517222e545c982bf12f6024c597842f0afe1e340b0836d0352009a023cb8f1b82000c5c98075057e2e4446387fd0d8202d45cc8b9517262e5c2a2800300ea0afc5c88adb013612b425481990ef616f413d88af0e922d845b388c70ffa1b047078d3b094e385c2358dd50a36392c1458101018e0d2c2e286b70eee25ec06681d908b20bf43af80470132081c0f782cf0f1a057445089b10c9e2ca436c831902ae289416d40b5965e1c0a049cb990a9e2e445ca88c7172e2b6c04d8161039607040d4873116d6024a04dcb910f5a1d7c31e80e30579022e796842680eb3ce45cc8b951726000c5c888c71fae3b9c7078d3b094e385c08080c70696375456d875f00ea239411c87970cba0d445218f63130e262431e85f501c206342a580ed0eb20ac4245862d171e370c09a84750a3602940ec887f01b203547928e4b0a76171402d8335117e10cc3dc85730c52022c35684c10a0e18ba03acb91172a2b6c5cc8b9300062e5c2a280750cb2185c0b985f50f160584164408b9f6e0c1437682f680eb2e445c98b951a9e2e645cb85451f4e000c3af8b4d15b63ce44638fd71dce383c69d84a71c2e0404063834b048a3754186808b17322e5c2a28b9300062e44463804d00ea2dac05a408b971e370423588af0ef61ddc2b282cf0a36227c36b81ef1ec6076402b8641009a1db405d84f3058a20b43f18f251c961ff45b38b6104aa0cd4236831706020b9414586bd060e064c144853f0d1a1dc459483310c1614f41318f2d1da6215c7a084ca80eb3edc69d81011c1e031c2538e4b0a760d2c2e2833517262e5c0b78b9509162e642a28fa700062e443af8f39118e3f5c7738e171baa01d45c8875f15b62e6446386c50d821af43ae87af05920fa421a85f50faa044419d40758ffa370c28d804d16d62d9c5b08f6300ea18ec02d88bf0326022c3208b990a8a1e2c3c386fd0d421d1435286510e01022e21982651e722e4442181ef06ee1bc40304075973215145c8875f169a2b6c46385f908621e2c3c387890dfa17fc35086a50ca20abc0a78701120e00cc0be84f5097901861f1831480b7353c145852d1aca358c3a6871903e1013639885ff08f9011e5c88adb151e2944358828880872e3c6e0846b0fd100a679c8f2d1e823edc7d38b97118216344088585043a065c0fb83fb1f9e087c7e38fc91f56149c55e86f904ad008e3628a15030100367e482eb14fa1fb2001c00314862e5c0148b990a8a2e545c98023001a2e445c7877b00060db42548adb008e2e645c9800306da2e5c2a284a9008600a2023c4ed172e15144bd8b910ef6294c52884f903a6173c33f827b0b6e081c1a08af10cd5010e5c885070a1a216a014cb951726008c7d38ee71c1e34ec2538e170202031c1a587cf061a388c7158dd5001a370428d8b91171e11ac35f80c3117e091412a83350866000c7eb87ad14a2173c3fe8b950f5a173c7db84211dce22fc457846b1c1e2334461804316d62d847b180291c961c7441a8201084e3cb40ec8f248087) (q (ReplayFast.packedGroup 6 0x1d2415f8fd703ba2d9c5b086c10c360a24079878d0fb62ca402580291b82004c061400d81362d2c4bd8b971732000c00685a10fb62e447928d3b0202383c06384a70696392c2e2853b061a385c7118e2b0fbe14cc172848f1ec6008c2a283b91a9e10847db846b1baa3f5c25782190d4215a42ad84b7049a11ec22d80bb08da0a84012802b09120de40328282804b3704021880d1dba11fc0458fa71ec63c9469d81011c1e031c253834b1c96171429d830d1c2e388c71587df0a660b9404d84210086203476e847f0aea1d9c6e08b4b12f61a34596800307723edc5c8802308d63754078871f004a07443ad888508c202d2045ced3011500a669d81011c1e031c2538e4b0a760d2c2e2879b05ca2e445c9877b08d62e647d38b971c2e375428d828b0f7200a45c88b930ef61f8420b84ea80530f8c2138f2d0ce6098c20b84a5066100367928d3b0202383c06384a70696392c2e2853b061a385c7118e2b0fbe14cc1728003091e3d8c0118b93115e2e443bd83b9013610847db8fa70052010c4068edd08fe003450d8a1d107e3b4c36b8401119a230c44283731e5a3f5c213400d9e4a34ec0808e0f018e129c1a58e4b0b8a14ec1868e171c4638ac3ef853305ca026c21080290086203476e847f1b823d8c0118b93115e2e443bd8b99172e15140018d4f1f6e11ac7d38dd5001a060c3aa875b01520db45288a7d09523f5c2e78fc909de109c0ce8f2d088610dc1d181d1014a20b442d889707e6036420c800509b6199a054cb91001a1d6c3aa8f631e4a34ec0808e0f018e129c1a58e4b0b8a14ec1868e171c4638ac3ef853305ca026c21080290086203476e847f1b82008c00183b91a9e2d2c4bd8fb708d637543468b2d1fae0094769808b880221d47d388270ee220442ba87671c96353c5cb8427085a0f8c04c858e804b3f5c7d38f251a76040470780c7094e0d2c72585c50a760c3470b8e231c561f7c29982e50842010c4068edd08fe37045c988af17221dec2358dd50e3e0e441df81d1015222141a38f2d159e109c4058342801b392c1868e0f1a76129c70b8e231c561f7c08080c70696171479280290086203476e847f1b8214ec29982e51ec6008c5c988af17221dec5cc8b970a8a000c1dc809b12f610847db8fa702260db45288a5309523f5c2e7823d09de0b3c4668109004a2e4c0848b91115e1dec5288a530b9e13bc46682cf12f61084792890b05aa0034073867b16c22bc413e810d135d00365288a530b9e3f5c4578b910ef63edc15e86231da60464200800d110a022a012c6731e5a109c1758025165a104a089cfa71ec634ec0808e0f018e129c1a58e4b0b8a14ec1868e171c4638ac3ef853305ca3b7423f85750ece000c2478b991a9e2d2c7db8b9717221b843398f2d104e1dc440880b51fae109c02583e2821b2ac40d64109915e2e443bd86250c660b5c14440b597221b84774830d1c463d8c725800307723edc2358fa7172e383c6ea8d3b0e3e162444c8fd7085900a65cc8b970006026c5a5897b004606c40d481d5016a1f6c1b68028816b2e5c0b787c7049a05ac1bc82808097012c1db82b881573ce4796859b08d1026e0118b931722026c5b5877b0615026e00180231a76040470780c7094e0d2c72585c50a762e4c4578b910ef63ce42358f251c2e37547b1809b1b82146c145853305ca02ac4638fd703ba1b0435e80f31dd21ee445f8265016902ae7928d3b0202383c06384a70696392c2e2853b1c2e2e44011846b1baa026c6e0851b051614cc1728f631732000c2d98d4f1e723edc7d38b971c461c741868edd0a4611fc1328fd7012610dc05581d081e72e442fc8953058102ae38f889700c31124030409b9732000c5cb80130229008e5cc802300062e3c5cb84ad0ac618ba02dc48f06b20eea026c3eb12f61fda011c02317322e5c5c7854717222e4c463805b16d6013202dcd3b0202383c06384a70696392c2e2853b00462e445c988c7171e2e5c00180131fae3edc6ea8dc30a362e642a38f251f4e385c7b1804d16ce2d84079836d14a2294c58284c904e62bc40f385cf0476229c0558421057e042404d82890f3619f4172805b0f72109c3268f2c81e7000c5cc8b8f172e004c01180f3169a25ec3ed80c281572e440f3848f118e029421a881b049a287c14d80ab040e10ac335811f13ba276c4f0881e81e72e4c5cc8023172e2e3c0018b4d002603cc5c880a5091e231c3af8b4d0026151c1f58987131231bc40d824d0bea287c25a829b01561f640f382070856198c0a440f38fb6030e3e380f28053044c19b829a804704345298b99171e2e4c5c88b9706da183c2a3833300522d2c4bd8e4b1fae030c5b581210046353c12040c39e4a383c69d84a71c2e0404063834b0f9e091412a8b91171e388c7158e4b103a14cc172802908423b4c372810d06da2e64001862f03ce294c5c98a510b9e2e5c3078547066625ec7eb8fb71f4e3d8c0618d4f119613bc45388b506c22d9c5788109084e3cb408b864c82432e5c0c585ef03421f1a08bc39d022610d41e641099f8e3f241b98a7d157a2aec50d84e70676042439240c39ec6030a086cb99171e2e4c0148b4b172e25ec3ed800300261f1c0868b6b01e504360148b4b072d03ce08980cd80561c02011cf251c1e34ec2538e170202031c1a587cf048a09545c88b8f1c46) (ReplayFast.packedGroup 6 0x1e602f8b97001a2e64011807f0e12069c24285db009606942a2802502de056c03b851508f6068c0f5844d01460d7430181e904c20782025c00d172e12140118b9316d62e640ad879e804b2e5c006807f1732008c5c980b5004a22bc35c83290096056c242866f0e0100965cb800d00462e4c2ed866f01e5008e5cc8fd71da634ec0808e0f00ca031c02f85290aaa0c347118fb700fe02d45c78dc1017207247738e170f9e38ac29087ff004a2e4c725831d0d7222bc3ef8dd706523b6c219851b1de2027c100804b1ec6008a025ca150122157a011c7dd172e15147d380231e5a3c943d4804b00f20f8c1fa836d0115008e7d380231e72242c5a5897b08420dc417582d0813f383c4428437106603e405d409197261ae438784de804b2e5c006807f171e02e47738ed300be34ec0808e0f018e14a46e081c91c2e1f3c3ff80650aaa14847118e2b173215147eb830d1f6e02d47d385db0d760db45c98e4b063a1ae40048b6b16c21f7c6eb87dd1ec63b6c219851b1de200940488835110a02a438e80f9031e03fa048c201015a2d2c4bd84210d1a109c03c8598804b009417580af04ce0f5c315405f80be00345cb8b990a8a02440d2827308f9024602f807f171e1a3a02fcb99001a024402f80a11725017e7eb8b97001a02d403f809106da151432c8fb71da634ec0808e0f00ca031c5c78dc101720724773834b0aaa027c5c98e4b0d722dac46488af0b8a3d8c07d823b0fba14843ff86050f061e042f3805f0d4a241c79c854905b201e409a8f2505ca15cc055870b106d02ae7d382eb0b96032201ac5010069027e7698d3b0202383c03280c71b8207241a585551c2e2e5c006807f171e02e47738fd7016a02441b685450cb23edc7d38341067a099c7928b931c960c7435c8b6b119222bc2e28dd71ec603ec11d87dd0a421ffc28d86050bce0b9402f89071e720b6409a857305ee18a445286e501f2126c145405f80be0302048cb970a8a170203fcb9700fe03bc2568b9880ff3b4c69d81011c1e0194063807f1b8607241a585551c2e00345c9809101de02843e785211c4638ac1898b970cde3edc7d38b991fae12d425b873501c6392c1bc809f0102218c792809d0bee3b9c01382e51db6044c1d388390ffe3bc42ba8885015502865cb866f01e60db423e407f9da634ec0808e0f00ca031c08685290aaa00345c9809101de3edc03f8b970cde03cc4bd8b4b093101fe79c80a5172e19bc0798313115e0db42a9816f1da63e9c5cc8fd7096a12dc003844d01c6392c1bc808108f607ac77380a100fe3c942e285f701ce0e9c2b387ff10c6061434388390212175417288a50ae618a41278581043a065c0fb83fb1f9e20443b88f630d8a260c11987db017d044e5a58b970cde03cc4bd8498821b00345c9809101de19bc1b68b9708fa03ce5b584850e0212dc5cc40ef972e176c0064091972e024407784ad173103be00685db172d03b62ed84ad173102465cc80ed06da392c5c98b8f115e3704769800d172e151425a84b708f603bc04880ef01da0db45a583968123122c003847d1dce0c4c0e6882500d2029422681eb0e560de404088490e5a3c942fb81850ba216fc343809102123d8c3628847056601043b78141027e0e1423683c3174903be5cb80ed096e12d45c9800d16d6073438040ed801a176c5cb40919e7234ec00680b51c46027476d8ef101e63cb47a08fa70202383c06381c90696171403285550a420b942ab87ff0b36093c1868fb71a9e2e5c3b8881101da16141258243082a203407787cb10ae16341e78fab043e3eec1068479032e1e540fb8445012103ce6a78885086e20cc3e1824b01e5012e5cb854508ce012a084c48b066e0cf423d8081083902c6058880c81e7383c711830d08aa2032060ca37121625ec06080f281f7070435440f384f61572073c313014a073414f857c81c71acc5cb40d7852605dc2be40c39a7604040e482e301f6370a05dc49b0e3902e65cc85b280473e9c1328767172e3d04191826b0ee2008a05acb99016a00345ca8b97034a13fa05acb93172a00345c78007173102a67078885086e20cc0e2871c813b383c6a7809c80df383c06b8e17049601bc14587df04420ada04ec0d71c2e38ac15487de813716fc3734091855a101a043c0b90b29018e5cb855302de0d042da84670386169c04384c71042018c226408b92f61232043cb970386169c1f7844c80f326940714065818e0912028c43500561cba025cb970b6a0d043d483750122114201dcd651ac60fcc39084d280530edc01d402390223f1c7e485850a4e2af410e86f9028e065a006cb9b00062e64006802317220c745c78b970a8e05bc5c985b5013a169c1a081c308ce113426383dd010e0fc403c82d300c618740fc402397262e445cc800d000614ac011877b115e13bc0ce8b9700b200a425a84b7089a11ec02840299722000c5cc800d00462e4c295877b115e13bc02c819d172e16d42a286c90952059c2338b9706820e241ba838d03660492011cb99001a2e3c0018b97038612dc19c846700460f743b44023867217bc5cb81c300561132006cb9b001a000c2cb8b96801b008c0068b910639009605785eb07c500365c98b9100460034457861c801b008c5c988af17221dec5cc8b970006353c04d8b4b12f610847db8f251ec6123c006875f118e)))) (q (q (ReplayFast.packedGroup 6 0x74016405b8d0a066c2e7883f017101365c98b9b14862cd40a2868d0baa1a140308b91063a1dec052848b01162d845b38adb0c0e067446182950532046c0c1823509d20b5402b871b0c7e03640f5402d9e7234ec6ea800b094e04cc2f885c501763c945c88ee70ffe146c03c80e31c46192c08a880d008e3d04135877104d204d43b18f4d1e9e111421f89dd038a064424e4021971e2e4c5cd80a509162cd44558b990a8a1ae446586a301221e2c3c484b7096a1a9423d87010d3e1954019802d023a076c059808e801300243d1800917362e5c52183511f4a392c69d84a71baa04cc2f885c5061a04043e68e2317222b6c7b18b931e723c9459780a31c1e18443ef853301fe1dec153831d1a9e3b4c0108b9b063a2e4c5cb82ff115e2cbc521804d0ba61a34543870711ee173c184805b10b614141aa40219f6e02dc28e802107e503fe7258d3b094e04043e68dd5026617c42e2830d1c46028c70786110fbe14cc5cb8f2500120d447d28f631e722e645c78dc300a2146c7db8ed3016f1b9407187670b0203b412481f701e2042440840a3972e2e6c5978f2517262e44052800914860d447d28e4b1a76129c6ea81330be2171408087cd1ec63ce4455808b16ce2d8407f8d4f1da61484091846b0e8e0514051820508763edc5a180b717362e5c5218b2f054e2e445c9877b01162d845b38f4d1e9e278c1bd88c31116044408d8104816f08443b3858101da09240fb80f110221dc431480b70dc9048e7258d3b094e375409985f10b8a04043e68b91172e3b4c2908009014a03fc6a78f2506a23e947118f6317322e3c6e18051003a3edc086cf391a761b9407187670b0203b412481f701e220443b8862904a23d347a78445087e3d044ee8191038a0ffc08940ff97362e5c5c983f711562cbc2438a4317320c7435c86a3171e1e2c3c486fd0a9e12bc352869f073a0e5421280ff029d022e5c983f7011500265cd8b971486392c69d84a71baa04cc2f885c500162e447b18b93000602ec59888ab07ee05340458b6716c20024235831d0e8e05146a7820508762d0c0518fb7016e04ea004c003029a34ec6ea800b026617c472585c501763d8c5cc8b8f1b86048c6ea8d3b1b86146c5c78003029a1a145c88b9717260fdc5cd88ab1662002c25381330be2392c2e280bb1ec62e6427086a30d7200245b0878900ea1a947db843b02762d0c36d851709aa286c08641239a9e007403a8fb7027502de36d851d1aca1c7c198812b158e088a051cb93173605344558b970e8e08143428b3117220fdc0458b6116ce051421d8b43016a0c743bd80a50916290c56d8b9900ea2a5454380b7059e13a40f786090e0e2b1c02b819d1116081c16e81230e460aca010c3d512a6084a00cc02100322e64047820b014605d4226816b03d6136a0a7cb990a9e1a14119820709c6201c1be8382804b00945cc40df81be078a0a6cb93007e2e445cd80a9028105262938abd07ce1be443a81478c521dc4437813481ef22442c280ed01ee065a0a0cb9b172622f4455848303361eca09fc1b1086a1c0425a84da82772e5c1a88fa51e723c94769810e822b3c9408a8f4104d61dc42bd80bd026b22442c280ed049203de0fb80f101ee04d4322410f9dce1ffc32587b901ce1d9c2c080ed049207dc0788811021e1dc205ecf25022a3d0405e413991222e5c7d28351092504de5cc854f034a181209ac3511f4d002e005813381f608aa092cb8f045210f40b48214821f18a41288f4d1e9e11147a089e3021d048634a881c823f05dc14984b8817b3c9405e40cb9dd23ce4769830d1c461f7c43b8f390ec60a8c065830e82131dc431482510196042208dc32f11360b7a08cc10b08e2206a023ce2310ea011c07a40c39dce030c769864a822f06441ff401d9baa34ec28d84a717221b6c28b8dd51a76146c2538e2304b21b6c00e80628227200429a40c18182102407340f5972a34ec08a875310e902c60588874817b044c07a80bc822b3b9c0de41139e4a1d8c46e80bd9dce02f45ca410d82a620c2084c8010a6a3d0207fc8f913ba19aa07dc10105c6129a07bcfd111f503ce7e7820c81e33f3c47d40ef9dba148a076cfd70439039e2b8826481c70b9413240c98e7a15ca061c5710ae503062b88574817f2dac22b400f801e073205dc255066902e659f87f2803b007420840718b9e01c205ac291023502be192869904322e5a056c6ff135901ee09984a680eb122c2a78161036206a421a83b10e01016e2e980a5002a067442d807b00ea016a028c7f707d21254052805081570d64243873881532dac0ec40a7814e0a4a050c75515b603d407882130622175438d409f9fae0bda02fcb93117a017a049c07506f102462f984ee8117036c2fe40818e3a03dc0e280fd04dd01fe5cd8b4b14862cbc4bd868c80f32294372883301f221cc36d4063827638aa030c8bb0e8e09da02fc03f1721014e555882e803f17541814017802e007c2f18bed1099008e3378080801b2e6c0068b9701da008a025c56b00a5009625a821880473b4c02f830d172e00345cc80231c96388c707807f0186385c71587df1db6114c7738ef1034a151401285c71a76040403280c70a5215542e285210a4611dc7eb8fb71f4e018c79286e500f23d8c0308b97001a176c0258b4b12f61262030cf390aae024c44287cb00c1) (q (ReplayFast.packedGroup 6 0x2e4472587cd0ace375409985f10b8a388c7b18b9706a23e94792803317362e4c1fb8685014a2cbc0018b95092a1a8c3c587890dfa00ac352869f001200541bc870100fa021414b811d056a0d7a019cd4f003a3b4c086402d9c1e18443ef87b900e6038c12787710b022044079801f9f4a2e5c1a8801e804b000c5ca835908460e4a00fcb990a9e000c5ca824903ee03c44088fb702c20e4c0d8801e80132e642a7836310d2081c40340039736000c02f8b93001a2dac069400380122e4c001803f001a2e6c3cb802d115e08940198b6716c2206c3ae8a1f0cba00943a886a50e0e267c1f6403380122e4c001803f001a2392016c48b00060c4c5cc804b00122e4c01f800d17361e5c5a68a4306a234ec0808e0f00ca031c7b18e4b1e722e3c6e1854f034a19bc10d81c90696171401680a9017e069c40d875d071e01d409b86ab1e4a035405d846508da3edc0298381089a1974150812507e63e944c4898704221d9c2c080ed049207dc07888110ee218a40c9812100de146c6a780fd1bae23242fa81f30ebe130c421871b0642026a016c00300122e4c01f800d11c900260ec80031726180400180491f6e34ec0808b93007e383c063852900ca392c2e28255061a388c0048dd701f618443ef85331e4a00341a88f631e7200947d28ed3021d0096052848b06262e640ad8485005a11ec0df800f009e1f4441f8034803f058c26080aa80133b4c0018b99004a0c74007800902b600b2004cb9b004a0c746a7800300923edc5c980a5062634ec080803f1c1e019406385291c961714004860101762d845b3800d165e3c941868e2314860d447b18f391f4a0a9c087809d0fbe370430881a700f607fc6b283f305260cbc3aa801e805b12143804025800601247db8b93173602941898d3b020200fc7078065018e14a472585c50c0202ec0068b2f1e4a0c34711835117323d8c79c8b8f1b8619bc0d386ab039207fc30882930fbe1a7c08781fb1f4a035434140099726000c01f800d17362cbc5218b990626122c052811f0012038407282ff036a019c1cb84b90e6a0fac465829d10b606140fe806c8013000c5c98b990012170c0038b8f005a056c012402d800601247db8b93007e00341a8831317362cbc052811f17320024003873510723ce47928ed31c9634ec0808e0f018e14a42e2830d1c46370c0e486110fbe1b94314806504aa14841088f630ee209a42c08fa5102203cc0cb80f103ed00267258d3b02022e4c001803f1c1e031c29485c500ca09545cd800d1da614840248fb706262cbc052811f1e4a0c347118f631e722e6477387ff0012056c0168b93000600fc5cd800d1196019a016cd4f001e07ac05083e70df2104445282110c5201ec3b8861104d21f7c32588751e821d8c07b40099726000c01f8b9b001a3b4c1898b2f014a047c0048b93000600fc0068b9b1196019a004c0090ef6010a004cd4f1f4a392c69d81011726000c01f8e0f018e14a42e28ee70ffe019412a852100923edc792830d1c463d8c79c8b991b861cd404e88390dca192c06186290ece1dc409c8763017a02c47a0400380122e4c5c888c7173600845298787005a2e645cd8b4d14a62e443c38adb118e0a3c39f82ff0876000c5c781fb12a6153c06c80d50fa61e140dc402d801a22ac59a86d703f61522010cb931722231c5cd8b99004219745cb800d0a8a22ac59a854914a217fc2d540219312261c31e4009801200840048b9102821e8c0014021972602a45cd400980122e445c98b9b004200cc006802d14a621640098b8e805b00cc0068fa700423c940048e4b1a76129c6ea81330be2171408087cd1c462e447b18b9317363ce40168d4f1da614840268b6716c2165c0098fb7171e3704235851b0db61b9408680e31f8e3f243b38abd0076149c1ff86f90226051a026cb9b166a189c4c386ca806700840048b9117262e6c01982ff00262e3a019cb9b165e290c010848700122e445c9808b16ce2d842cb801300662e3c7078747028a1a14323868d00b62d0c05a804c81172e440458e0f0065010e06d86dc8067392c69d84a702021f346ea81330be217141868e230c221f7c29980211e4a00245c88f6317263ce42cb8fb700262e3c6e08587008611ac18e880d1a9e3b4c077880102261b940738f4104d61dc413481350ec60a8c22480990b19004e5cc8013027e009601280cc805b2e6c18e8b8f1726232c35c8487173215144558b350d0a1a8c048878b0f12004c25a84af0d4a0e741ca869f0d2e08cc0198207100e1792010cb99001215145c88adb1ec62e4c5cd800311562cd4342808f1f4e122c05280210ef611ac18e82ab1a9e037c5b38b611da600b47db84ad0ba612a4286850b10b61b3c40984ed03a60fac1a78850805b392c69d84a71baa04cc2f885c51dce1ffc00580bb1e4a3ce401686db0a3a35946b187c3112e1c7c391874f114a11240718629013d00b67738f251e721ee4087864b01c63f1c7e48767029100860018e4b061a3d8c5cc8b8f1b8601d47db802d172200245c982b1004100b66a7801d1da600b2047c0030d0a2e6c59a8b9311562e6400485451722290c1fb808b16ce2d8424580a5011e1d1c0a28061040a1a342ea8b43016a016c303804d052a12b428684a8811f00245c98b9100060fdc769830d1ec6392c5cc8b8f1b8601d47db80211a9e) (ReplayFast.packedGroup 6 0xd7c13f80eb01d2008c3f78018804717bc04681e510b6025c2ea84990c6100861138278803f2e5c00c8037007100760d880cf005d006e00d8b9a801b033c006401b93062dac00d8b2f0c4d006e00c808300362e5c425822e8037094c00cc003001201fa00bc6d300110056237816b0062106a003c5d5169a005a002c0070009004e5b58b92801b06fc022400b8ef61e2c37b4009800a0032003c10717250016002819b173607ec59a8b9300062e6c5a586bd0d820a24346400597262e640028b95000622ac5cd8b4b00fe25ec59a878f03762e5c1ad8b6116ce294452985450be6176c25485391722001c547802309f2143428384c5004213bc103819d118619ac06884e90c82029c0384007803a34ec0018b9b00fe2e5c5cc897b003e2d2c59a835b0bb637540058101094e06ec5298005172a009401087f51c96171405d8b91115615142f984ef11861a8c6a78e231da63c947db878f0a7216845b38b611f4e1a142108f63121611ac00d81290ece001c001801906e6286c20940078b0203b412481f701e220443b88009000e122c1b581b103ae1c040098337041e1312003ce231c9637540028ee71b820054003401d800a3b9c0018b9b00fe2e5c5cc897b003e2d2c59a835b0bb62e440128ed31c9634ec08084a70376294c5ca80210fea17143ff8dd5001602ec2a285f30d46353c7928fb70b423e9c342842111563d8c5c78dc306d606c428d801d00f2192c09480470ece00243b8881107b203b412484350e0207dc08c881b01e20bac50f84e50f8d009600f81d88047007c23380031732206c1ef82c7172e15141a084ad095213e4262401b9dce17143ff8b9517222b6c0018d3b114a009c07c87c30036353c2688142803f007c45e8b9a803f2e445c9800317322e6c1b480ae80330bac312810b03be287450d874e80272e642a28003015a09ec0858471107e091c23d400580062e6c5a58b99172622ac0028b9b1726000c5a58b99015201745cb8155003e2e440098b93173602a400f8b9100062d2c02e8b9717320c940434013839e06dc25b8594800b008c03f81bb10322e5c1b68a5314a218042cb85a10a8a004c0cf85cf0a722e445c788b709de00145c78685166a000c4bd8741099e0814020814b137602b2002c19d014a2e64001897b033e2e5c3428b35115612540028b99172e1514001825d04b608d426b83370cbe11ec41f4005800a2e642a2800312f612540c784130de611c441f8207045a03641c48419003209b2002c19d000600143f0862501ba195c18d84190dbd00165cc8545092a000c13e818704f611c441f8005015a08b406c84a3083200641cf401f9156007c241819b1009008e0018b9b16962e644bd8b35172622ac346836d0c02067c5c8832c802b2e3c5c88b930ef6392c00a86a31a9d007e2d78b92802b388c00a881c8037129c6ea8b910a3a018c33284cc802b1a9c6ea8b91171e370423588ad09990026413881704d5001e32580f480072e6c00480031726053405488e50019000e0018b951732006c00a8007172500560018b95003612545cc83a506a62e3c2b68171012a015418980150279006e0048b9b172602a40a6800d11ca2e4c5c88b9b0036007c457861c803f002400187a31729006e004801b029a2e6c0068b930152034a00dcdd51a76370c28d8b8f1e72002417780031dd22e541dc8e4b0266129c0a68e0f0a76159c1a585c51c46184418687df117e03240068351172214247db8f63100a006c0118fa50ece1604076801f0ee218a4388808110f5008e0048003172a201406c801b00b2119c5cc81550b6a16e4226802906f217bc15281028013000c5ca80090c022e4a00ac0a5062619bc1bc866702f6008a004cb9b1722002400a8b4d1726231c012802b0006004c5ca402b971e22bc40987fd03f61b0435e865d0512003459a868c804b2e6c5a682391032003200acb911736009400a8b93115e187200ac0031dd22e541dc8d3b094e04040048b99004a392c3e685670b66353c6ea81330be217147b18b9108d6388c7928f39002a165c6e08fb70a363b4c36d87ff0c961ee406088751e8209443b88269026a1d8c1518f4d1e9e10fc2c689dd022e1d2a012cb93173600ac012800d14862cbc1d7402b80062e545c78013001100965c7800917222e6c45e80158006004c5ca4009973600245cb8b2f14862e4c1d7400997362e5c5978a4317223c947b180091726392c23e88c70a922d845b387971312261c0fd85370bea1adc5c788ab114e383c00a8003172a12540528b990a9e00947db8b9706a23e9477483b91a76129c6ea81330a76159c79c82110ece1604076834b0b8a007c3b88629114a3b4c3ff401597223d347a7839b0f7a0ea44f189dd15a6207a004cf63172e0d447d28d3b1baa04cc2538b911e4a000c5ca83b91dd23ce40808e230be2392c3e685c50ace0c3400480151c1e18443ef87b901c61d9c769864b10ea3d041288771050a03b400f82491b8207dc28d80f101960e2a00acb9b17260bfc5cc8003172a16cc0528b2f14861254342814500c21a3402d85d50c0e00540ce8299046a024a004c30d00063ba45ca83b91a76129c0808b911c961f342b38dd5026617c42e28e231ec62e5c1a88fa51e4a3ce45cc8b8f1b86014428d8fb7005a2e640018b95171e01447db8dc31dd20ee469d84a70202))) (q (ReplayFast.packedGroup 3 0x3c03b816d000e15140008011001a00540c240018a8a11bc0ad808303d60e1c2268000801f003c06280a5025e035a009cb9b002623945cd8013172e2d3400c83e907ca17843e4854504e5006623785e8802f1b145c9400b9726002c5cd8b6b1306189a005c48b003203145cd837f014a2cbc5cb8983166a005c0418023003a015c00c8b9b165e2e5c59a816f0106005c178837f0036007c1af827f011206140b782f10a8e2e44425803d001617bc01081e4803b0074425816f05e20de4035834502ca04c4146812c80472e5c00c816f0106005c1788547014a122c0628b9b16d6006c5c8819d11961b540348127030a) (q (ReplayFast.packedGroup 1 0xc5cc80008007000c03f800880032e6c002801317262dac0058b8f002e17ec041898301a6189c5cb837f02b600041b685db172d00061cb85150412) (ReplayFast.packedGroup 0 0xc5c987991732002c0008b91171e1dec0fa830a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480002010000004000020000000040400000880240004a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480002010000004000020000000040400000880240004a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480002010000004000020000000040400000880240004a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 58, 74, 77, 87, 91, 114, 122, 157, 178, 204, 213, 231, 234] 0x480002010000004000020000000040400000880240004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
