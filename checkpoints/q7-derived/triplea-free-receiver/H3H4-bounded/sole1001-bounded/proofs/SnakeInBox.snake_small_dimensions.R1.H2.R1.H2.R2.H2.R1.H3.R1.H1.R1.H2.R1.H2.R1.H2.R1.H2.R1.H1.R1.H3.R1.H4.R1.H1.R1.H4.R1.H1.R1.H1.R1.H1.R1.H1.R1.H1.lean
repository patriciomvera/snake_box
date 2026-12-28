import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x14267d284)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b853) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3c871) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde1a433863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1a23346288d)) (.fork (leaf 0x1f22043c875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2364688a1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x120890))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1c230450899) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xde1b435863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc788e1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14be9028a)) (leaf 0x16e2d459893)) (.fork (leaf 0x108159) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x12621441803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc34851) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1776e72a2)) (leaf 0x1f22e454899)) (.fork (leaf 0xd219c24829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15229c52829) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15eeb6294)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c619c32863) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1922a444809) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc33837) (leaf 0x122894))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15229451885) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1b22e44c895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x42004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x144858)) (leaf 0x1822c454891)) (.fork (leaf 0xf21642b849) (leaf 0x5209404805))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f236464859)) (.fork (leaf 0x2022043c841) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x16fed85ae)) (leaf 0x1822e45a899)) (.fork (leaf 0xee19c31827) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2a453887) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x157ea854e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce39471863)) (.fork (leaf 0x15224444885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2344648c7)) (.fork (leaf 0x105175) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2b3)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49887) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe2043f87b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762b45582b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x18a25444885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1101f7)) (.fork (leaf 0x1c23045089f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x154878)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21c434829) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a452829) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x105133) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15a2744888d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43b875) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2a452885) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1141bf)) (.fork (leaf 0x1da1c43684d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc3)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x144e82286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee15c29847) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23846c899)) (.fork (leaf 0x1021f43c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1822e450841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x16ced229c)) (leaf 0x1722dc54899)) (.fork (leaf 0xee1bc33863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748e5)) (.fork (leaf 0x340580a012223044010) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021e434859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51887) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x156ea6290)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x12e23c43883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1d432835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23645c879)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x115195) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47c8e1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 47 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762d459833)) (.fork (leaf 0xf61742d853) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12a22442883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1aa32462885)) (.fork (leaf 0x1e22043886d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a432849) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2744a893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15229c44829) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc296)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1c619c31823) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a23445885) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1c43684d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x14968b288)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a819) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f636c698cb)) (.fork (leaf 0x14621c42883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21a433849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a626c49883) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x14a864)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1be1fc2f81f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15222442809) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xce595242))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2bb)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e478881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15369f28e)) (leaf 0x1171b3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x116a2b)) (.fork (leaf 0x3105209411822042804) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1aa31442845)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1558fa)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21c434829) (leaf 0x119802))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744a885) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1d22c454829) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14d8ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2344280d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc34859) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161fb)) (.fork (leaf 0x16a2b452885) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xda1942682d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10d1ef)) (.fork (leaf 0x1762744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73)) (.fork (leaf 0x17e2c45788f) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x143856)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee17c2b853) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc38841) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822e4588a1)) (.fork (leaf 0x1de1c43786b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x17626c4981b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c31847) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a81d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x400708de1b034050060)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae32463887)) (.fork (leaf 0xf21d42a835) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c230450821) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d43685d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14ce9228a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21b434851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe21a432849) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x16a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e2384688cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c4548a7) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x14b8e6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1c619431823) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1dc33857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x54028)) (.fork (leaf 0x1da2c4568a5) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x148689288)) (leaf 0x1e22c454891)) (.fork (leaf 0xf21642b819) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106181) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1c43784f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d95b0)) (leaf 0x1722d454899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e2a453827) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x15aeae55a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1be1fc2f857) (leaf 0xa213424845))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c51863)) (.fork (leaf 0x19226444885) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232462889)) (.fork (leaf 0x10a175) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c62cc558a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2b7)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762ac5188b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 48 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x16e2cc51893)) (.fork (leaf 0xb614c2581b) (leaf 0x420740c815))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x14a25446885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc6585308))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x181efc2a8)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2644a885) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43d875) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1d22c454889) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x165ec4298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b432863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a27446885) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43b875) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1fb)) (.fork (leaf 0x16a2a452825) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xfa1b43284d) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1f23646b859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba15429815) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0xee15c29817) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f438841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1822c450841)) (.fork (leaf 0x1de1c437867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14f8ee)) (leaf 0x1f22e45b899)) (.fork (leaf 0xde19c31827) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1f22043c859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10915d) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15222443885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xea1942a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c629451883) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x158900)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3182b) (leaf 0x11a884))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10d1d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f47c881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14fe9828c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xbe16c2984b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x12a23444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x19231442845)) (.fork (leaf 0x1e220438869) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d85d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x14c868)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda1a432863) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0xee19c2b837) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1da1f43886d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x60040)) (.fork (leaf 0x1da2c45682d) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14585a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b216424819) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x151872)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xf21a433849) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1622a4538a5) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x15deb4294)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x10aa13) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a448889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1e43b837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2bf)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x10c151) (leaf 0x2023c4708c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x16a2cc52895)) (.fork (leaf 0xba16c2681d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3105209411021441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1111c5)) (.fork (leaf 0xfa1e43a865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434829) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e238468851)) (.fork (leaf 0x1fa2043e875) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d22a444829) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xca18c22825) (leaf 0x19231444885))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1da3346588d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b452825) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1822fc588a1)) (.fork (leaf 0x1da1f43682d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x13a26c4581b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x7f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x142e7e284)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c29817) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c841) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xee1a433863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e23c4580f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d434859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d452825) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0xba1542681d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc958b240))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1c230450891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x188f0a612)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf61b435863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc788c1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14c69128a)) (leaf 0x16e2d459833)) (.fork (leaf 0x10c159) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x14621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0x1021c436869) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x13225449885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622a453889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x14b866)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13623c4688b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0599244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1722644a819) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1448d8)) (leaf 0x1e2304588a9)) (.fork (leaf 0xb215c24819) (leaf 0x9211404805))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1422744a81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1706d929e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15226444885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d2344648c5)) (.fork (leaf 0x108175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b5)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd618c2582b) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e25c49817) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214424811) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc558a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12a22442805) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x112a23)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1816fb2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e438869) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a885) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22a452829) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x108133) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1d63346584b)) (.fork (leaf 0xf21dc3a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4988b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x64048)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x145683286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xae14c23817) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023045c841)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14f86e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xde19c31847) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1f22043c869) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15229c51827) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14e23c43883) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c43847)) (.fork (leaf 0xfa1d42a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x158880)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3a43c86d0d61a834c61092)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14f69728c)) (leaf 0x16a2cc51893)) (.fork (leaf 0xba16c2981b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18a25442883) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c434851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432829) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1a233464891)) (.fork (leaf 0x1021f43d875) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1d22a453829) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2a452885) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfa1c43682d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x128820))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1622b44682d) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x149e8c288)) (leaf 0x1101b1)) (.fork (leaf 0xf216424819) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x12622c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x173ee02a0)) (leaf 0x1822e454899)) (.fork (leaf 0xe21a433829) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a8e4)) (leaf 0x17e2dc59837)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x19222442809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1e43b857) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2bd)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe2043f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x104151) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x153ea028e)) (leaf 0x1722d459835)) (.fork (leaf 0xfa1742d84d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c23045089d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf21a424829) (leaf 0x119882))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e238468891)) (.fork (leaf 0x1021f43a85d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1d22e454829) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea19431825) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b446885) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1da334658c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1b42682d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1131ef)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e879) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1438d6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xbe15c29817) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236464859)) (.fork (leaf 0x2022043f871) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e458841)) (.fork (leaf 0xfe1c437867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16c6d129c)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219c31827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a22444788d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1a23344684d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1566a5290)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfa1742681d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x400708de1b834050060)) (.fork (leaf 0x14e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c629c528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1578fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 47 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d69328a)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2984b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x11a22442883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c436851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a432829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x13a25449885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1616bb296)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a23445885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1131ed)) (.fork (leaf 0x1722844c819) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5a034)) (.fork (leaf 0x1622b45282d) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x148e8a288)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xb215424819) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x12621c42883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1c43782f) (leaf 0xc057923a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2544681d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1508f0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21c434867) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x15b6af55c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x1922a444885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0x10c175) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac51883) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2b9)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1c43686b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e25c43817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 48 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x152e9e28e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xf616c2981b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1151df)) (.fork (leaf 0x18a2944a885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d21c434849) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c234464891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1622a444829) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda19431825) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a27446885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668cb)) (.fork (leaf 0x1f22043c877) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424845) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xfa1b43282d) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x13a26c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x70060)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 46 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x146685286)) (leaf 0x1e2304588ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3205404805))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f236464899)) (.fork (leaf 0x1021e438841) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x20230458841)) (.fork (leaf 0xfe1c43784f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x16fed829e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xee19c31847) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f21e434859) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1922a444887) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x121812))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x18ff182b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f4788e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15069928c)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6785f)) (.fork (leaf 0x18a23444885) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c22844f89d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf21c434849) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c8e8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea1a432863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a24446885) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346584b)) (.fork (leaf 0x106a0b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15a2a452825) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101bf)) (.fork (leaf 0xe21b42682d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x17627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x43)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1458da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc36851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x176ee62a2)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21a433829) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15e6b5294)) (leaf 0x16e2cc53837)) (.fork (leaf 0x10c15f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1922a44c889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc33857) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x63e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(finish h)⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xfa1742d81d) (leaf 0x14226410819))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c688a1)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x120810))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1c22844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da344668c5)) (.fork (leaf 0x1021e43a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47687d)) (.fork (leaf 0x15a29442825) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe692813f9a3a04fe68f813f827e0c4e3888be2831f006c0c7c2e3031f0a940c7c2fb031f0c240c7c2ef031f0c0c0c7c01d031f063c189c2e1062735b4189ccfd0627361c189cd1306273684189cd270627360c189cd39062735a4189cd491ab1006e00d83138606356a00dc01b06270bbc6a5401b8612006e00d8d3a86130bec184c3091a550bee17d8313854a345217dc2e305f70bec68142e385360b8e1718ce68537337c14dc29b19c10b861708d8e80230044189c30306270bbc189c01b06270c24189c2a506270bec189cda306273694189cd8f06270074189cd870627063c189cd6d0627356c189cd4b062734ec189cd2b06273454189cd0105c333cc170cc1f19e9063e6c7818f9abe063e61b8d60803b363c00ecd75003b30ec6bb4011803a0046184801180360046181801185de0046152801185c600466c580119b1a00466ba80119aee00460c780119a2a004669580119a7600466a580119ab600466b680119ade00466af80119ab200466a480119a72004669380119a26004600882e199ce0b8667e82e181be33ca008ccdf00230044670418f85f6063e171818f9a02063e681818f99ea063e673818f831e338200ec2e1003b0c0c00ec2ef003b006c00ec309003b0a9400ec2fb003b0b8c00ec2df003b35c400ecd73003b357c00ecd5b003b352c00ecd3b003b34a400ecd2b003b347400ecd15003b340400ecd03003b33cc00ecce9003b0074189cccb19a10c2615283098612345a152cd0b054b0a9468642e186060b861708d5c8607353c181c0031aa10b8617782e185c23532177cd3f05df0aac6a042e180360b861708d3c80370c7400dc309003734b400dcd2f0037347400dcd170037342c00dc01b1a190b8617082ef863a34c2170c2ef05c30b8468d42ef86060bbe1778d0886070c4c181c30319e10c4e19c83138626337219cd0dd0673436c664431d85c20c761848d1885c30bbc170c2e11a0d0bbe18182ef85de33ba181c31306070c0c66d4313a1b60c4e86c8cc686130b84184c2fb1a090b8617782e185c233b2177c30305df0bbc66c4303a1b20c0e86b8cc485f70b8417dc2e319d50b8617782e185c2335a177d0d705df435466142e385c20b8e16f8cd485c34354170d0d319810b7e86982dfa1a232fa16ed0a105bb2fe484e400b80163d7a16cc00b1eb90b4e0058f5a85a3002c7ac42cf9eae002e5f78f5280130024005cc6b00150b3600482cd98d2002a003c009000f319c0054005800a001e6318006858f0014163cc61000d0b0600282c198be001a15ac009056b31140054003800a000e619800680030004001cc2f00050ace00082b3985a000a158c001056330ac00142ab80020aae6148002854b0004152cc2300050a6e000829b9836000a146cbfb051b2fc4604428b97f20a2e5f78c06850b2fc4142cbfb18090a0e5f7828397f2300a13fcab7001509ee55a800a84f32abc0054277955a002a13acaab00150996554800a84ab29d4005425394e6002a128ca710015093e537800a849b29ac005424b94d2002a124ca61001508de52e800a846b002c11aca59001108c6005823194a20022117ca1d000d08b650d8006845728640034221942e001a10bca15000d07fe509800683fb279c00341fb93c6001a0fcc9e1000d07d64ef800683e7277400341f193b6001a0f6c9d9000d078e4ea800683c3273c00341df800e077e4e4800483bb001c0eec9c70009076e00381db938a00120ecc00703b3270400241d7800e075e4df800483ab265c00141bd8ff6000a0ddc7f9000506e63ac800a836f1d5c00541b58ea6002a0d9c751001506c63a7800a835f1d3400541ad8e96002a0d5c749001506a63a3800a834f1cb400141a58e52000a0d1c69d000d068634d8006833f1a64003419d8d2a001a0cdc693000d06663488006832f1a3c00341958d1a001a0c9c68b000d064600181918d0600020c7c645000506362698008831713440044189899a00220c3c4cb0011061626480088307131c0044181898600220bfc4c1001105ae249800882d312440044167891a00220b2c48b0011058e244800882c3121c004415f890600220a4c4810011051e23c8008827b11d4004413588e20022099c46f001104c62368008825f0024097c46b001504b6004812d88ce002a08fc009023f119400540fd801203f6231800a81e710dc00240ed886a0012073c43100090386215800481b710a400240d9884a0012067c40d0009032e20580048193101c00240c1880a001205fc403000902ee2008004816f0ffc002409b87fa001204cc3f70009025e1f98004812b0fbc002409387da0012048c3eb0009023e002808f87d2001a046c005011b0f9c0034089800a02261f28006810f0014043c3e3000d0216002808587c2001a041c00501070f7c0034081877a0002036c3bb0001018e1db800080c3094c000405f84a2000202ec24f0001016e126800080b3092c00040578492000202ac1910011014e0c6800880a3062c004404f83120022024c1870011010e0b48000807b059c000403b8132001201cc097000900d604a80048067024c0024031811a0012017c089000100b6043800080570214000402781020002010c05d0001006e02c80008033015c000401780aa000200ac0530001004e01a8000802300cc000400f805e0002006c02d0001) (ReplayFast.packedGroup 6 0x6a60d4846188b611861048461897a118625d846196ae11865f9846183e211864fe828488bb113c22ecbfd08bb2ecc22ecbe908bb2c7422ecbad08bb1174230cbf508c31184231c28d08c710d4231c20908c712f4231c4bb08c72d5c231cbf308c7280c5fb446195d6118657884618962117e29b845f98ba14c222ecbb308bb2fa422ecb1d08bb117422fc87708bf207c22fc28d08bf2bac22fcaf108bf12c422fc53708bf2b7c22fc4eb171511765f4845d963a1176129845d851a117621a845d8962082222dc19310a507e60fc845183260a12227cbfd089f2ecc227cbe9089f2c74227cb59089f2eb4227cae9089f0994227caef089f12c4227c537089f13ac5c5444d97d2113643b844d90e21136410844b83f20a1221bcbfd086f2ecc21bcbe9086f2c7421bcb51086f2d4c21bc43717c911265108284886f329c21bcbf3086f012c21bcca7086f2fcc21bc4bf040110d65f48435903e10d63cc887688672ff4219cbb308672fa4219cb1d08670c8c219c60f08672d44219cb530867329c219cbf308672fdc219cbfd08672ecc219cbe908672c74219ca0b08672824219c9f9086727b4219c433086b2eac21aca21086b0a1421ac821086b21d421ac6d3086b040c21ac04b17c910ce5f4843396b610ce1428433904210ce43a84338da610ce081843380962f92218c28508632884218cb5b175510be449842f910210be5f6842f85e22fa2216c2f1085b0c3c1b8442b89d614ba214c64117c1109e5fb842794422922212c9b917ed108e5938423963e108e5f484238ad62ff2208c9a717e9103e0558288881b1dec206c7630519102e01f840b81620402204ca4517ed101e39d840797c6101e03b840781520542202c599080b2db45fe44038486100610a8401843a0a2a1ffcbfd07ff2d641ffcbb907ff2eb41ffc26517110ff65f583fd96ca0ff638388c287f7282c1fdca0907f7280c1fdc10107f3012c5f943f780fa2fd21fac5f517f908663ec821984320fd614683f5859a0a2a1f9c5f317f90fc65f683f182ee24421f7c91117d90fb65a883ed995e2d3a1c6c38d17e50fae1998bec87d3433c86f431d863a3f7a1f3c31d1fb90f9618e8fda87c70c747ec418f831e3a521f0c18f1d250f7e0c78e9087a7063c74743cd831e3a321e5c18f1d1500460088e20827304e470643c78272382a1e2c1391c110ef609c8e06877704e470243098612379a1dcc3091bc90ede1848de2876b0c246f043b38612377a00dc01b1ba90ebe00d8dd285f70bec6db43a385f636d2171c2e31b010e761718d7e816b02d46b2439b816a358a181c3031aa90e5e1818d5285df0bbc6a2439585de350a09fc13f1a6901fe03f8d22872301fc69042a5854a34421c0c2a51a1d0a6e14d8ce486fb0a6c67142df85be334a1bdc2df19a10de68688cbc86eb2fec5b8435397de0d4a1a8cbef06a109be5fc826e86e7290c5fb429385262f9a1b8c91917d900a60148be084db2fac136c59704db0854136c26d05d50dbe15e8be886db26d45fb436b84162f921b4cbf90a9d0d9e069836781560d9e20a810686cb2fcc1b2c9af06cb26f41b2cbf506c30cf41c1435f96ba2e121aecacf06bb2b4411d434b8a0a0d2e286828a863b3f4c18ec0011fa9063e743818f85663a2200dc2fb003736ec00dc01b031d0bee17182fb85f60c7200dc2fb0037006c6c442e3816a0b8e1718d6685f70b8c17dc2fb1ad502d66af80b59ac202be05780b597c602d635e80b5816a2f8218ecd85063b366c18ecd9d063b00746bf42e385c60c761818d5685c70b8c18ec2ef1a8d0b8e09f82e385c634da09fc07f027f04fc692407f9a3a01fe68f807b80fe01ee5f1807b8cf201ee03d8be0802304e4008c0111c1d04e67008139856a380a008c0110273006c09cc2fb027337f409ccdeb02730d0409cc139063b367c18ecd87063b362418ecd75063b35a418ec0dd1abd04e61848139802204e609f813985c604e6177813985f604e618181399bfa04e61a081399bfe04e66f38139867204e66e981399b7204e609c831d9a4a0c7669b831d863a0d2e6a3834b9aae35aa1a0cded068337ac1a0cc3f1b1d0ce66f683399bd60ce66e083399886370a18ec13f063b0b8c18ec2ef063b0c0c18ecded063b37ac18ecdb9063b36ec18ecda7063b36a418ecd9b063b361418ec139063b349418ecd37063b351c18ecd57063b359c18ecd5f063b358418ec137063b1c345f141399b5204e66d381399bda04e66f581399a3a04e668f813982720c763878be280230c24008c0111bd10c266ed830985623772008c01106130bec184c01b0613375c184cdd906133704184cdc306130c2418ecd69063b362418ec18f063b36e4189cda7062731046d4418f831e367a184cdc306133704184cd5f061330e46b0401b85f6006e00d8d6e85f70bec184c3031ab10bee17d830985de352217dc2e305f70c2469c4011827e0042171c13f05c70bec693413f827e0b8e1528d12827f0b8c09fc29b027f0b7c09fccfd027f33fc09fccf3027f33d409fcce5027f334409fcccb027f30546664011802204fe17d813f861204fe00d813f860604fe177813f9b7e04fe0c7813f9b3e04fe6de813f9b5204fe6d3813f9a4e04fe69c813f9a9204fe6ac813f9ade04fe6c4813f9ad204fe6b5813f9abe04fe6b0813f9aae04fe6a3813f9a6e)) (q (ReplayFast.packedGroup 6 0x2824318c42316a117860e685e183820a2a059c5e101670404059cc31016518be12b862f84d62142315cbe70c57095c1484629861e18a64698bea86331d045fb4307860e0c6618c862997da189e46d8be882a301f40a8462597fa189645986258f9e18964518625975a189658c828c8143030c050c0a10215188e5dd862396362d522a9cbc716a90da65e88369959e2e021acc12906b304ac141435197ee0d46523835183c6290a04ccbf301332f8404cc92d013302641a8c35106b30da41acc3590aa714742a943a797ea0e9e1d3862380320ec20e3c1c70c47072c5ff462191a2245a30ac2e917d50af65f482bd85760af615e8615819a18560e38bfe82a72f8c0a9c1530c2b30d40aa461397c2184e321861398fa18ea308c03f0c23028408245f597c617d603b81528be72fa42f9c26b05790e264d78389937a05ae1d38bf4804b2f84012c02502d70e240b5c05102d705ac14545ef8e462f8a28dc07b0a3701d428d453f8a7e2fa2059c0b30505168e5af85a38b462ff21d4c3a917e917ae21185eb8aba2d4a0adc15b17c517965f485e58576179641485e584d62faa2f1ca110b59178608185e1981e041a15dc2bb17d1177646c85dd91a217765f485dd97d6177613582ba8bb720742edc8230baf0ba45f545d5901e08ea2e8c4470ba32fdc2e8ca430ba326bc5fa45cf867a0e9a2dbc9f70b6f27ac14245b397c616ce38f85b398fe1c722d8c23b0b6309142d8c0490b63060c14545ad952e2d2a2d5c15117c51666277823a8b2b2fd42cacac10b2b09fc4c94513815a144e04f8282846b1d9c11ac82510a508c611a82318462144e28985958af62ff22c7c2ff0b1f0bc42c7c3010b1f2ff42c7cbeb0b1f2d745d6458b97fa162e5ae858b91a2162e5dc8bac87070e0c5f945898e3e2f8a2bfc60b065515f65218bf685730ae45f4457b95de15ee578828c8af32f8c2bcc4c50af30a142bcc6f50e3d15b64da856d937214ba2b5cbed0ad72f742b2c80f1221157e5fb855f9486157e6568a4a84072f94101c4b10405155e4018557901a30022aacbe10aab19dc2aac9230c710cc617b83308aa30f24297454f89d6153e306852e8a8f0c1c2a3c2f70a8f131c29fc81d17d514ee1018be48a73132c29b44b997ca12e625c82028a532f245a5452789d608ea292ca11083b10745f942b7856e2fa2248c49117c9008e5f080239832008e0118be08a372f8c28dc73b0e3113f627e900a8a3313f4806450d89fa403a27ac4f520d514165f185058dfe1c7227ed00509fb0b1c80344f5a0c613d6166906488db1f3c23644f185fe13c65f484f185fe13c617b84f1860e13c65f584f1903a21d2241c48320451386241902489bf120c81344d5a1161356289908c89a72f2c5a544d18a5e134629984d18266132a267c28917cd13365f684cd8c220cca23fc00708fd132e28384cb89fe0a2a264c8d11231131e4618bea898b1aa4262c6bf05090afe15f8be8890b2234242c899090b2fa4242c48517cd130e5f384c38a820a221c5c9bd071726d41c5c38b17e513065fe84c18bde130623d84c18a0e0a2a138c56f04e108161028be482571c04095c12b17d512fe5f684bf8e66244225ecbed097b1cec25ecbdb12210e261c48bf289672fdc259c73b09672f6c254c9a7148511be306846f95ba11be302846f97fa11be5ae846e870f0e1c5f9449d882e127620982828927232c48c4491953608121f6c3ed09232d2c248c24d09232a24146448f8bfa2ff2246c8d91231122e5fe848b8136122e05d85f289132f2c5a5426f97d609be5f4826f906609ba11ec21d047b137c11e4487848a121e16a8292890b095c1494483a03a120e002901e886f2f8c21bc745086f1d0421bc107086f10dc0ab42198fae0862240c2ff066d11f60bf847d8312090a0c0c18108fb062c121447b8bde11ee0c285f288f32f8423cc0b1003d11de56e8b8088eb28ac142447397ca11ce0e0836a88e32eac5fe446f979a2e12236c7cd051911ae057846b8d6611ae357846982a2119e03a8be088cb2d3c232ccb5169510be40e884e84932ef4124ca0916a106a617b81a985e206a617c81a9885e06a612481a888c32f94100445d82ce0a2a227c9fd089f27c4142443193da10c221bc0c9086f0364141424997ee09265fe8249976609265f48249963a092621b824996a209265a9824993da092621882498492113a22dcbe508b712ec219443797ee10de5fe8437976610de5f48437963a10de21b845b96ae116e549845b951e116e5f9845b97ca116e025845b97ca0802227cbe9089f2084227c45b10e910de501843797e610de257843797ca10ce0258200835310bc0d4c2f903530bc40d4c2f7035310cc0d4c437035306a45f2443197fa10c65d9843193f210c2127cadf049f13c45fa41a9896206a622781a997fa06a622e81a996b606a60d4824f851a093e5d9824f97d2093e58e824f88c2093e410824f849e1196232846796ae119e4fc8bf688cb2a0c232cbf308cb012c100424f97fa093e5d9824f97d2093e58e824f850a093e232824f96ae093e125824f849e119e2268ba688cb2ff4232cbe908cb07c4232c1e308cb21c4232c253174d118e0c18463831214da230cbfd08c32fa4230cb1d08c321dc230c79b041106a65fe81a9976606a65f481a9963a06a640f81a9886a06a643b81a990ea) (q (ReplayFast.packedGroup 6 0x1c7a10cc22304311eae12e87ab90662fa23d4cbf70f530b7c52147a797da1e9e5ed87a597da1e9639d89168f47262c5fa47a181621e860208100880b168c202c40517d51e7e5e48b808f3b030c3cec0d305051e5e16089d286c32fcc1b0c41b06c30f241b0c04106c11e56178879585fe1e565f5879596ba2ff2129caf504a72bcc60041b184a606c20e2c1c517c9159e5f285678962080224acbc917010b361668495893612562b3849485370a6c67d4793853633e23c8ce971d311e3e74b8e9a8f1b3a5c74e478b9de63bda3c4cef31df11e1e78d8f1e8f0b3c6c79046cf8d9e3cba3c1c6cf1e611b363668ffe8f0340a4816477f9d2e3a7a3bece971d411dde7798efa8eeb3bcc77e47739de63bfa3b8cf1b1e451dbe78d8f248edb3c6c793476b8d9e3cca3b4c6cf1e691d8636690008ebf1b34801475da05240ba3add02920611b2e36590608d8f1b1c83a46c58d8a41fa3acce971d451d5e3678f368d6b1ad485e401b8036387a3aad0a3214d1a8e35190ae8023004471c4753901e14ba3a8c49f0ea3073410443f795aa0fda3a7cbe70e9f1be43a7c8470e9b1b04142474b8a5e1d2e29b874b87861d2e0308bfe8177033c05dc0bb020d1d2610d874980ce09123a3ca090e8f22345a8473f80f61cfe03e873f80ea1cfe5fa873f97c21cfe491898a8e6f2b4439bcacd0e6f0fdc11d472d8c3a1cb630c8c008e57012c395c04d12b11ca603e872989f608ea105cbe50417038c10542a797d60a9e06982a7854e0ba631982e88e4f2f94393c10b04170a74105472397c61c8e21f87238246055a388c0af0e231ae4388c1010e1f00fc5f046d197ee1b465db86d083c72ff40f1c1e30e1f07b45d5470d8f021c363b3828c8dfb281c5fb46fb8152040237ccbe70df3213c37cc199108d1bce0d48bea8de305d4378c7790de32f84378cbe50de30114378c0a902010a265f38289815e0a22377c07b0ddf01f438c46eb85fe2ff2374cbf70dd3291c372c7190dcb1c74372c22109891b8e5f282008dc32f94370c4b50dc3012c10046df85e20cca36bcacd17190be617882f985f21b5e5fe86d797d21b5e58e8baa836306c414646d58dfe131a368ca21148d18a65fe86298b2e2faa2efc4230bbf177c5d7454f82ea0ebe0558100872726bc1c9cbf5072701dc1c4c9af07130e241c9c33d17e90e3e37a838f8dfe0a121bdc81d10a50c06180837b91d62fa21a0cbb717090ce61c7833987262ffa0acc0db02b303cc0ac430981b20c26073815882f305e4184c73f17c50b864248be685bf1cec16fc73f06550a964d982a5935e153a09cca9b027308045f2407f97c601fe314807f82ae01fe0938282803b00746cb40118022006e09c801b85be006e171801b816a006e181801b85de006e09f801b80fe006e152801b8536006e67c801b99e6006e00d82e19bf20b866f582e1873a0b860718d7485bf0b7c170c2fb05c3006c170cdf905c30d046cb42df80360b7e6fd82df87720b7e6fc82df8672373a00ec2df003b0074170c39d1b310b7e17082df85360b7e67c82df854a0b7e03f82df827e0b7e17782df86060b7e05a82df803a35ea14dc29b05bf0b7c184c379061332ec184ccb906130dec184cccb06133034666401b8612006e00d83af87460ebe6d483af9b4e0ebe1d786d19b821b466208dc28d9f1b3c368cbeb0da31b4436acbed0dab3cac36ac2f91e511b3e36786d597fa1b5679586d591ce3ca2368cf2b0da3189c79446cf9e561b3e1838f288d9b3fe4366c2c11ff51b2e82c86cb800e416a363d06f0d8f12dc83646c5a0ee1b1600490788d6b42dc35ad0b90d6b1ad435ecb6717d51ad685c86b58b4642da351d0a90d47108c855469f85161a7e265869f893614c234ec28917cd1a6e26583f483a3108c0e8cb1d07e507260e881c983922ffa34ccf610d3324947b146979eea1a5e7bb869792961a5e4a08c008d2b082c34ac2010d2b129c2f04693807e0802348c0c70d2303345ff468f964a2d42052cb1d16a1023e04780a5811a029604380a48d1b21d45f4432f865e2fb2345c8230d1709ac5f4467fa18e4322175c2eb17d5070e055867e837f070c0dfc1bf17fd0d8e1b18bfe8d1317841044637909a18de31b884e8d0f2134343c84f0d0f02bc343cc8308d11a160e2868583a60a2a27bc4f705151a0e5f3868385121a0e14986838a961a0e12d82828d0313ac12146738ce62ff20a4c5330293052429744b7896e1a065508bf28cff012c08046398c722f8233cc2f70cf30bc433cc2f90cf32ff433ccbe90ce72c74334466f884619a21c6c385071b304c1c6466d854a01fa32bcbe30caf01d432b4669975a2ff2333c93113a519965f3866584ae0a4a331cf610cc724d47b1466192462f8232fc257052502965f180a58c66029614180a5814a055a328c6510c9d1976365865d8d9a0a1232cc07b0cb301f43274657817216aa329cb1b16a119465fa86519902264a327c98f17e919365d48bfc8c972a84215462997c618a605286298236055a313c6290c4d061629981858a5e06160c2864b82920a2a324c541170d191e4da8a428c8b2fd4322c3ab0c8b30641d8464191a2190646c864197d6190612b8be88c7b1f5c31ec7cd04850a461488be68c77161423240b3816618ee06981028c6b2fdc31ac9a30c6b28b45234633823218ce09182828c63) (ReplayFast.packedGroup 6 0x3ecc3c3478f97ca1e3e121878f900a082232ac5ad17e507265f981c9941e07265f981c99246072654b81c98caa1e3a0dfc1bf03930724145480b9506202e5918b4e84332fac10cc2190fb5202625a852e900f2c645ab47878ee21e1e3b787879fd61e1e7f487878f0e201e3bb8807a0961dd2314c8cb0c53236431447938f262f92107c20f05151fc63f8823a900b0124402c28b100b126c402c1670a6d1e4e2f082088f2301145f0478f935209ea3c6cbe50f1b0dac3c6cc2104111e2e5f2878b80961e2625a87e68efb2fb43bec60d06551d5e2b6870b87aa2fca374cbf50dd326cc3d146df88c61b7e26d82428d9f3d9c7bd439b9ece3e02167c39b059d1b2676287568d0f3b14367437d86fa3aaa1c0c3811d6119b67208e5a8b53390473045199c2e38a2181ce171c5d0bbe1778302827f04fc1c0c3810a3319b428cc3b50b5114363438be2876b0ed428c43bd86a21ba21dac50d05c70ef4171c2e30769138636f8bec85370a6c3be40b589c202d21cec4e107390076270801c8d4713843be413f89c204fa1c0c4e1070119b627086a28b531384336451989c21462286c4e10a190ef627083bc876b13841da42e389c20b8a2d3ca390e1515be51c86c88a3b2ddc5ba43dd96ee2b92190c32107b908a628e822883d714740f541e98ade07a21abc5a906ad0bee5b98af883cf169c0f3401d803a0bea3bec01d1b610e761ce877c816b02d46d6477d816a36ca171c0b505c51ad635a90c085bb424c16e4483890642223bac77521110f861f0877c8f0f0f8481f431d9f760c723b9cfbb0ee51e167dc87728f073e347d147819f163e8a3b4cf8d1f49002e0058f70879b1da41e6476d8ed21db23b0c7610ed91b3675e8ed489fb3aec76a418f9cda063a1dcce6d0d9900460088e5087470e8c1dc42fb85f613f23bfc3a309f902d605a8d9287bf4314864437999960de21e9c3df07a51df61ef90408eef0f7c81d43d387a640f205ac0b51af5007605a801c8d6b42d435a42dda1360b72241d05109051dd6827848287c33fbc1f0431d9fa20c723b9cfcf06390f9e7e683e68ee33f2c1f343e59f920f923b7cfc707c90f8e7e183e280173d3c00542d99e960b62169cf4705a50b467a182d0859f3cfc16743cd9e320f323b6cf1707990f2e78a83ca8ed73c4c1e543bb9e1e0eea1d9cf0b07650e6e783839a8ed33bc43b947619dde1dca3afceed0ee91d7677587748eb73ba43bb47599dce1dda3abcee50f111d5677187888d9f3b7c3c5413f827e3ab20c7ce83031d1b36742818e872f3a041cb46cb9cfe0e5a1cace7d07291b1e73d8394872339e41c846c59cee0e421c0c6c507010df67398380827f04fc1be46c59cea04fe09f8e588d47397409fc13f1c7d19b6721813f827e389a28cce2b027f04fc70a450d827e38621e3cdf7078d0f166fa83c4877b14341de43039be20ef209fc13f0605143609f8df2877337441dc44fd9b9e0ee21dbcdcd076d13d66e583b6876b13d41da42ef9b8e0ed209fc2ef027d13d66e482ef85de36aa171c2ef1b5d0076171801c873b0e7400e42ef9b220bbe1778d7885370a6c33644e18f2619b21f4d0cb07d1137e86683e886f332ec1bc42dd8d460b7616e875489071b14241c6c7090713d4241d0570d950f861f0875a87bf0f7c3ae43d387a61e021f0c3e109bd0f7e1ef84e087a70f4c24143e187c2406a1efc3df20310f4e1e9901687c30f8428643df87be14621e9c3d309f90f867fb875e87bf3fd43b043d39fe61b321e6c76d0ead0f2e3b7876887771dc43b543b38f0a1e0a1cdc7870d9d063e0c78758872f0f843be439587be1dfa1c8c3d30f190e061e6878e86fb1e441bece7107950c0e6f783ba827f37141d940b5827e02d2177c2ef073504fe09f830285df0df41cb413f827e0bba1bec39506fb34cc1bec39106fb33dc1c0437986fa0de61bc8cce8d7b168c35e44378e7610da343c68717cd1ba63748be2854f0a7415346258f9a1892100c20117c913365e984cc8ea31d445f242898d5e0a22388c6af0e210be617b82f88e6f2b3c39b464b952e192a3a2c62117d918ee25b863a8ccf0b0433346378c6e2f9a2eec6270bb915fe2bf8bec8927124c5f6442f885e2f9a1b2c9b506c91b0e05786c2880f1d14203430986122f8a0acc15917c5177e5af85de851f0a3c5f34099828e0262011c023005111ee23d8bfc8873001421c409d800602721dfc001077d0bb61768bea85cf0b9c5f54803918e2faa3ffc91717d90ace15987fe900324545f647fd917e2faa3fdc8c117d50eb61d68bf4870b0e145f947f9974e2ff238fc71f17c508261048be4840f081c5f247e784022f923f0c87117d11f6e4628bea8fab21bc5f447d390f22fa23e5c87717d11f264278be68f8f21345f3471b8e362f8a3e2ca4b17ed1f0e5238bf68f8329345fb47bf94922fda3dec99117e91eee0028a1e85630b1c4f4416d856205b22f8c5f117f90b961728bea8bdb17b45fe45f78bee2ff2155c96317e5022e155808a865b0cb45f64335866a2fb23dcc33317d90cae1958bec8e3b1c745f147198e322f8a390c72117c5190e3218be08c7f18fc5f0415582aa2f8a3dbc84917cd1ed64238be682af055c5f143ab87562fd21d8c3b117e91ece5218bf6803f007c5f047b192c22fca3d7c95f17e509ee4ac8bf2836309ec0d847ad8e76)))) (q (q (ReplayFast.packedGroup 6 0x1c865f58721870a1c8605787218e4221565aa885592a621564ab88558f2e21562148855833e0a12078cbf701e32fb4078c3c101e30cd4078c85501e305d4078c17101e305ec078cbfd01e303c442dcbe710b71e7c42dcb8710b713cc42dcb5b10b7199c42dc71910b701ec11d466797ee199e35486678d7e199e43984c481e3223c078cbf701e3004c078c84301e31e7c078c71901e313cc078c07b0475004e5f5801384ae004e2eb801397ee004e332801390d6004e057801381e2004e077801397c2004e1ad80138e42004e381801390ea004e163801390b6004e4fc80138f2e004e33380139252004e0098bf4911f2d745c3488b97da222e5f1888b82ea222e19a888b9116223e5f4888f9102223e5f3888f8156223e3c5888f8b56223e5f9888f80fa223e4418bf491171e545c348898892222658d847091072fdc441c9a71107280c3d9483597ee20d641a888393da0a1243fc28310ff1e7443fc25b057521e65ae8b8690ef27b443bc9f9071d21d65fb88758dee21d6381887586b221d61608875850a21ce4f6883089f313e45fa486d84ba21b612b87fc8673033419cc0c706730ce43ce486197ce21860ba886197c621865fb8861970221865c3886189e6218611d886180f6218638c88618e3a218635488618d7e21861178861850a2186434886190da2d4242ec6ef070f1ae45f0423d97da08f611e8387866a0e1e1c3885d8f2a2e1a42cc07d0475078e5fe81e39636078e0f18b508fb3041c3ecc8710fb3178c5f9438797ca0e1e11e838797da0e1e19a838786560e1e629838797fa0e1e5f48387963a0e1e5a8838796a60e1e25b8387994e0e1e5f9838780961f9a11ecbed047b08f41c3c38707831e545c3438797da0e1e5fb83878f720e1e302838797fa0e1e3c5838797e60e1e501838796a20e1e3df838797222e1a11ecbed047b2fdc11ec23d070f0c8c1c3c78b070f2fcc1c3ca03070f2d2c1c3c7b3070f12dc1c3c9a7070f21742b6438583520e16161829286c72ff41b1c2f717d50d6e03d835b8cee0d6e2cc8bf4847b2fa411ecbed047b2fdc11ec7b9047b181411ecbfd047b2c7411ecb51047b280c11ecbf30f15004e430801397d6004e5f98013847a004e1b1801380d6004e61380138486004e10e80138422004e14d8013841a004e1ad801397fe004e0df801380260e160a3838686b72fcc1adc3c106b70e141adc38306b70d6c3ecc14708050d8e5f5836390c20d8e5f98363847a0d8e0358363984e0d8e1218363843a0d8e108836385360d8e10683638fb20d8e0df836388060d8e1e08858847b08ec11ec245047b08f41b1c4f906c7086c1b1c21106c70d8c14543a197ee0e86501864686c72fcc1b1c29b06c70d8c1d0c38507430e841c345098a1221ce280828a90e3041c438cc1d021521be5fb886f93da21be5a6886d83ea1efa434cbe710d32f8c434c9f910d327b4434486597221efa42dcbe310b70a1442dc86510b521ae058829290d30a14434c4c510d31f1c434c1a10e3d21961c7886597d62196142886584ae219637b85d690c7099433944698d5611a223ccbe108f3010423cc33d08f301e423c486197d6218612f885f842a0baa42ec4ef17e9216e353872090b30d8c1c24857866a215e629832a90ab213c5f6433f9ec20cfe19f8f6290a3395c428c21f1ca9213e30287b8909b0cf4426c079003d212e5b1884b95822e22424c2210509066e0cd868c908f2f8c423c63302ad11ae23588478d5e2f8a422c8d1108b1904422cbeb108b0c3c1b745f3884617ce2f987c88fb30cec23f47d78fb21f5e3eb828c907f183419b483d87a215f21c6c38d17e520e61e48534906f24c43cb483597ee20d622487be90672f8c419c67510671ab438c483197ee20c622487be8bbb17942eec5dd105b0c1c5fe462b97ee18ae3ab83728b3b2fcc2cec3c9070500c65f3803197d200c62ce803184ae00c63158031852600c62a480318a9600c62f08031857e00c61b78031806220b60678282905712d45f9482397c6208e1c7858888cf1abc233c6b308cf119c5f1481599e620560268cf490273a94409c68b1d4d204625b8811952e20463f3881180962fca0e7ce25039f073c711436386b60d8a224ca270891203615a857a82c7058c14547f19b521fc60928da68f0f0aec3c3c169057d173e2e78bf4835706b40d5c1ab0fb51e060d784288897066c225477f83661f8215bc5e1056d1dce58e868c8edb0a4c3b6c2090edb013c22e475f80f61fc23adc92304f51b2654186c88d9b096414946c9951e0a322d4c0af0b5302e431c438180f60e0603e838180ea0e02256c28d095b2094256c7cd0fb50ed65a583b5849a2d421c0c6390703248c5fa430395ba2e32171ca0f0b590a6e256829b89420a2a09fc3b5027f0a6c09fc4f5027f0f1409fce1b027f0b8c09fc303027f391409fc5a9027f1b1409fc77f027f0f1c09fce1d027f38c409fce4b027f006c09fc011027f38dc09fce4d027f063c09fce67027f1b2c09fc6cd027f04fc1c0ce6307031b1c1c0ceb907033ad41c0c3810d933b44364cecd0d933b24364c76d0d931d7c364c75b0d931b243b9c00b0ee71dac3b9c3bb0ee70ecc3b9c7810ee70b643b9c2d30ee70b443b9cf6f0ee73db43b9cf6b0ee73e1c3b9cf830ee73dfc3b9cf9f0ee73e6c3b9cf970ee71dcc3c3cfb70f0f) (ReplayFast.packedGroup 6 0x1ce4138c67504e31c6c138c19f04e312dc138c19b04e31e2c138cbf304e31b24138c76504e3184c138c02704e31874138c61904e3289c138c7f904e31f04138c2531115066e5f4819b97fa066e58e819b9686066e218819b8342066a0cfcbfd033f2c743904065896a20e200ccbf700332fa400ccbfd00332c7400ccbeb003319cc00ccbf500330fec00ccb55003312dc00cc4b900330c6c00cc01900cb022c032cbff00cb1e2c032cbf300cb1b24032c2b500cb09c4032ca2700cb1a4c032cbe100cb1d94013cbe1004f19d4013c44b004f1c6c013c613004f067c44a401997d200665fe8019963a00665fb801987f600665aa8019896e006618d8019897200665f5801997ea006603d8019804e00665ff801980ca006600c83a7802a0e9e00b83a797c20e9e17283a784be0e9e13083a784e20e9e51983a7912e0e9e21c83a78eca0e9e42d83a78d922fca138cbfd04e32fd4138c7f904e31f04138c88f04e30f44138c271074d225e5f0889787f6225e51388979466225e22588978872225e42d889797e6225e36488978c26225e30f8895850a2226494879690b7012c42dc49d0201009e5f4802797fa009e58e802797ee009e1fd802796aa009e25b8027804e1f9a339cbf50ce702ac339c3fb0ce72d54339c4b70ce712e4339c31b0ce701a4339c15d0ce70474339cbff01170f3c045c047011501a6034867380e22ffa18dcbf506370f0c18dc31b0ce714d4339c5010ce71db4138c147099d023e5f6808f97ee023e5f1808f82ea023e195808f8c0a023e5fe808f9112023e0478271849609c65f58271835209c2125cb5d171106c681981b1946640d2047c605011f2ff4047cbe9011f0c04047cad7011f023c0d8cbe7036306a40d8c88103632fac0d8c81d0361023e56b808f95c2023e56e808f97fa023e58e808f8602023e5f1808f82ea023e055808f87f6023e5aa808f96a2023e25b808f9102023e25c808f811e092e5f5824b96ba092e339824b8496216a047cbe3011f2fd4047c175011f02ac047c5ab011f01c4047c077011f055c047c015011f00f4047c2f3011f0b14047c08f112b048c44acbff112b0a3c44ac895112f026418d44b9806e12e625c8897801e042a44ac49d0385223e5ca888f8696223e3e0888b87a214d2444cbed11131e545c3486b97c621ae057886b816221ae38c886b8cea2f8242dc81910b711b442dc82f0fb506c65f481b197d606c65fe81b196ba06c658e81b18ce606c63ed81b183621f2a42acb3d10c9206e5f6881b82ea0cd240ccac310332b5c146481788da1fea3eac71908df2d6c33343dd86022ff2138cbed04e32f9c138cbe304e305d4138c0ab04e30cac138c15704e316ac138c07d04e30a4c138cbf504e30b14138c46f17d501ae3cd827080bb2fb402ecbe500bb01ac02ec05d07bb04e41eec17d07bb0cac1eec33507bb314c1eec3dd0fab2fdc3eacbfd0fab2fa43eacb1d0e4104e654b813987f204e21eec795170d01765f6805d82fa017619a805d86560176629805d97fa0176180805d97ee01761e0805d97d2017658e805d80ba0f760d483dd91020f765f583dd96a20f765ae83dd947a11c202ecbed00bb05f402ec32b00bb0cd402ecc5300bb2ff402ecbe900bb2c7402ecbf700bb1c8402ec05d17010c6e5fa831b87860c6e29a831b80da0ec217dc85517c103be208873e80bb2fb402ecbe700bb12dc02ec7e700bb00fc02ecbe100bb00dc02ec04700bb013402ec17d00bb0cd402ec20900bb0174077c78b01df2fcc077c32b01df314c077cbfd01df2fa4077cb1d01df2fdc077c30101df13cc077c24301df08ec077c01701df01ec077c0ef05f71ce417dc72f05f721e417dcbeb05f70bd417dc38505f7087c17dcbff05f702bc17dc0ab05f7000417dc1bd05f7099417dc67905f71fe417dcb5905f71c6c17dc6c905f71e6417dc2b305f71cb417dc61305f710a417dc1ad05f724a417dc31b0fa909965f08265896e099613282fb8a2a0bee36482fb8a6a0bee1e182fb90aa2fd20dec4f3037b2f840deca8f037b2a0c0decbed037b205c0dec81b037b20640dec3dd037b0bec0dec1bd10b719e442dcb5910b71b2442dcae310ab248c42ac7810aa906f600081bd84ca06f60de88558a2a2bda077cbe701df2ff4077c30101df2f8c077c0ab01df055c077c29301df0e14077472196aa1c8650186f58f162fca225c6a708971aec142431f97fa0c7e37a831f91120e3a11ec889050901ae035823c86370884225429b80960a6e14d87e684e31e64146423d874208f63c58bf281df00f4077c03b01dd084649187a281df0164077c05301df0c6c077c26f01df09c418f407392461caa035cbed00d72f94035c23d00d7222c035cbf700d703c4035cbe900d73274035c88100d71e2c035cbf300d7280c035c88300d71ecc035cbf500d71094035c4ef00d71664035c07900d701ac039c24300e701ec039c07d00e701cc077c85501df2ff4077c88f01df1c84077cbeb01df0cd4077c21101df05c4077c0ef10b7129c42dc49b080503be3c580ef841203be3f380ef8a6a03be00680ef81de216e5ff885b899e216e036885b81320ec242acbf710ab220c42acbf510ab13bc42aca0310ab1ecc42acbed10ab181442ac56d10ab12dc5aa472197ee1c8650187218f661c863df8721911e1c862138721944e)) (q (ReplayFast.packedGroup 6 0x5d4009cbe300270754009cb8700272e04009c81b00272fb4009c17500272f8c009c17b002705c4009c17d0027213c009c24f00272ff4009c23b0027004c10fc07b0fa9075643c81d5909e2ff20dec001066906c67d481b187323e9a0cfc79d020d066e58e87ca829b2f8c0a6c8770b6504fe5f4813f8f3a04fe15d813f8ad20a0a040c70306b10006000808197ca02065f6808198a602065c0808185fe02065f68081865602060ba808197c602060be808197d2020612780818f1602065f98081910602061d08081874e2fd2000cbed00032ff4000c00101032f9c040c1a901032fac00ccb5d170d00065c0800197da00065f2800197fa0006147800190f200065f58001849e000600c800182fa00060ba80019bda0006040800180021fba040cadd010320e45fa401997da006600c808197ca0206147808197ee02065c3808197fa02065ad8081860202061e0808197d202063798081849e020658e80819bd602060ea8081815e02060a68081816202065f08081800202064358081959e020633a80818e5e020639c80818e3602060cf8081896e02060cd80818f1602065f980818d9202063b280818c3e020630980818ff202063e080818c3a020630c8081884a02061298534800302c4000cbe100033704000c0af00032fb4000cbf70003093c000d081000338f4000cbfd00030c04000c3c100032fa4000c6f3000306c4000d043000321e4000cbeb000306a4000cec100030bcc000c2f500032c74000cf0300032054000d0b1000342fc000c4df00030f7c000c6b500033cec000cd8f000339bc000c24300033844000c85100030b2c000c21f0003086c000c2c300031e2c000c72100030d6c000cda700030a44000cbf300033e3c000c4b70003329c000ca8f000304e4000c71900030264000c6c900031f9c000c2090003404c000d09700031cbc000c73900033d84000c04d0003011c000c0370003037c000c06b00030bec000cbff000335d4000ce2500032fd4000cfbf00030004040c3c301030994040c1bd01033f84040c53501034234040c2b30103020409fc2dd027f1cb409fcf75027f0de409f41d597ee07565c381d597fa07565ad81d5860207561e081d597d2075637981d5849e075643c81d597d6075658e81d58fde07561fd81d5959e075656e81d596aa07565fa81d5896e075634981d597c2075633a81d590c6075641c81d58e5e075639c81d58f1607565f981d58d9207563b281d58c3e07563fc81d58f8207560ea8873884a21ce4ab887392a621ce29a88738c7e21ce57a872c90c712dc431c69310c72f84431c67510c72fdc431c78b10c72fcc431c6c910c71d94431c61f10c71efc431c7c110c71c4c431c95710c7254c31c461f97c2187e513861f8896187e309861f8c3e218e4448448851f2fdc147cbe3051f02ac147cbed051f05d4147cbe5051f2ff4147c3fb051f2e1c147c795051f2d74147cbe9051f2c74147cb55051f2fb4147cbe3051f05d4147cbe5051f2fac147c4b7051f06a4147c0ab051f0064147c4b9051f1a4c147c28f10c508465fa8211934e0842431cbe310c702ac431c29310c71e2c431c2c510c72fcc431c15b10c71cfc431cc2508210a3e25b828f85e60a3e17a828f83520a3e5f1828f81560a3e0ba828f849e0a3e585828f8fde0a3e56e828f97ea0a3e21e828f984a0a3e0ad828f81160a3e162828f82320a3e08e828f97fe0a3e147886390b6218e1e18863813201b629a806d80da0eb23f7c38504851bce5fe86f396b2218a02ec0750475006602e801980321bce37987ef90e61fbe3f78875909e2ff23f7cbe70fdf11dc3f7cbf50fdf2fb43f7c3350fdf05f43f7c1750fdf2fdc3f7cb810fdf2e1c3f7c8790fdf2b843f7c46f0fdf2d6c3f7cbeb0fdf1c7c3f7c7190fdf01ec3f7c6750fdf1fbc43acbe110eb0b8443ac68b10eb068443ac5d710eb21d4445c2c711170a14445c9f911171e5c445c83d11170d3c0b5484f909e2fb2439c05d10e72f94439c01910e71bcc439cb8110372fb440dcadd10372fd440dc3351037206c439c7b910e705f4439c60510e72ff441ccbf7107321ac41ccb87107320e4439c07b10e719d4439cbe110e700fc439c01f10e70cf4439cbf310e7280c439c7bf10e72e44439cb5510e712dc349483997ee20e643c883997d620e65c3883996b620e638c88398e3a20e60ca883988de20e637b883997c220e6149883984ae20e65f48839963a20e63498839896e1c8237bcbf70def112c37bc6bb10e51bce00c86f397da1bce5f186f382ea0cd2339c77917c10d661ac86738dee10e6163828488632b74218cae108632fd4218c3d10a65023e53e808f96462d4a00cc05d00330064047cacf170100665f6801997ca006602e8019811e00665c0801988ee00665708019878200665fa801997d200661d38019864600663028019803210c65fe843197ce10c643c86f2874f2fdc1d3c271074f2fcc1d3ca03074f1ea41d3c56d074f12dc18dcb4b063732745aa4271896a154200ccbed00332f9400cc05d0033023c00ccbf700332e0400ccac300332b8400cc47700332fd400cc3c100332fa400ccb8700330cac00cc60500332ff400cc301003321e400ccb5b00332c7400ccbeb003306a400cc2f500330bcc00cc67300330064138c0af04e302c4138c86b04e32f84138c72f04e3) (q (ReplayFast.packedGroup 6 0x4864018121879e04863a58121874e0486090825291af0fec5fb48d584e223565f988d597fa235658e88d396a6234e6538b508fdf1e545c3461588ca185619b861597ca185605586158e6e18565c3861589e6185612186158fde185611d861580b218565f5861580de1856033861596ba18565fe8615860a185645d86158c2a234e25888d38a5e234e29b88d380c6234e5ff88d3806e234e08588d3801e083245dc0ab11770fec5fb461588ca185619b8615815618565f28615970e185639b861589e618563f7861597d618565ae861597fa1856182861584761856033861580de1856121861580b218564628615917618562698615896e185625c86158a5e185629b861580c62ffa232c8c508cb2f94232c0ab08cb183c232c60508cb2fdc232cbfd08cb0fec232c4650c2b2fa430acb1d16a111965f284658156119630a8465959e11965fb846587f61196302846597fa119656e846597ea1196307846595c2119645d8465864e1196462846588ca234e5c388d396ba234e5f588d384ae0a52467cb9116a111965c3846588ca233e5a888cf8d7a233e5ae88cf896e233e21188cf963a233e5c888cf97d6233e3e088cf84ae233e1e888cf86de233e15d88cf85d6233e29a88cf854e233e0c488cf8a9a178230ac8bb0c2b0c9c30ac8c50c2b2f9430ac0ab0c2b2e1c30ac4f30c2b183c30ac6050c2b1af430ac23b0c2b2fdc30acbfd0c2b01f430ac3fb0c2b2d7430acbf50c2b2d4430acbeb0c2b2c7430acb910c2b2fa430ac7c10c2b095c30ac9a70c2b1854467cbf3119f0464467c12310b5231605588c59176231644388c597d2231646988c5919e231646288d591f6235619b88d585e223565be88d595ba23565fa88d5888e235656e88d597ea23563f188d580fa235613287fa91a722ec469c88711a72fa4469c89311a72314469c90911a72f94469c0ab11a71ca4469cbf511a70a4c469c72711a7012c469c88317e5233e30688c5919e231619b88c5918a22ea467c8bb119f02ac467c605119f2ff4467c893119f221c467cbe9119f2e1c467cb5d119f2fac467c2570525231e5c388c790aa2d52462c887118b2fa4462c795170d230e2238bf487bb0c1c1ee4237846e2d2a460cbf31183280c5fb48bb8efa22ea45fc43f117f11143ce48bb895622ee35e8b86916f111c0a8475797ee1d5e3ab87b291632c8c5a648a180f6007a44ec8270f8d18965fe862597d618963fd8625898e1896236862595e2189244dcbf71137268c44dca2d0f81225e0fa84f08957225c5c0439989560e6227ccbe309f31ae427cc71909f301ec27cc67709f308ec27cc4f90b61225e5f6889797ca225e07888978002225e44b889b97c6226e5fb889b8962226e127889b8c1e226e2b6889b94061ea244bcbe5112f000444bcbf3112f012c44bc4bb0fcd113610b844d972211365cc844c912b2fdc44ac7c3112b32943df488f8e32223e0ca871c91172f8c445c675111716cc445c71911170884225487f8e3221fe38e887f832a21fe11085b6851f0524147c533051f128c147487588961bba439c0790475218e5f188638cea218e35c871889b711e45fa41638a5e058e298816389ce058e26d816290bf2fa442fc45510bf114c43f433397da0cce307833284cf2fac133c26710bd21861e4886189de14ba2a8c4af0aa120e67f18839884a3f821b0cbf306c312bc1b0480d901a0d2a40dc21d05d51c0e3818bf68fab3ddc3eacc571ee9028e7b080a3869e3d8a01cc0a300730a4c01cc039020d1e8605884ce8e0336a4380c7011b4d1e068198781a06a1ce622a873988a60a0a397cd750e5f03546bb47219f521c8662d8fa68e0728c4381c72f0f851bce22487c28c3b1124128435f86be2ff230ccbf50c3319ec10844ad9ec212b64968f6288df2fdc237c5b708df1e5c1efcbf707bf11241efc5b70f810e6624f828a843f012c10f425184a219321bcc4ad17d50946128847086b3158c15d430183aa0c06319815485f72fb417dc60f06550bce3d08bf285971e545c342b38c66094a147c189051509962d582659882057201dcc41007716ac01dc03b03a9094e0ad8253984a055a10fc41b020103c6078800083ab10f40eac443050503c65f680f182ea03c6307832a80270bdc5fe400197da00060008013802603c65f380f197ca03c619a80f182fa03c60ba80f197c603c65c380f1970203c613a80f1843e03c63df80f1842e03c607881d596a207561da81d583ea075643081d5881a0752078cbed01e32f9c078c33501e305f4078c17501e32f8c078cb8701e3087c078c88101e32fa4078c25301e32d54078c4b701e3213c078c0f104cb2ff4132c46f04cb1c64132c67504cb2f84132c03f0fcd094e5f68253866a094e0be8253843e094e3df82539722094e4278bfc843f2fdc10fca03043f2fcc3c541d5898a1ed2065c0cb050506f61a3801e80272f94009c0010027004c0dec1bd03ab2fb40eac17503ab2f8c0eacb8103ab206c0eacb8703ab2fb40eacbf703ab05d40eacbe303ab05f40eac84f03ab2ff40eacb1d03ab2d640eacb5b03ab1e2c0eac72103ab2fcc0eac4b703ab280c0eac6c903ab1f9c0eac69303ab1ecc0eac7bf03ab01340eacbe103ab254c0eaca2703ab0d6c0eac44b03ab1e0430f41bd80020cd2009cbe500270004009cbed00272fa4009c1bd0027) (ReplayFast.packedGroup 6 0x2496468892597d224962ae8bfc89ef137427b49218a622486297892189ca132a48fc07917c1246e127852e831301240c449198a0a24665f1891988961c62483cbf7120f1c74483c88f120d1eae3d587c0902b12dc40ac58516951a8e02080b2895b0c1c256c2ff0ffd0f4e4da8bf6878f12c45f24183848a060e0c1823a831f20541e940118022063a1dcc011077102d625680b4873b12b41ce401d803a0f1a1f0c81507c1120e35184828a33384428c47758d461dd23bbc8150eed245e7088e1a922b384470e401b803638da0c1c183122b014c145491389022ff2147c28f0a5d196e32d8566895312a45fb4911959e2446568823a921f02bc487c6b9099d24360ba886a920f1ecc483c351120f1f0c483c9f9109123fe0268be491eb1c8c1414471889211c6142847196d611c202cc23b00b3090c02cc01700b301645ff48f397c623ce1c7871e91e326a4478c9ad0a5d1e265f28789808a1e22474c0790475230e03b88c3888e16aa33dc07b0cf719ec461c8c30b55239e25b88e7962a0e12472c42311cb2c741fa48e38cee1c6222ecb0508bb0d2c1d3418983121172415c07b105719f411d42a5934e0a9641582a491c3112c5f048db8c322f82109c5070427126c29b420f8426083a3d5c1ff0f7910465f6841182ea1df21d1c4b10a5d0c4e223831388222fda131c26306271eac5f54011803600460088e3c803b12b400ec01d0627370c189cdc106270c4c1d147219f7a1c863908fbe902b404440ad013102b282c5fb46a3a1061a8e12790808037006c70844ad902a2f921d1c6a307450cfe19f84ad895a2fca3a5c0150e9700f43a548d78412235e610836a91ab234448e48c5963a1d1a45dc1970509185612d8614905f32a45fa480983aa05aa2e7c3c90b9d055633a81548b9f173c5fa469b9ec21a6e1a38f6285d30ba45f5463d8f2a2fa22e7c0770b9d0f561ea87b2802b16ac00ac01502ad185606182ba8bcf232c48e44f38d362ff2155cbe105570cf400f425d92fa09764bd863e832f18fc0cbc1970c71017639b805c84932fdc124c7410f650176155805d8492017602e825d95c2097625c825d84ba13ce19584f397ca13ce25884ed97ee13b63a0838484bb017412ec24904bb0974276c2ab09db2b84276c4b909db2fdc276c32b09db1d04276c38509db12dc5a544b994122fda232c00d17fd0e9e29983a798b214da155c05d05570924155cbf705572824155c4f305570cac155c74105571ecc155cbe5055708ec155c07d05550e163ab852e85572fd4155c883055726cc155c80917e5097644f832a84930174124c60d0493183c124c60504932ff4124c06104930174124c89f04932234124c33504932fa4124c795170d046e3fd811b83421f6a030cbf700c32824030c24900c32e1c030c06102372c7408dc7bf02372fa408dc74102371e5419a4061849201865c88b8680bb1cdc02ec0ab00bb2f9402ec11b00bb13b402ec3a700bb0174030c06104bb0974155c4b1055714bc155c21f05572fcc155c42505572b74155cbf505571ea445b425d87f62fda030c05d00c32b3c030c05d00c30e9c030c11b00c32314030cbe500c302ac030c33700c313b4030cadd00c32fd4030c44700c3235c030cb4b00c312dc030c52f00c314dc030c4b900c32fdc030c3c300c31d5c030c06104bb0b7c12ec25304bb16ac12ec03d00d1017639b805d82360176276805d97ca017611d805d80f60176121805d80ba09765f0825d8e5209765fa825d874e097619b825d918a0976055825d84ba0aae10f82ab8a820aae26182ab89620aae5f982ab852a0aae29782ab92460aae62682ab85860aae21282ab8f7a0aae13b82ab866e0aae1ee82ab870a0aae5f582ab97e60aae27682ab96fa0aae56a82ab8fb60aae31e82ab8fae0aae36482ab96ae0aae12a82aa870b0fec5fb425d866e0976276825d84860976394825d97ea09761ee825d815609765be825d95aa0976560825d870a09765f5825d84ba11965f4846588ca179e3ed85e79176179e1da87d688cb1eac232c81d052509765f5825d866e0976121825d87ba0976055825d88ca09761da825d851a09763eb825d8fb6097612e85e7904a0a4a232c3fb17ed0e9e306811a824304845f5430580fa091a090c46d0fb5046e462811b97ca046e055811b88ca046e19b811b87ba046e30a811b959e046e561811b95c2046e56b811b95ba046e5fa811b84e2046e5f9811b91ae046e090811b8962046e297811b8a6e046e1e8811b8786046e1e7811b80c2046e3d4811b84a6046e01e811b860a046e5f4811b874e046e17b811b8bce046e5f5811b970e046e5b2811b823620be5ab882f8d9220be104882f905e1fbe03587ca82372fac08dcad702372c8c08dcb250237206408dc46d02370ad408dc82f0237200c08dc4cb02371c1408dc1270237046c3f7c5430fdf0a143f7c5910fdf0b043f7c41505050e9e05583a797fa0e9e5c383a7963a0e9e5ae83a796ae0e9e5f583a7823a0e9e25c8bfe860b0cdc182c795170d0486055812197ca048623281218c2a0486567812195ba04865fa812191ae0486570812184e204865f9812195ae04865618121866e04861ee8121918a04863f7812197d2048646a8121860a048617b812197d604865a58121876a048625b81218d92048623681218a5e048625c8121905e))))) (q (q (q (ReplayFast.packedGroup 6 0x614322c28b0c8b13cc322c4cf0c8b061c322c8c70c8b172432240dd97ce03765f480dd84ae037617880dd8576037606e829286f30c6c1bccbe906f32d541bccb4b06f32f941bcc89306f305d41bcc17d06f3218c1bcc89506f32f841bcc03f06f311cc1bcc4cb06f30d2c1bccbfd06f32c641bcc85506f32e841bcc3790cf319e43dc458f959e163e5f2858f8462163e570858f8a5e163e25b858f95ba163e5fa858f84e2163e5f9858f8746163e56b858f9586163e375858f8eca163e5fe858f9632163e58e858f97d2163e5fb858f9406163e5a5858f8b1e25064a0894397ce250e4498943865a250e17889438f2a0de24a0cacf12832f944a0c6eb12832b844a0c23112830e8c4a0c76512832ff44a0cb1d12832fa44a0c52f128312dc4a0cadd12832fd44a0c27112832fcc4a0cbf71283280c4a0cb4b1283163c4a0c5331283129c4a0c14912832b0c4a0cad712832c644a0c28d12830ad44a0c28b1283061c4a0cb1b128320344a0c05d12832f8c4a0c93912832fac4a0cb5d128311b44a0c879128319344a0c379128306ac4a0c7db128328844a0c0271283098c49fc645127f172414847658dd61d96211876597ca1d96567876584621d9657087658a5e1d962538765896e1d9656e876597ea1d96138876597e61d96299876587461d9627f876589961d9615a876590321d96591876597d21d9617f87658bc21d96196876586de1d9612c876597ce1d96449876596961d965018bf68dd72f94375cacf0dd708c4375cae10dd714bc375c4b70dd72b74375cbf50dd709c4375cbf30dd70e8c375cb550dd7280c5fb458f87ba163e47d832c87a30e3c5f5433f89960cfe2f0833f84b20dba118cbe504632b0c118cadd04632fd4118c3c904632fcc118c231067f2fa419fc33f07a3183c1e8cbf707a32f241e8ca0307a31bac1e8c60507a32ff41e8c60d07a324fc1e8c3d10b1f0c6c2c7c6c90b1f1a4c2c7c58f0ecb2f8c30fc17500b9163e5f0858f8eca163e5fb858f8cea163e5c3858f8f82163e5ad861e867f2fdc19fcbc90b1d028e051833f867e2f82053c0a705051dd682587748dd70c6c375ca830dd72f9c375c40d128d163e56e858f97ea163e5fb858f8792163e5f9858f9406163e5fb858f8dd6163e0bc858f8b1e0cda489ce25122701ac71149018ef21ea638787e68df700fc37d458f8f52163e5f3858f95ba163e5fa858f8462163e5f4858f8792163e5f9858f8b1e24060d48bea8b1f2b5c2c7cac30b1f2f9c2c7c8810b1f163c480ca8310532c8c5ab47a997ee1ea637587a982f21ea602e87a985be2f8a375cadd0dd72fd4375c3c90dd72fcc375c3d10dd71ecc375ca0317ed08c656e823197ea08c65fb8231879208c65f9823187a208c6375823184621ea650187b284631ea4118c60f046308c4414cbe310530b7c5fb46eb97922fda118c7a90463183c118cbf7046308c4375cbd30dd72edc375c6eb0f7108c63d48231846220a63ca88298c1e20a60ba83368b1f2f9c2c7c943051908c65708231959e08c649f82318f5208c630782318a6e08c656b8231958608c6414823197ce08c64808231928208c63dc82318b1e08c61ee823185e208c6118837892032b74480cbf512032fdc480c3c912032fcc480ca03120320a4480cbe712031ea4480c60f12032b5c480cac31203224c480c17512032404489c94512270de4489ca8312272d5c489cb1912252516307893892032b74480cbf512030f44480c3c912032fcc480cbf71203280c480c9010f6520a60ba805c8f532f943d4c93f0f5325143d4c7e70f5308243d4c94f0f531ea4414c03f17c11ea656e87a997ea1ea61e887a997ee1ea61e487a997e61ea650187a997921ea61e787a987861ea656187a98f5220a64a4882982ea20a602e882997ce20a63bc8829912620a65a588298f6a20a63e488298d9220a60578829904a20a6129882990522faa4a4cadd12932fd44a4c3d112932fdc4a4cbc912930f244a4cbf31293280c4a4c175129325244aac77d0595253e56e894f97ea253e5fb894f8792253e5f9894f9406253e1e8894f9792253e3d48be2909f0bfc427494d97ee252e39d87b290530474414c111038d1ea63d488298c1a2e1a409cea510273a9c409c813105320a45f5494997ee252619a894982f215f24a3cbe7128f0c6c4a3c881128f1b244a3c81f0f91251656e894597ea25165fb8945979225161e4894597e62516501894587a225163ca89458f6625163e0894582f225164a2894797fa251e5c8894796a2251e4848334928b05e44a2c6050901250e2068943904a1f2249fcadd127f2fd449fcbf7127f0f2449fcbf3127f0f4449fcbe5127f2b5c49fcac3127f12dc49fc4b1127f14ac49fcbc9127f280c49fc93f12872f9c4a1c529128722044a1c89312872d544a1cbe9128725044a1c79512870cb44a1c1790f6525063dc894187ba2506178894185fe25061bc894196322ff249fcadd127f2fd449fcbf7127f0f2449fcbf3127f280c49fcbc9127f14ac49fc3d1127f24fc4a0c7a917c524fe5fb893f979224fe0ba805c8747183c1d145a9925a16a2495c9a7125513565e48bf685bb425c16ec4d505b924f67bb893d928e3dd249dcbe9127720743e9493985e20cda49bcbeb126f20741fe493580f616aa498c541170124be4da8bf6925713a45fa49259196) (ReplayFast.packedGroup 6 0x19ee33d8be2807300e45f34855971e2152422c8d910890a6e14d8be48aab00fc2aa496d92da2f8a4b5c96b17c51d4e4078752918f02ac463476f901e1dba207c40f17cd0cc61988bec8903180c24045658aca2fb2366c6cd17cd230e4618be2930b1b345f349818d262f92435c0ab10d525fe0258be488632b3c218483793f220da1adc67506b50b3628382cc909f213c5f648d791ae2f92129c25317c525f634582ea92f72f245a549798d7a2e2a4bbcacd170125d65ae84c692e7269c1ef43e59f2e0f967cc83e587ca3e422aac8ff0aab012c2aac55517e525c60f68b5292df17c44b7cc4f0bed11d6511847492db1ae44b6c6770e311a6605186998d322fd24b5c73312d71abc38c49698e761eca250cbe50943012c250c1cd09431284102443397ca10ca247cca7091f2d44247cb1d091d259e0578967815617ca4aec91b12b904f62d8813d827a08ea4b2c9b512cb1cdc39f496380f6258e03c896392322f824b0c5b512c31af45c4495f97c6257e39a871892bb14bc4aec5c71701256e5f6895b8e8225665f6895991961ffa4aac4b712ab2a5c48d494f8526253e01f872692931af45c3427984f20a324a3cbed128f1d044a3c89f07dd25165fe8945860e0fca4a1cbed128722144a0c8d90ffd24fe23b8bf4922f1a4c5f2490d9d4a24361318ea6869315341a4c34908fd0ace1598be28bdb2ff42f6c3f30bdb31c42f640bf820202fe05f810a86f32fa41bcc25706f11f4e486852e856f0adc5f444518202114608584518126114605f864483fb07f4228c4510fa51d4e3a9890d98e214d2463cbe7118f02bc463c0a9118f19cc3da488b8e822fda432c7530d9f12dc367c3c716950f9e27f83e789b214ca1f2cf8f07cb1f5436741499f6605261f3814987ca052241cc51117fd052616e8149907205267f48148900f2b745c2477f97d21dfe58e877f8efe185a0cdc19b17d116a65f185a98b5616a62d4816a8f972b0c3e5c8190f971b2440347858e822fda3bbcb9316a11dbe1388be4822f045c5ff472187ce1c860a487219fd20f963b783e587ca1c863908fac8eeb12d45f247738ad217b23b8cb1b0ee327cc5a8461b98921fda30bc77317d1155e30d85578c2e155a3b2cbeb0ecb2d743ed46eb8d7a0baa373c7dd0fb502e65f080b980ee02e602280b9867a02e605c801e8acb2f5c2b2467989de14ba322c033050507f63e581fd83fa1f4a312c17d0c4b05d4483416982d218960b383f48be72f8c2f9c73b0e31040e3ce8103893a040a241cbb904950f8e5f183e38b560f8e0ad83e3888a18ca1f0cbf707c31aa41f0c73b1061063e3c2818f9f6a063e3b8818f9fd6063e7d8818f8ede063e7f4818f87c2063e7d6818f87c6063e7f3818f831e120e24185f3a086412a2c7c33f0a6d0f161e28916890b05d4242c17d0e390de63ce82ba84630d3c5f041799cae05e63e88e5482933fac0a4c3e102931ddc3ba40f18d620a12030cbc917ed0006000806197922fda013c82505c10006567800195c200065f28001846200061d18001804e00060308001829200065fb80018c0a00065fe80018c1a00065618001970e000635e800196ba00065ad800197d6000600080f180ba03c65f380f181e205e60d48179912605e60bc837994060de65f9878a82f32f9c0bccbeb02f32d440bcc3b502f3108c0bccb1b02f32c740bcc40d02f32fa40bcc6f902f31f240bcc5f302f30a140bcc5e502f30b041534001959e000601380018c0a00065fe80018c1a00065c3800196b6000635e800195c200065f28001846200061d1800180c200060a4800182f200020c2c9ed030b27e4142417997c605e65fb817997ca05e639d8179830a05e60d58178830b2f8c0c2c73b030b0fec0c2c86b030b2f9c0c2c89310d105e65fb817997c605e639d817997ca05e63df817996aa05e65138179911605e625b817997c21a4a0a4c60d02930ca40a4c00102931af45c34061959e018601380618c0a01865fe806197ee0186306806195c201865f28061846201861d1806194120186030814982f205260ba8149835605260c28b5080c32b3c030c02700c32fdc030cae100c32f94030c23100c30e8c030ca0900c31814030cbfd00c31834030c14900c301840d5414997ee0526504814996a205263a38149913e05260a48be880c31b9c03041ab90ca2e1a0c2c899030b2f9c0c2c833030b21e40c2cbe1030b2fac0c2c0b109090526306814987820cd2013cacf004f2b84013cbe5004f2b74013cbf5004f09c4013cbf3004f009c06eca0317ed009e2c7802797ca009e56780278462009e57080278a5e009e2538027896e009e56e802797ea009e138802797e6009e29980278292009e1d1802795ae009e56180278636009e5aa802797d2009e211802786f2009e5f3802781ba009e5f58027830a009e1ee80278f2a009e17f80278c4a009e5fe8027901a009e58d80279632009e3268027851a009e23680278442009e15a80278356009e3ed80278516009e1318027830e009e0ba802797c6009e43c8027927e009a0c2c1850f710cfe5f4833f89fe0cfa0c2cbe7030b14bc0c2c4b7030b0e8c0c2cb55030b108c0c2c31b030b2fa40c2cb4b030b129c0c2cbf5030b09c40c2cbf3030b14cc0c2c149030b24240c2c175030b22540c2c90d030b07d40c2c88b030b1b340c2cbe1030b)) (q (ReplayFast.packedGroup 6 0x10de3ce8437922e10de5f084378e1a10de24784378d8210da247cbe1091f214c247c235091f06e4247cbeb091f184c247c67b080510de0028437884610de4dc84378d5610de5f18437850a10de21f8437963610de0ab84378c8a17b2189c5410627224c189c2e506272d44189c42306272054189c04306270a04189c82d06270aec189c0e30fcd0b965fb82e594060b963c58bf2855b1d14156c7ff055b24545f541938936082204ec6ab10a501fe175807f8bae01fe0c4807f8c8a17e2021c5b500871504021c89300870a04021c54b00870a1c021c5490087123c021c78b00872fcc021c8d30087108c021cb1d00872ff4021c5fd0087010c03fc8cb00ff0c1c03fc9c700ff0bac03fc8e500ff062403fc07f013b283c04ec6fd020d01fe449807f902a0822021c9c900871504021c89300871e2c021cbf30087234c021cb1d00872ff4021c5fd00872c94021cb230087108c021c48f008716d4021c2810087152c021c28700871524021c04300ff1bf403fcb4b00ff205403fca8f00ff2f9403fc2ad00ff239403fc4f300ff122c03fc2b500ff1b2403fc7e700ff082403fc91700ff031403fc0e900ff266c03fc1c100ff062403fc05100ff2f8403fc77900ff0bac03fc81d00ff24ec03fc46d00ff214c03fc19300ff26e403fc6c100ff2f8c03fc28500ff01fc04ecb6f013b0a0c04ec121013b18cc04e42ad97ca0ab637e82ad8bfa0ab63f382ad84120ab648b82ad801a0ab647f82ad808e0ab65f082ad818a0ab63bc82ad97ee0ab633d82ad855a0b9631c82e58ce60b964a982e597ea0b964a581c4855b1bf4156c9b9055b1aac156c6c1055b0a14156c1c5055b2fd4156c923055b269c3d541c597c6071612981c5888e0716274874a818b1b7c062c4eb0f1d010e4e480438a82010e44980438f16010e5f9804391a6010e58e804397fa010e02180c5941e031640a80c58bfa03165fb80c58e822662021c2870087123c021c1010087041c021c9c900871e2c021cbf3008716d4021c5410087224c021c2810087152c021c5490087108c021cb1d00872c94021cbfd008717f4021cbf70087280c021cb4b00872054021ca8f00872f94021c40b0087011c021cbe100870714021c043018b0ab4062c209018b266c062c313018b17dc062c4ff018b143c062c189018b06fc062c0c505cb00cc172c2e5086f038421bc999086f0a0c21bc73b086f035c21bcbe3086f24ec21bc11d17d50b965fb82e5802a0b9639d8998818b0b94062c93b018b1b4c062c0c5086f035c21bc283086f001421bc285086f24a421bc6c10f2d0c4e5fb831394060c4e2fe83138c8a0c4e2f483138a6e0c4e27483138b8a0c4e5fa83138966055a0e2cbfd038b17f40e2c107038b224c0e2c9bf038b17b40e2c4f3038b1cec0e2c645038b10dc0e2cbe3038b175c0e2c157038b094c0e2c0c3038b03140e2c313038b2fd40e2c93b038b071403949cb845e200a4e4c78b13932fcc4e4c5411393224c4e4c5ad1393280c5fb49c797fa271e46589c7860e271e4a289c78c8a175a4e2c73b17ed01fe002807f811201fe21f807f8e4601fe142807f80fe27164108802891f123c4e2cbf3138b2f944e2c4b5138b012c3f349c197ca270640a89c08c8b039c322c0c90c89123e24789c594062fda247c541091f224c247c177091f2d2c247c815091f123c4e2cbf7138b0dcc4ddc92b0ad920b6449882d935a20b64dd882c93872f944e1c5e111ad270602587e6937f0cdc3ff4915861e175a0e9c79d03a724540e948eb963a23ae5df8b50861f0c3c475c30711d72fa4475c8eb17f912ee5f284bb808a12ea4dec03f02010dfe0ba83f086ef0dfc1bbc377003d26ee19289bb82ee26ee44989bb977e26ee3a289bb935a26ee5f589bb91d626ee1878be88ce72f94339c9810ce719cc330499b93361a124dcc6b9137300fc5f049b7896e26de2588b4a936727c44d9c9f5136727cc4d8c1c317e526b60bb89ad864a1ffa4d5c07b135701f44d5c07913572f8c4d5c3870be526a65608b8c934b2f4c5c248398a1e20e24d1c8870925268614e810a8e1700fc385c04b0e15236e33e87188e17236c5f94425884a1c2a4cfc07d0b3117c602581048183132c060c4f3018303042f849219242267e265899f98ba14da4cecbf7133b2f3c323499b801201aa323c64717ed053e03d814e93332fdc4ccc7b3133324ac1c2499797a60fba3f7c7ef17d1053e0a78718932b0bac4cac0f305d9264e35e8b84932326445f546d597d61b565b286d493232d744c8c8d1098d263e1e38916897712ec3f3497588020baa05ec847017b01fc05ec97517d5029e05e80a68cc3012c330c66117e5263614a898d86d626363f3898d82c22636027828a8cc323fc330c03f0cc3198431c41d38506074e3ce81d381ae185a0cdc1d3033707340cd498b807e262e330872a8ffb2fac3fec46d0ffb0e3c3fec8030ffb32843fe467b8cea19ea039cbe500e70dac039c8d700e70824039cbf300e712dc039ca0300e50f4659283d0931313ec5fa4915818a185a473c10b11cf02fc322473d807e2f9237bc0a1093913e643184f884d7239c3d9401b8036393200ec01d122905f6135817d84ae1eda0bbc17702fb2f8c0bec73d02fb05f45f646a78d4e1bda1f0c6bf07c111c62388bfc86030c045f140318b3600c24c3c06100b9) (q (ReplayFast.packedGroup 6 0x28e5f980a38146198e3318bf48773399c1dc485d849e217613888c08c4318845f6401d803a1a6e6f6869b82ee37aa1dbc39d076f13d41dbc3b70d37370434dc7f10169198e331869b8d362f82087c10f050521364268be09087247c5fa4841849e0e12197c1a9065d20ee501897a902f2f245fb41499f3605267bf81499f6e05267cb8149863a0522408c2dd0d691f5656187d4901707d414247d596c62e123e2c92117f911d6819847588ea40d23c8cf890f233e7c3c8cfa10f233e3c3c8c7d51f051d2e5fb874b940a12a21b1cb6506c72d6c1b14231925a08c2369c8db17c519ee7f1867b884a3f8233bc24f170119ce4d38bf28cab0a5432ac035052519162a08b808c7710941d14639933e2fd218fc951056109465f5825184a20c7e18f88168c4b10cc312c13111ad17e633b89888bd32fdc2f4cbc90f8116ee4da8bf288d32f8c234c0af08d116c644388ea84eb2e0413ac275170d04c60b08131847604c609885b087330e642ddc53d08fd164e54b859397e6164e0258be48af32f9c2bcc0b1099d15565f6855597721d1229fc4ff0a6d107637e841c8a4b2f4c5c0437b901e247217ec00117010bd646d8be2807b0bf401ec2f50a7d00d601a803d97c600f601e837b97da0dee0ba837a891f2fac247c46d091f272c090438b97da0e2e270838b8f720e2e5f4838b85ee0e2e2478bfc86f700f43be4035806a0dee01e877c806b00d45f242e593da2fda143c07b050f19d4065c791055500d62bc803582ee00d6172803597ea00d601e803597da00d62a080358aaa00d65f48035806a032e30680cb89d2032e3dc80cb84e2032e5f980cb81ba032e40580cb81960a1e143837b86b60dee0ba8718850f00f4143cbed050f0a1c1bdc54906f72f841bdc87306f700fc1bdc7e706f70dac1bdc02306f718ec1bdc16106f701441bdcbfd06f70a2c1bdc2f706f700241bdcbeb06f710341bd40cb807a032e5f680cb8a82032e17280cb97ea032e27480cb8c1a032e13880cb97e6032e06e80cb8af2032e0bb80cb850e032e2a480cb9372032e35f80cb8d52032e35c80cb8fce032e1b580cb8046032e25b80cb8c76032e0b080cb80a2032e5a780cb97fa032e5fb80cb8516032e26580cb89a2032e21180cb8b26032e2fb80cb884a032e23a87c4806b05dc01ac2e5006b2fd401ac03d006b2fb401ac54b006b0a1c01ac0cb006b00d41c5c4fb071708ec1c5c8e910b9032e2a080cb8af2032e5fb80cb97aa032e4e08654806b05dc01ac175006b037401ac863006b2fcc01acbe1006b011401ac33d006b0aac01ac023006b01ec01ac719006b1abc01ac525006b2fdc01ac5f1006b2f5401ac9ed006b00d4065c90701971314065c38b01970014065455597ee15562bc855582ee1556172855597ea155601e855597da15562a085558a96155614385558aaa16ee30685bb909e16ee27485bb84e216ee5fe85bb97e616ee5de85bb81ba16ee1358b4a8aab2f542aac5550b7720445a5455582ee15560ba855581ba15564f68555941215565f98555941615562f885558aaa16ee3ce85bb800a13122bcc1770af30b942bccbf50af300f42bccbed0af315042bcc83b0af3210c2bcc8810af32fa42bcc1750af32fdc2bcc60d0af3213c2bcc4e90af31e2c2bcc7b90af313842bccbfd0af32fcc2bcc3dd0af32fac2bccbbd0af303742bcc4270af31efc2bcc7190af309ac2bcca270af301ec2bccb550af315e42ddc5270b772c642ddc8550b771e5c2ddc927024115565fb855597aa15565f285558e3215561d0855580f615565f985558942155602585558556155627c836a85cb00f4172cbed05cb1834172c32b05cb00f4172cbed05cb05d4172448f977a23121e8c2f106690b961728be48627280c5f942e585ca0c4e2a4831386260f4642083d190860f4644083d197d20f462aa83d18e320f4603d83d18cfa0f4611d83d189ba0f462f0836a86270c4c1e8c2e507a300f41e8c54107a3123c1e8c3d10b771c6421b4501979214065048b4a87a310dc1e8cbed07a31c741e8c3d10a0318343dc43d197ee0f4635f83d187a2140631285019696140643785019476140643b8501898a14065f58501845e0be21e8cbbd07a332ac1e8cbfd07a32d3c1e8c2ff07a30bdc1e8c3d117d1123e172848f896e123e21b848f8e32123e4dc87e6886f01ec21bc67d0a4d0c4e01e877c85cb00f4172c1770ef900f601e82e597b62fda15ccbe905730afc15ccc4f0571071610c824280872ff4021c12f0087164c279403d912600f6172803d807a010e4e08bf2807b2f9401ec043007b2fa401ec549007b150401ec893007b0b9401ec815007b082401ec5e1007b002401ec1cd007b1f9c01ec00d007b0c4c01ecb51007b0ed401ecb4b007b16d401ec281007b152c01ec287007b2a5c01ec6c9007b135c01ec437007b245c01ec047007b2f8401ec70d007b123c01ec9b9007b1aac01ec6c1007b071401ec5bb007b17f401ec03d0a032ff4280cbf70a0314042f4c4490bd314d42f4c4250f8107162f081c589ae071636f81c58a5e071629b81c5838a17a633d85e9884a17a627f85e997ea17a65fe85e9924617a658d85e98f560a1201ec015007b055c01ec03d038d10de5f2843797d210de10484378bc210de26b8437801210de0e684378fce10de2118437912610de15d843797ca) (ReplayFast.packedGroup 6 0xe9617b83a5815e0e9635783a5860e0e965fa83a58d660e965f083a597ee0e964ec83a587ba0e9664583a58d6e0e9635283a5874a0f9646183e58bea0f960bb83e5926e0f9614283e587ca247e4f787be874b0c1c1d2cbf5074b1acc1d2cbe1074b01dc1d2c3a5123f276448fc91f17010e9635283a5874a275e5fe89d78d6e275e39089d793b2275a4eec9d913bb27744efc01917d5277618389dd97ea277622189dd8d4a277635b89dd93b2277631989dd858e277614289dd96b62e1a4ebcbf713af183c4ebc9d713b705dc4edc74106550e9639083a58d660e965f083a5860e0e965fa83a580ee0e9635783a5815e0e961d289db82ea16aa1d2c307074b2fd41d2c0af074b1acc1d2c721074b183c1d2cbe5074b05d41d2c3a5065527665e48bf68e431c844ecc67713b32fb44ecc62713b3322c4ecc7ff13b31d045fb472197962fb22b2c5650e5119de0578677860e19de5fa86778d6619de33b872193b21c824becb8712fb202c3df492f92fa2faa390c72117c9222e3a08bf68e432fb4390cbe10e4301dc390cbc70e43032c390cbf30e43283c4974677860e19de35286778d6e19de4ec867797ea19de33b872197ca1c865f6872189d21c86304872197961c8625887208cef2f9433bcbed0cef2f2c33bc88b0cef19dc4edc60113b72fdc4edcbfd13b72824418467797da19de5e58677896219de33b8bf4925f24bc12446778cee1c824ecc60f13b305d419b43a589620e924ebcbf713af282441849d596b62e1a4e9cbed13a71d044e9cbc5128527464e88bec8b9f173c5fa446b8e8211aa4e8c7410ad5225e44b8bec91ab2fb446acbb90991061e5fa818791aa061e1d581878a6a061e0b58187830e27461a6879291ab136446ac4e50f251c865fb87218aa21c8627684b9940a2fca1d2cbf7074b2f4c1d2cbe1074b01dc1d2c601074b12e41d2c3a50e4300fc00f44b9897213b234dc34d003d13f601a87c8860f2fdc183c4fd060f0c1c34dc1770d371d043be4307860e1a6e5fb869b94121a6e27e869b8d361c86306872199161c86275872197921c861358b4a88d72f1446a43078d360c1e0ba830788d60c1e34d830782ea0c1a1cdc2e70737014c2eb430789fa0c1e3be830789fa0c1e2e5830797ee0c1e183839b8d360e6e306839b8e820e6e5e9839b8e960e6e5f9839b895e0e6e50484ec863b01d411d40a38736028e7ce80a381460c767db831d863a1c8234dcbed0d371a6c4e8cbfd13a32ee44e8c6b713a31a944e8cbf713a31d044e8ca0910611a6e5f6869b99161a6e34d89d1896e27465fb89d18e8227465e989d18e9627465f989d1895e274650484888eeb1dd45f9469b89fa1a6e183869b8d661a6e5f0869b8d362746275893c8d372fb434dcc8b0d372fdc34dc7410d372f4c34dc6b70d371a9434dcadd0d37274434dc69b13a728244e9cb8d13a71efc4e9c80b16a127462028b8c8d371acc34dcbe10d372fb434dcbf70d372f4c34dc7410d371d2c34dcbf30d37322c34dcbe50d37011434dc7ff0d3717f434dc69b13a32824276469b97da1a6e313869b8bfa1a6e271869b89ae1a6e3c9869b97d21a6e465869b92861a6e34d89d186d6265e0248997809e0baa49ec075047524b608e8bfe9023204433f492985a6271a44bc741132d05265f981499f1e052649e814890932f2423b47af97da1ebe5e587af91160fba36ec2d10dbb3e5c36ec9cd1efd095612a87ae8db72ee436dcb5d170d1a6e279869b8ab20a2a346c2d1139919ee21184f28cc731442fb44fd97ee13f65e484fc8cbb04440ad44fd8d6613f65f084fd970213f612784fd95ba119e03a823a860f2fdc183cbd5060d0f9617f83e597d20f9614283e58cba225a183c467060d0c663e0831983fe193a183cbf7060f26bc183c92d060f322c183c6af060f1adc183c6a5060f02bc183c929060f2ff4183c30706330c641f2c2f707cb0bfc1f2cbeb07cb2fa41f2c81d07cb0f9427ec17709fb1b7427ec6db09fb056c27ec68d09fb1f0427ec1f509fb0a1427ec70709fb085c2a343e597ee0f964d783e58d6e0f9635283e585fe0f965f483e592960f963e183e586a20f96424854686332fb418cc3190ffd028e05183e4878b1a6c1e2418f8cf6063a177c69b05dd0e6e051839a8017028c005437d8cc60df2008c01109fb198c27e49cf8cc63aba4e6c0a31ed5006e00d8e689397198c75949c98cc63ada4e3c0a31ed927060518f6e803b0074718499b8a821f22494cbf7125326bc49449898d7a26265668b8492f717fc5fe480b842e202a496c92d17ed1e363c6897b82621f9a4a5c7c312970d444a5c217050924ee2008bea925b24b449dcbdd127726bc49dca09049124b65f6892d82ea0cd2494c44912531bcc494c6dd0f811bce5fb86f397821bca2fac4470be9247e127891f959e08ea1f5cbed07d7183c1f543b18aba0dba1d4c3b107530ea448fc3c300d10f3e1e183cf879e071a48ac257121b2f9c486c0ab052523965fb88e594062d5246dca030b592306194805c8e4319ec390423f80fa08fa013c02717cd21be39d886f97ba2472390cfb30e41204e5f5881384c21a665f586998232175a1dccacf07732f3c5c24011803600461dc80118d3200465f580118022204e0bc8e6e8d33006c34cc8510771006e00e801b803638f2331c8130cc724345f340a38d32)))) (q (q (ReplayFast.packedGroup 6 0x35631580d582ee035630080d597fa035609d80d597d2035606a818797e6116a09dcbed0277236409dc87d0ffd035603480d58c0203565f280d58962035635b80d597fa03565fb80d582ea035631580d597da03560bb80d5905a035650180d5912603562bb80d5895203563ff80d58e8a035628b80d591b203565f580d586e6035628a80d5884a035609d80d5857603560c380d581aa09e65f082798d8209e633b8279889209e658d8279863e2d5a101c20304ef038c15f418797ea061e5f281878962061e03b8186827705dc09dc13b04ef2e1c13bc6bd0559072e1578104824f2fdc093c449112904965f28125806e04960e5853a80d32fdc034cbe500d302bc034c2b100d31824034c3fb00d31834034cbed00d3224c034c5fd00d32ff4034c62b00d331bc034c30700d30ffc034c0cd00d3170c034c91f00d30f84034c52900d316ac034c15700d32d44034c3b500d301a4092cbeb024b2d74092c555024b2344092cb8d024b08dc092c125024f2fcc093c8c3024f049c13bc99104ef1fec13bc82504f1049628b812597d604965ae8125971a04964688125824a09de360827797c209de18e8277880e24f2092cbeb024b2d74092c88b024b1124092c3fd024b1c1c092c7bb024b2094092c2770d9101a618380698d6e01a65f28069815e01a61fd806997fa01a61f080698e4601a60928069822201a6461806997e601a6034858d85821636360858d8e1e239a034cbfd00d3145c034c89b00d301ec034c88b00d31124034c83100d32d6c034c7bb00d31f04034c73100d31d0c034cb8d00d309dc034c42500d3269c034c95300d3255c034c6c900d314d4034cbf500d301a42c6c0770b1b19342c6cbe10b1b18fc2c6c8dd0e590ac61ff82b197ca0ac605782b197920ac6158858d896e1636258858d87f616365a5858d912616365f6858d85960cd2158c3ff05630ac42c6c8930b1b2fb42c6c2cb06690ac65f282b1815e0ac6158858d87f616365a8858d8b1a25465fe895197ca25464a889d797c2275e01f87e692a32f944a8c51712a302bc4a8c3fb12a31b044a8c79f12a32e1c4a8c24f12a3202c4a8c7d312a310942f4458d97ca1636057858d856216361fd858d96a2163628b858d9636163633b858d8d8216365f0858d807e1f9a158c30705630ffc158cbe5056302bc158c6010563087c158cbfd05632fcc158c3fb05631634158c517056326f4158c10705632f84158c0d505631b04158c449056319dc158cb1b05632d5c158c2b112a325443e048f595ba26921ffcbe507ff02bc1ffcbe907ff0ffc47ac60d11eb17f447ac60911eb2fb447acbf711eb2ff447ac87d11eb0fec47543ff97d20ffe5f283ff815e0ffe5fb83ff87fe23d625b88f5896223d644088f5979223d61fd8b4a8eff2c7446943ff97d20ffe18383ff91ea0ffa36ccbfd0db3193436cc7f90db32d6c36ccb2b05090ffe5fe83ff976e0ffe5f483ff97ca0ffe05783ff91020ffe1fd83ff963a0ffe28b83ff96a20ffe5ab83ff8c1e0ffe10f83ff8b1a0ffe5f683ff97e60ffe4de83ff820e0ffe46c83ff87fe1b6636486d997c21b663bf86d98d821b6636c867691eb2f9447ac0af11eb181447ac60111eb2fb447ac62b11eb21f447ac3fb11eb145c47acb5111eb2e0447acb8711eb093c47ac7d311eb109447ac7c111eb202c47ac91713ad173e05785cf8b9e23d600188f58d5223d22e7c3070b9f02bc2e7c3730b9f1c4c2e7c7230b9f1e742e7c7c10b9f042c2e7c5cf0891275e3608be09303112444a40cd806e0336066810a927b2fd449ecadd127b186449ecbe1130124de5fb893791a624de50181aa923f12dc48fc4b5123f0c4c24448c390e2230e019885a91172c6c445c2850a2d1ea636087a997c21ea65c087a9849e0c7228bc6ab0a2f245c5f045158c82145634587c888c32f94230cbf308c3012c23040698a2a01a628b80688ee310543b8c4190c651c864de8721807e1c8620c88e68d6f2f9435bcc830f511ace6418be08d4b14dc352c24f0a4919de4ea82848a1f1444287c50f00d118ae5f6862b97b62fda021c0fd008517d62fa8be4837f06fc10445f58bc20daa2e7c6c10e1d0f961778518874b2fdc1d2cbd5074b26d41b94307815e0c1e3578307860e0e965fa83a58d660e965f083a580ee0e961d283e587ca173e22385cf82ea16aa1f2c6b307cb2f841f2cbf707cb0f942e7c79f0b9f093c49e43e5874a0f965fb83e58f3e00021d2c307074b2fd41d2c6b3074b1a941d2c6b7074b322c1d2c3a507cb0f942e7cbfd0b9f2fb42e7cbbf0b9f17d42e7c4470b9f2f842e7c4e90b9f173c315cbf30c57283c315c88b106117d65f685f5977e17d63b885f5850a17d65ad8b8687cb2fb41f2c3a507cb1acc1f2cbe107cb0c1c1f2cbf507cb322c1f2c3e50beb222c2fac3ef0beb17d4315c4470c5717f4315c4e90c57173c315cbf30c57283c315cb4b0c5712dc315c7290c5718ac3a945f5874a17d61f285f5991617d65f685f5911617d635b85f58d4a17d65fb85f5941217d64be8b5087cb2f2c5f643a5874a0f9639083e58d660f9635783e5860e0f965fa83e5815e0f965f083e582ea230a1d2c721074b05d41d2c6b3074b1abc1d2c307074b0e941f2cbfd07cb02bc1f2cbf507cb2f841f2c07707cb16ac1f2c9dd04a50e9639083a58cee0e9617f83a597d2) (ReplayFast.packedGroup 6 0x2e0201cc0af00732f9401ccbe700732fdc01cc3fd00730fec01ccb510073108c01ccbe900730c6c01cc4b700730ed401cc2430073267c01cc78b00732fd401cc29300731f9c01cc209007308ec01ccb8700732e0401cc27500731f0401ccad50073098c01cc053007300dc01cc06b0073019c01cc6bd0073085c01cc1fd00730b0401cc58d00732fac01cc7d70073015c01cc2730073108401cc26f0073023401cc41f0071015e02b81eb845207ae0f5859b844a166e09681e48b1b2ff42c6c2610b1b0b0c2c6c7390bd915de5fa857795ba1862248cb110a4911460348451815e11462de84ce882f109c225412397d6048e18681238bae048e34c8123824604fa1f0c72310b504d609a8bf686330c645f0438988460e2614f838989222d521c3c88712b10c66025831991fe0c662c983198eb62fca09ac74106e501a6034813597b204d20ffcbdd17ed04d6034813583fe04d609a831982ee0c660ba831996220afe5f682bf91260fba09ac319026b07fc09ac24f026b0afc09ac069026b2f9409ac0af026b0e1c09acbe1026b00fc09ac075026b007c09ac389026b17fc09ac3dd026b0dac09acbfd026b0ffc09ac247026b0cd409ac8d1026b04d41f0c16112750e265f08389815e0e261838389807e0e2603a8389803e0e26127838997da0e2644983898baa0e261f783898e260e262d5838982b60e2621f8450870f0afc1c3c1ff070f01a41c3c0af070f1ae41c3c8b7070f2b345fa431f97da0c7e449837086330c6418fc175063f0ff418fc89317d90c6615f83198c120c6615f831983fe0c66034831997ca0c660578319863e0c665f683198bfe0c665fb831997fa0c661fd831986320e1e45b838797ea0e1e569838799520e1e29d838797c20e1e35583878d820e1e22487c0863f01a418fc307063f2f9418fc893063f0c7c1c3cbf3070f2a5c1c3c38707132f841c4c6fb071310745a5438780d20e1e15f838783fe0e1e05783878d720e1e45b8387959a2fd218fc2bf063f07fc18fc069063f2f9418fc0af063f0e1c18fc6b9063f0c7c1c4c8b7105d0e1e127838797c20e1e03a838781960e1e5fa838795a608ea18fc307063f2f9418fc04b063f0afc18fc1ff063f01a418fc0af063f1aac18fc6c1063f040418fcbf7063f107418fc31f070f17fc1c3cbfd070f11243e0431f815e0c7e183831f80960c7e080831f883a0c7e449831f86e20c7e5848b4a83ff0afc0ffc1ff063f18345f643198e260c66213866683ff2fdc0ffc31f03ff0afc0ffc06903ff02bc0ffc1ff0633105c18cc319070f26bc1c3cbf5070f111c1c3c07d070f13ec1c3c8b7070f0e241c34319857e0c6618f831980d20c660ff8319882e0c66449831987c20c665f083198d720c6635583198d820c660578319916e0c66183831997ca0c6610f831991260c661fd83198aca0c6603d8319863215de14285778f8215de0fa8b508acb056c2b2c5ab0acb10fc46143e187c21596407853a8aab12dc1ff441791260ff20ffc31f03ff0afc0ffc06903ff2f940ffc0af03ff07fc20bc9af082f2fd420bc447082f01f420bc4170aab16ac2aac6b90195105e4d7841797ea105e449841782ee105e0ba856483ff0c7c0ffc2bf03ff07fc20bc307082f2f9420bc04b082f02bc20bc0bf082f040420bc3fb082f105c2aac5550aef23642bbc8d10aef2fa42bbc5cf17d515562fe8bfc83ff05dc0ffc89303ff01a40ffc17503ff15ac0ffc2bf03ff14ec0ffcbe103ff1aac0ffc37303ff06140ffc72903ff19440ffc1ff0f850e9650183a48a7701d4098451d8b36206a18fc2bf063f0c7c28ec60d17d90c7e18f8bf68a2f2c6c5aa431f863e145e5f98517857e145e03485179126145e54b85179406145e1f0851787fa145e28b851d8e260e9228bcbf30a2f26d428bc0af0a2f22dc28bc5170a3b2f8428ec0750a3b16ac28ec5bf0ba904c65f28131807e04c61ff813182620daa28bcbf50a2f2fcc28bc9230a2f09ec28bc62d04210ffe5f283ff807e1f9a1fec17707fb05d43ff431f97ee0c7e5f9831f857e0c7e034831f87fa0c7e501831f863e0ffe03483ff91fa0ffe1d28bf2863f17f418fc31f17f90ff630482be87c318341b8431f936a0c7e54b831f94060c7e58b831f973e2d5215fc069057f2e0439b403380fa00ce3ec8033817e00ce2d5803384a600ce01981d4856323b4158c3750563147447742af936a0abe12982af82b60abe5fa82af959a1cfa13ccbfd04f3112436c418790e2061e061885a81ab093c3e9406980d203565f9878a80d30354034c069030f05d40c3c5fd030f2fb40c3c609030f224c0c3cbf7030f2f940c3c91f030f05d40c3c62b030f05dc0c3cbfd030f2fb40c3c893030f1d140c3cbeb030f1ffc0c3c13b030f20b40c3c6b7030f234c0c3c515030f108c0c3c2bb030f038c3f340d580d203565fb80d582ea035631580d597da03565f280d581aa061e4498187923e061e28b8187830e09e65fe827998e209e613c82af97e60abe15782b197ea0ac603282b1849e1e7a157c175055f18ac157c177055f2fb4157cbf7055f2124157c525055f2e1c157c24f055f1ea4157c7d3055b10944a5427997ee09e60bb8279940609e61b98279884a09e629a8279849e1e7a0c3c175030f2fb40c3c893030f18ac0c3c177030f24dc0c3cbf30f15035603480d582ea)) (q (ReplayFast.packedGroup 6 0x17b206dc0d901b717b406dc0f301b7036c0ab40d981b2039e0738156862b18545f44069882a067a019c03300d32fb4034c60d00d10bbe5ae8b8c80d300cc034cbed00d3183c03442dd93de20c2169c4ab05a71af45c542d197da0b4625582d18c3e25e2034c03300d31354034c06905a302bc168c2d105a72fdc169cb8705a71af4169cb5d05a712ac169cbeb05a72314169c66517d10b4601982d197da0b463028bfc859f26bc12442cd97d60b365fe82cd96ba2e1a019c0af006701a4019c033059b1604267427397ce09ce49884ce84df0d9c159413589ea0f1205bca83116101ce2968916806702bc019c0690067133c019c03300e701cc05bc89f016f2f2c05bcbf7016f282405bc815086500ce01980b780d202de05780b7816e04d63328bea816f01a405bcbe7016f01cc05bc451016f1e1405bc89f016f2f2c05bc0b7026b2ff409acb5d026b188409ac329026b01745c440b780e602de5f980b7806602de3c280b7979602de44f80b7941e02de17180b798e202de3a580b797ea02de5e580b7913e02de5a580b7896e02de05b81358a6a04d6212813480e71144039cbcb00e701cc5c040b797ca02de29180b789ce02de26c868880e701cc05bc7ed016d08a6443877e82d740cc0b5d03502d711d40b5c5d902d7174c0b5c2c110bd052e443814b8542052e40a8208816f01cc05bc451016f02dc0a5cbf5029721245fb40b780d202de5f380b7806602de48680b7815e02de33280b797d602de03980b788a202de5e580b789de02de18280b78fa202de0a380b7816e2e020a3c263028f19043b240b780e602de22880b795ba02de00080b7815e02de5e580b780d202de01980b78cca02de5f380b7921a02de03e80b789de02de18280b78f1602de5f980b784b602de5f580b7899e02de36680b797fa02de63880b7816e051e0bb814782de051e40081478c4e051e0a581478042051e04b814783aa051e5c38147912a051e39c81478ad2051e35e85ec80432f94010c153004300840a3c14702d714ac0b5c3cf0411051e0a38be482972fcc0a5cbf70297280c0a5cbcb02972f940a5c94d0297052c0b5c425028f05ac0a3c3ab028f02640a3c14704530634114c03f0be902de5fe80b78f1602de5f980b797ee02de50180b797ca02de27780b7860a02de03e80b7979602de05780b7819a02de04580b78e4e02de01f80b7970e02de5f080b7813202de35e80b796ca02de11480b78b5602de12980b7812e02de21e80b783aa02de01080b78f3a02de05d80b7820e02de05b826f813609be2f6826f862e09be18a826f852e09be5ff826f841209be166826f878609be1df826f894e09be0c6828a84532534114c44b04531094114c2c7101101ce057807380d201ce2288073806601ce5f38073979601ce3328073899e01ce486807397d601ce3c5807397e601ce4cf80738a7601ce5fa807397c201ce36d8073970e01ce5fe80738d7a01ce5fb807380ae01ce5018073934e01ce0bb80738f8201ce0398229852e08a614e8229853e08a61508229820e08a62f68229812a217a0fec32903fb017429241eb959a1492019c03317ed06660328284832b19045fe40a3848a028e16a815c80671144019cbcb006700cc051c0a3032b06540ccc7ed170106563a0805681472f2c051cbe90147221c051c03301472314051cbfd0147181444b403380662fda01cc48702b500ce034803388a200ce5e5803397d200ce4438033807200ce5f280339c7a00ce057803386fe00ce019808d9796023623b808d97ea0236443808d97ce0236149808d97020236127808d930e023625e808d89260236129808d97d6023616a8304806742fc019d0b100672f2c019c4df00672fa4019cbe70067221c019c37f00670fec019c5b1006719fc019c6b500672ff4019cb5100670c6c019cd8f00673b64019cec100670044019ce6f0067133c019c29300672e04019c2750067093c019c8c1006708dc019c91300673ce4019c4bd00670dc4019c01d0067370c019c8cb0067219c019ce4900672fac019cf03006735dc019c01b00671fc4019c26100672144019c76100670edc019c0b500671b2c019ce630067002c019c3c500670bbc019c9c900671b1c019ce2d00671464019ced10067272c019ce45006719b4019c75d00673b34019ce5f00670df4019c76b00671d64019c6c500671a1c019c2d900670eec019c9cf00670b3c019c9c100670b4c019cec90067271c019c75500673e24019c3b300671da4019c2d100672734019cf8500673e84019c033011b0b74046c243011b410c046c2d5011b028c046c157011b025c3c04033959a00ce2c9803380662fd2032c19500cb0664401403997d200e64438039979600e6034803997ce00e65f280398072019658e806591b201961fe806591d601964698065883a26c201cc45100732fdc01cc03900cb093c292403997fa00e62288039979600e65f2803997ee00e6248803998e200e65f48039910e00e601c806591fa019602b806588ee01965fa806580ca02365f9808d94060236367808d8a6a0236212837280af2f2c02bc99f00af1e2c02bcbf500af220c5f9403997fa00e62288039979600e65f2803980d200e65fb8039892200e6638803997d200e64438039815e00e61fe803987f600e618d8039896e00e629a8039884a00e601c80578fda) (q (ReplayFast.packedGroup 6 0x103c01dc2d30077124401dc03b011b2fa4046c887011b2054046c7e7011b245c046c525011b09d4046c24f011b1fb406d403b8c0200ee01d808d97d602365fb808d85a6023604680b78fda1492046cbe7011b1044046c0ab011b0a4c046cbf7011b0b4c046c491011b14ec046c99f011b015c046cbf5011b05dc046c84b011b1494046c727011b093c06d403b97ca00ee3c5803b97e600ee5fb803b940600ee207803b85a600ee248803b8b1a00ee5f4803b910e00ee05b803b902a00ee3f3803b922e00ee026803b8b4a00ee3f6852480432fdc010cbe7004302ac010c1fd00430b4c010c491004300cc010c29300430234010c88700432fa4010c25700432fac010c02100771cec01dc52500772e1c01dc0570077200401dc7f50a5500865f3802188220086055802185260086169802197fa00860468021910e00865f4802184ae00865f5802184c600863c5802197e600865fb8021892200860198021804200ee23a803b8e4e00ee292803b970e00ee13a803b97c200ee127803b96ca00ee1f0803b817600ee47c803b81b600ee2bb803b8fc600ee03e803b84a600ee401803b8e0a00ee21c803a81b72f9406dc04d01b72f8406dcbf701b71e2c06dcbf301b7280c06dc03301b7267c06dc23b01b72fd406dc07b01b70e0406dc9a701b7248c06dc42901b71cac06dc1af0d9102ee16980bb97ca02ee5f380bb882202ee05580bb97d202ee5fb80bb8a4a02ee12780bb852602ee39380bb809a02ee30080bb881e02ee3c580bb88ea02ee04c80bb97c202ee12d80bb97e602ee50180bb83fa02ee24880bb895202ee02b80bb900202ee3d980bb97ea02ee3fa80bb8fe602ee31380bb884a02ee03e80bb860a02ee12980bb8b5202ee3e980bb875a02ee07680bb888602ee0ea80bb894e02ee0c680bb8f3a02ee05d82b680432f9c010c0ab00430a4c010c2d300432ff4010c60100430234010c88700432fa4010c25b00432fdc010c78b00432fcc010ca030043103c010cc71004307f4010c491004305dc010c16f004312a4010c80100432fd4010c627004301f4010c4ef00430c14010c02101b7110c06dc1d501b7225406dcb8701b71ce426c408d97fa0236300808d97ee02365f3808d97ca02363c5808d97e60236501808d881e0236055808d83fa0236169808d8922023625e808d91a602361da808d902a0236211808d841202363f3808d922e0236026808d81b602365f4808d8b3602365f5808d8b4a02361bf808c8b4b2f842d2cbf70b4b2f9c2d2c0ab0b4b12442d2c0330b4b267c2d2cbf50b4b269c2d2c9230b4b12a42d2c1770b4b00e42d2c07b0b4b0e042d2c73f0b4b10a42d2c1af0841036e0fe80db97ee036e25e80db97ce036e20880db8156036e14980db881e036e24880db84b6036e14b80db853a036e1bf80db81b6169608385a5812a16965c385a58506169635e85a5813617b22cdc8cb06e1163648a8be68a07140c14544118b1a1046208859b85a6166e248859b97ee166e3a0859b80ae166e3f68b808b1b0b4c2c6c58d0b371d045fb458d89221636169858d913e16360fe83ee882310442c6c5fd17f910465f38411815610465fb841197ce10461698411852610463208411913e10460fe8411892210463a087fe83fb2fdc0fec2d303fb2f9c0fec49103fb18340fe42d397da0b4e16984118c0a2ff2169c58d05a72f9c169cbed05a7166c169c49105a71044169459b82ea166e248805c8b1b2fb42c6c60f0b1b2fb42c6c1750b1b2fdc2c6cbed0b1b18342c6cbe70b1b12442c6c8c50b1b2fa42c6c3350b1b01742c6c795171515c67cf85718f223e422b4c7df0ad3088c12143918722273a2b2c2630acb190430b456185ae1632296cbf70a5b282416742d985b22702295c8ad0e49148e5fb8523940a148e39a899c8a33124428cc6050a332ff428cc8c517ed13d642a8b8689b31af43b9448391b22472235c80f08d50e4e1c98be0814b2204052435981a60d62090cbe1024301dc0654103810a040e0258103830e040e04f8102810f2f84043c3e1010f2fac043c121010f120c043cb5d010f1f7404344d584be0a4a1f0c9f7111104865f5812191a20486241812196ba04863f4812195ae048640c812182420f860dc86128143012c050c0a9014302841f0411b8fd2046e3f2811b97c2046e2ab8612810f046c30e4085810a021e04384d5815a216a249c18516a11246303849197662ff2243c30b02d90de646c8379890e2fa2153cbed054f1d04153c8910ad5022e468808b97d6022e320808b8c4e022e5f4808b8ae2022e2a2808b8a86022e422808b8576022e1bc808b8bc2022e2d282a680e301c4045448d97da123643e848c890f1584243c1cd108911d65f28475815611d601f847586d611d64d0890c88e3326c400445197ce11463bc87b4889701ec2b2441f8e76107e33a872485e71074179ca0305e5009e5f380278ec6009a167c2cf17ed063e764818f831e107e3aa841e88432b04210cad5051909be137842188ee2fd2176c97317ed020e35e80838b5e2e22034c08300d1086e08e821b84360bb220fc3b30db90f3e59c8470878b2f9c1e2c549099d0efe14283bf830a194a1dbcbf7076f10741dbc41b076f19cc3e0437d82de19721b3c18506132d945c341598d820566355880a81e70f24079c4ef0a69039e18480e782b2) (ReplayFast.packedGroup 6 0x3e58e800f97e6003e5fe800f8096003e2f8800f8536003e46b800f89b2003e2cf800f88fa003e007816980fa05a6033816987ea05a62fb816997ea05a61888169935e05a65ff816988ae1f0a06bcbe701af02ac06bc29301af098c06bc02101af035c0b4c45b02d32fcc0b4c9b502d31cfc0b4c24502d3060c0b4c2c302d30b5c0b4c49f02d308240b4c169033723640cd42d1881e0b465f382d181560b460bb82d184e602ea01ccbeb00730b3c01cc1b3007309bc01cc03905a3134c168ca0305a32fcc3c5403997d600e61678039836600e6010803980720b461f782d1923a0b461bf82d1861e0cda01ccbe500732fac01ccbe700730b3c01cc0ab007306cc01cc089007305dc01cc73b0073087c01ccbf3007326d401cc2d100732f9c01cc0ab00731cfc01c42d181120b4616782d197d60b461b481b2859f2824167c2d1059f0224167c369059f0b44167c089059f0b3c19dcbf5067701f42cc42d184de0b4618d82d197d60b465f682d196ae0b4658e82d197fa0b4617b83ea84df0224137c4b704df164c3f341d389de074e19d81d3894a11fa0e8c175066d06ce5f381b397da06ce25581b382ea06ce2d181b380ba2e2a044cbe7011302ac044411b81562f9a044cbeb0113022408dc66517d103463bb837081470084051c1750b4902265f5808997ca022604480a381a2028e5f380a385a2028e0d980a3810a028e50180a397e61e2a042cbe7010b0a4c042c261010b133c042c887010b10e4042c021010b2054042c5b1010b2d44042cbfd010b108c042c0850147139c051c54d01471f4c051c24301471094051c5610bd102165fe80858dbe021626580858d3e021608d80858a6e02162128085849e02162f480858f66021639c808582ee021604280a3812e028e05181d18e7e2fca0d9c1b303a3280c0e8cbf30f1506ce5f381b397d606ce04481b397ca06ce06881b385a206ce44381b3804206ce2d881b397fa06ce0d981d1894e074627381d18526074626781d18fa6074613081d18a9a07465a881d188ee07465c381d1884a07465fa81d18d7a07464a681d18f6607462f481d182ee074639c81d184a6074616281d083672fac0d9c089036703440d9cbe703670b440d9c5b103672ff40d9cbeb036710e40d9c4cb036702240d9c0210367221c0d9c1b303a7117c0e9c4b709a506ce4248bf482372ff408dc4cb0237198c26040d1911a0346068811b9412046e124811b884a046e08d81b3896e134a08dc5bf0a490346010838a81131764044cbeb01132f94044c08901a305cc068c16f01a305dc068cbe701a3035c068c61501a32fb4068c43901a312c4068c02101a3046c068c99f01a31994068c29301a32fd4068c74901a31b7c068c0d103670a6c0d9ca0317e5034625880d18f66034625480d1884a03465f980d18a62034634f80d1883603462f880d18a0603465fe80d1910e034606885648237176408dcbeb02372f9408dc08902372f9c08dc615023711c408dc4cf02371fb449840d797ce035e2a1840e81131854044cbed011312c4044c0210113022406bc5a901af1b7c06bc6a50ed9022610f808997e6022630a808997ce022621c80898042022604480d7899e035e5f680d78e76035e25880d78c0e035e49880d78c92035e5fe80d7849e035e48d80d796b6035e46c80d78ada035e3ab80d79002035e1a880d78e06035e31a80d78b6e035e4c780d791c2046a044c21f01132fcc044c61501132fb4044c439011312c4044c4cf01130084044cbe701131514044c607011324c4044c617011309bc044cbfd0113022406bc41501af236406bc10701af2c7406bca0301af221c06bc52d01af035c0d9c7e1036706cc0e9447197da11c60bb847188e20dfa30bc5450c2f11dc30bc2b317e918565f3861582ea185630f861580421856292832a8bb32f942ecc5d90c2b2fb430ac7410c2b2fac30ac6150c2f250c5fe461588721856010861597ce18562588615899e181e2a1860789961a922ecc1750bb32f9c2ecc05d1701174e2548bf28b9f10943d945bf8042246a2d4cbe70b53150c26745a585ee0cda285c4250bd1142612789a48a071424281cbff0a07142c28143978802091204dc09b020d006e00d8396803b00747244397872e27221cac3951395166e4a78be48247048c5f442af855e2f8a1d4c3a917e914b65d987ca8a57191c4cc45199126247a26cc80f0f190d9e6558366874b0e945fb4399823e0e62060c0c117f913564b48bf688eb166c5f6446997ae14b221cc4d517cd104632f8be685e7282417943d793462fb2167cbd1059d0e1e1c38bec86fb0df45f143058cbe2f9a169c6a908d10ade51e887e844710941eb421b8c1e1462038c17300e107f610d8bea8107124404141eb92de2ff20d7c627135903b645b8be281b71b0441b40bb97ca02ee46d80bb87f602ee5f980bb902a10ca010c40f004316f4010cbf700430b4c010c021017707ac05dcbf5017701f405dc3690b3102de35e86d68043008405bc5bd081d023672b808d84463952010c2d300431244010c021011b103c046c78b011b2fcc046c08d016f2fa405bc581045102365f3808d85a60236055808d8cca023636d8bea807727e433b402185a600865fe802197ee0086010803b8076023639d808d8a4a02363f6805680771e2c01dcbf300772fdc01dca030077)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2165f38085815602161498085898602161e28085804202160cd808597d2021612c8085810a02ee1b880bb96a202ee46a80bb8c4e02ee21184f2810b2f9c042c00f010b02ac042c293010b0964042c177010b1cec042c40f010b1724042c657010b2f84042c157010b0b6c042c5ab010b01ec042c263010b03b4042cbf5010b171c042c3c5010b0084042c8f9010b01bc042cb8d010b0844042cb5d010b2fcc042c4a1010b040c042c871010b0a2c042c0d9010b0a64042c2a308f501be5be806f95aa071202bc18100af11f41fa400f801e103a017cac3005f2064017c6c91051003e5c0800f805e003e2c2800f8176003e5f2800f896a003e5f9800f896e003e501800f8636003e5f3800f902a003e007805782ee015e02b806f96aa01be099806f804201be0bb806f89ea01be3d9806f97fa01be0b48430801f2f9c007c0bb001f00bc007cbe5001f01bc007c4b5001f2fcc007ca03001f2054007c89f001f02ac007c4b7001f1614007cb55001f108c007c31b001f2fa4007c133001f003c042c021010b2614042c90d010b2e04042cb87010b096c042c24f010b2d74042c6bd010b2ff4042c4f3010b1344042c4cb010b0a64042c425010b07ac042c107010b0254042c7390f8101be05d806f8e6e1492017c00f005f02ec017cbe5005f0084017c151005f01bc017c177005f0214017c6a5005f2574017c99f005f147c017c063005f00bc06bcbf501af08ec06bc06701af220c06bc17501af2fcc06bc38701af012c06bc16f01af2fa406bc1c70419021605d80858e6e1492037cbe700df2f94037c15100df035c037c00f00df02ec037c02100df06cc037c6a500df2574037c6df00df267c037c51f00df2fd4037c24300df08ec037c52500df2b54037c6db00df016c037c06700df2ff4037c21300df08c4037c06f010b02ac042c887010b0fec042c293010b02140a5c3b50297014c0a5c42102971f5c0a5c7e7029708240a5c14b03d31e640f4c22503d300dc0f4c1e503d307a41134231884a08c6504824880df2f9c037cbe500df2fa4037c00f00df02ec037c15100df2e1c037c6bd00df1b6c037cbfd00df0084037c6a500df2574037c51f00df08ec037c06700df01bc118c2430463016c118c06304631094118c0ab04631a44118c90d04630fec118c0cd0463041c118cbff04630824118c09504630c5c118c29f04631f04118c85f07e506ce39b85248337221c23a415182a2066e3f6819a833f1d040cfc89f0ffd066e29280ba82a311dc0a8cbf502a32f940a8c02102a305440cdc1770337066c0cfc24f033f2b3c0cfc91b033f21743ab419b8a4a02ea0a8c00f02a302ec0a8c47702a32fd40a8cbe502a300840a8cbe702a3066c0a8c24f02a32b3c0a8c98702a3246c0a8c85d02a3251c0a8c3d702a32fa40a8c19f02a30d240a8c20902a306cc0a8cbe902a302ec0a8c42502a325340a8cbe702a302ac0a8c47702a32fd40a8cb8702a31af40a8c15104632f9c118c0ab04630084118c43d04631e74118c10704632434118c25b04630a5c118c48b03a906ce5ae8b86833f1a940cfc19f036713fc344419f97fa067e5ae8b868337149405d416997d205a627f8169899605a62f081698bea05a612c816981c60ae206bc00f01af02ec06bc02101af2f9c06bc0d702d305a40cdc24f03371cdc0cdc24303371b6c0cdcbfd0337181c0cdc053033702ac14941698a4a02ea06bc0d702d32f9c0b4c00f02d302ec0b4cbe502d300840b4c47702d3203c0b4cbf502d305a40cdc24f033721740cdc76f03372fcc0cdc19b033f2b0c0cfc6a5033f150c0cfc607033f13fc0cfc2b5033f1e4c0cfc819033f1b240cfcbe9033f2c8c0cfc88716ad066e5fe819b96ba19220b4c64517cd035e5f380d7801e035e05d80d78042035e06b816982d2066e5fe819b8156066e149819b8336067e127819f8e6e067e121819f80a6181a0cdcbe7033702ac13940d797ce035e2a180d78176035e00780d78042035e0cd80d7833e035e12780d795ae035e56780d78a6e035e06b81b397fa06ce40681b391aa06ce5a0858a81af2f9406bc00f01af02ec06bc19b01af11dc06bcbf501af067c06bcacf01af01c406bc24f01af008406bc53701af0f5c06bcbe901af15d406bcbe701af150c06bc58f01af144406bc62701ad067e3228be683372f9c0cdc61f033719145f340d797ce035e00780d7928e035e05580d7849e035e23b80d797ea035e2c380d78a8a035e5f280d78042035e40080d786e2035e0bb80d7968e035e5a480d7875e035e0e180d7820e035e06680d7833e035e02680d797e6035e06b819b818e066e19c819b887a066e1d4819b8462066e13d819b884a066e218819b8a1e0eaa0c1c0ab052505a65ae864881af2ff406bcb5d0c9102ee05d80d782ea2fb2027c293009f013c10440bb80420caa01cc81117f9003e5f3800f97d6003e0078039807202ee44380bb97d202ee055866481131cec4004039801e00e65f58039804200e60d98039911a00e62708be8801f2f9c007c00f00732fa401ccbeb007302ac332400f8112003e39b800f97d6003e5f3800f97ca003e167800f8156003e0d9800f8872003e137800f8112003e010800f8072003e407800f881e003e168800f81ae003e269800f8176003e5a9800f9076003e505800f82e6003e0b7800f8846) (ReplayFast.packedGroup 6 0x16b206cc5cd01b30b5c1214039807203620abc67f01b1054629086e2829726cc347413789ce11fa099c24f02672b34099c6df0f1d046e366811b8bc2046e0c9828a80bf082402fc7e700bf017c232411597da045644f87ae81b30fa406cc49109bd033e5b28b828147165c051c25f01470984051400f9792003a064ca0b0b9d003e0078be481832d8c18140a381820a0a037cbed00df1cec3ff4021819200860678944801f103c007c0d9001f2fac007c06f001f028c007c88d001f2f9c007c00f0043008408ac541022b152408ac631022b231408acbfd022b165c08ac11502370bdc08dc83f023713cc08dc39b023704dc21c411597ce04560108115801e0456037811581460456446811581b2045650481158a8204563188115918a04565f5811597fa045608a811b8b2e046e2a5811b97da046e3ff811b97fa046e010811b97ce046e313811b928a046e409811b8e721efa08ac177022b1d0419840d981b2045608d84ce81b301bc06cc0a301b3223406cc95b01b305d406cc0a301b32f9c06cc00f01b3150406cc06f01b3231406cc88d01b3282406cc81501b3008406cc0d9022b276c08ac77d022b03ec08ac1150267013c099c0f70fcd04565fe81158a92045626581158a62045621287b281b3103c06cc00f01b313ac06cc46701b32f8406cc06f01b3028c06cc88d01b31ca406cca0901b3008406cc81501b3036408ac177022b0454099c42b026710943d9411597ea045621981c881b301bc06cc0a301b3282406ccbe701b3003c06cc54901b313ac06cc24301b3008406cc77d01b3045406cc0d90267014c0c141158a820456446811585c604565f981159412045640a843281f7203c2f340a3814603ee5f680fb801e03ee0ba877c81472fa4051c0a301f716345f540a3881e028e5f480a380de028e44f80a397ce028e00780a38a82028e31880a39412028e40a80a38a92028e3a080a38042028e48680a38fce028e10480a381f6028e2f080a3852e028e4df80a391a2010a037c0a300df05d4037cbed00df2f9c037c00f00df02ac037c06f022b2fac08ac439022b008408ac4c3022b103c08ac411022b152408acbe9022b221c08ac1af022b0ff408ac8d9022b18a408ac1150267280c099cbf30f1504565a88115884613ca05dc5930fcd028e01080a38656028e5f380a38156028e1fd80a380de028e00780a38176028e5f580a397ce028e05580a38986028e20880a397d2028e2d880a381462ff206cc88701b3150406cc81501b316c406cc53917f902ee5f380bb815602ee1fd80bb801e02ee03780bb97d602ee21c80bb804202ee26180bb881e02ee14980bb882202ee2a480bb97d202ee44380bb863602ee2d880bb902a02ee5a880bb97fa02ee21180bb8b2e02ee05d80d98996036627980d98c4e036616280d98ffe036629b80d98e7603662e281568177164c3f3406f804201be03780bb97da02ee0ba832a810b00fc18c406f97ce01be055806f80de0216505808587f60216501808582ee02160ba808597e602162f8808597ce02160558085870e02165f48085809602161498085853a021625a820c80df01bc042cbe9010b221c042cbe7010b02ac042c00f010b0084042c4c3010b103c042c4d3010b1524042c5c7010b2054042c5b1010b2ff4042c139010b14dc042c4cb009d01be037808597ce02160ba808580ba02160078085907e02163ca8b8c80df003c037c06f010b0e1c042cbe9010b021405dc0bb01b3203c06cc0d9022b234408acbe7022b02ac08ac6cd022b008408ac40f022b0a4c08ac549022b152c08ac5c7022b16d408ac25b01ad03665f480d8820710942af40d9901e03665f380d9801e036605580d98d9a036601080d9881e036614980d9860a03662a480d98a9603662e380d98b6a036613180d984b6036606680d985de035e5fe80d789a2035e26580d7884a035e0f580d78e721022066cb7d0dcd02ee03780bb870e02ee5f480bb900202ee46880bb8c4e02ee5fe80bb97ce02ee00780bb815602ee36680bb804202ee26180bb881e02ee14980bb8a9202ee2e380bb8b6a02ee05d80cd8182033626580cd8d06033629980cd83d6033621280cd88a6102205dc0bb019b164c066c38909e502ee5aa80bb884613ca042c06f010b1e2c042c99f010b2fcc042c4a917e901be0378085810a02ee05d80cd881e033640780cd91fa03365f380cd801e03360bb80cd8e76033605580cd804203362a080cd8a9203362e380cd8b92033640a80cd90ca03362d580cd82ae033600a80cd809e033629b80cd8056033626580cd97fa03365ae80cd8b6203365f480cd819a035e17780d78a06035e3ee80d78222035e08a87fa8177021405dcbe7017702ac05dc19b01770dc405dc8d501772fa405dc62701771b3405dc40f01772f9c05dc00f0177008405dc5410177152405dc5b501772d4405dc42309e5021603780858e7602160bb8085910e02165f48085881e0216007808597ce021605580858b9202162d58085852602162cd80858e4e02165f08085809602165f9808580fa15da037c73b00df05dc037cbe700df02ac037c00f00df0084037c40f00df0f14037c0ed00df0a4c037c5c700df1724037cbf500df098c037c15700df0b6c037c08500df2414037c8fd00df2054037c06f01770b440624085801e021620780858b6a)) (q (ReplayFast.packedGroup 6 0x3c0dacbcb036b224c0dacbf3036b234c0daca03036b14640dac56d036b0ed40dac7c1036b07d40dac99f036b2fd40dacac1036b1c340dac7b5036b1d3c0dac159036b00140dacb87036b11140f4409397e6024e04981b4837f2e040dfcb8d037f13ac0dbc4050b9906d60c38bf6832f07141214187933e061e29281878422149a049c00f01272f2c049c89301272fcc049c8d301270174049c24f0127061c049c1c301271bf4049c48901270ed4049c4b701272f94049c24301270c74049c7e7012708ec049c20901270a54049c1c50127118c049c99f01272554049c53701272f84049c8ff012700dc049c07b01270124049c8050127059c049cbf501271094049c923012706fc049c47f01272b04049c42101271ef4049c7b10127024c0cbc70d032f09740cbc1fb032f0d4c0cbc661032f065c0dac1b7036b06d40e4c35503931b040e4c2850393079c0e4c22d039321b40f241c383862f920e2c05b038b14dc0e2c49b038b129c10741c3849e070e11d81c380f6070e4cf81c38202070e47f81c3863a070e00781c397ee070e5fa81c39582070e5f081c39246070e12781c39796070e44981c391a6070e50181c38a32070e2b681c381b6070e1da81c38f82070e3d581c38e1a070e0fa88ba830f003c0c3cbcb030f224c0c3c8db17ed017602e832a8233224c08cc5010233012c08cc4b70fcd017602e8be4812b05645f0405d801e017602e8095844a025608c8095846202565fb8095912602560e4809597e602565c08095971a02562e38095847e02565f58095812a061e28c8187863a061e138818792ba061e0e181878476061e5f0818797ea061e212818780f6061e328818781b6061e3d181878456061e31b8187844e061e5f48187830e07160e282378e4608de505894c844f2084113c2270925025602e8095844a02560e4809597e6025608c8095846202565fb8095970202565c68095847e02565f580958b8e025612a80958496025611b809597ea025604a825f9416097e209825f935e097e4a6884684ab003c12ac1a9066d08de0078237912608de11b81c4849701f411d423f8b8e08fe5fb823f801e08fe449823f844a08fe5b1823f96ca08fe125823f830a08fe40a823f96a208fe11f82558856095618e825587920956285825597c209565fa825581b6202a125c2d3113908fe5fb823f801e08fe449823f87da08fe412823f8f8e08fe3e4823f8a1a08fe641823f8726253211bcbf7046f251c11bc741046f140411bca09046f2c4c3d941c58096040208cc24f02332fdc08cc00f0233224c08cc05d0233089408cc1c902332fcc08cc24b0233025408cca0b0233205408cc3b5023304640e2c737038b071411bcbeb046f0e1411bc9c5046f104c42341c5844a071600781c59126071640a81c5849e07161c281c584e207164e281c597ea071628681c5904a108208cc00f0233224c08cc05d0233089408ccbf70233092c08cca0b023308dc08cc3b502332d4408cc4890233025408cc24f0233072408ccbf30233172408cc27502332e1c08cc28d02331af408cc25502332fac08cc1c502332b3408ccb070233046411fcbf5047f1f0411fc94d047f06a411fc23f04bf2e4412fc25304bf122c12fc2d505d1071600781c5970e071613a81c59126071640a81c5863a07164ae81c597c207160e2850a8233003c08cc89302332b3408ccb0902332fd408cc4bd023310f408cc2530233046424e4255801e095602e8255844a09562e4825584ea095612782559126095641282558f920956386825597c2095603a823a8497093c125c00f0497224c125c22504970724125cbf304971cdc125c1c30497012c080424999061f1a112cbc917ed072619581c980ba07260e48225844a08c62e48b80839301740e4c2250393093c0e4c05d039317240e4c275039307245c34227964a089e4108284842301d4108cbe1042301ec10841b9958206e600781b997ca06e629d81b997c206e649181b9844e06e638681b98f6a06e63e481b98e2206e649a81b8844f2a0c12a41b997c206e656081b9884206e638681b9837218fa112c00f044b224c112c8d3044b2fdc112ca03044b236c112c815044b0ed4112c95d044b1094112c94d044b1f04112c5ab044b07d4112c07b044b1cfc112c07d044b01d4112cbf5044b2f840f5cac103d71c340f5c92303d71eac3a741e9801e07a608381e98f3a07a65f481e9964607a621081e9903e07a629d81e98f8e07a635987c88393003c0e4c8930393234c0e4cbf70393280c0e4c81503930ed40e4c31d039315b40e4cbe103931f040e2c70d038b05643da41bf97ea06fe5f081bf924606fe00781bf849e06fe56081bf847606fe47881bf8e1a06fe03d81bf8f7a06fe3d881bf870206fe0cb81bf845606fe0fd874c833706fc5f2405d801e017601a805d97ee01765e4805d970201765fb805d97920176007805d806a0176127805d80ba066e5f6819b84ea066e5c3819b833607165f9878a83872fdc0e1ca090387205427641b397ee06ce1fd81b3896a06ce27681c28337003c0cdc89303372fdc0cdca030337234c0cdcbe5033720540cdc3b503370c740cdcbe1033715b40cdc7e7033708ec0cdc70d03371f040cdc04d033705641c0400f801e2fda0c9cbb50495060e5df82288303132c0c0c5330303135c34f416997ae) (q (ReplayFast.packedGroup 6 0x3ee49788528043003c010c0a90043224c010cacf0043203c010cbd100430afc010c31f00430fc4010c02101f703ec0accbf702b3236c0acc2a702b32fcc0acc97f02b3231c0acc10102b3282c0acc48902b30ed40acca8902b311b40accbe502b31fdc0acc44b0f3d03ee00780fb8e2a03ee38980fb8fee03ee451885280432f44010c80f004302a4010c00f00430c7c010c6270043224c010c3f100430afc010cacf00432fac010c0fb00432fdc010c8db00430a9c010cbf30043231c010cb8100432e34010c6bd00430554010c159004325fc010c021030f0f8c0a0c141030d00862458020828305040c9c23305cd061e5c681878d7a061e2d581878466061e11c8187925e061e1758187823205f614087c882b30c7c0acc2bf02b303440accb9702b310740acca4102b32c5c0acc593020105560078155806605562e1815590a605562d58155846624ba07dcbeb01f7003c07dc71301f703ec0aac68b10a503ee38a80fb8c3603ee3758b8c8153003c054c0a901f71de407dcbe501f72f8407dc4b107fd02a605480fb81f6055630583688153003c054c0a902ab2fa40aac0fb02ab203c0aacbd102ab12340aac60117f902a607d80a9959e02a65e880a9815205560aa81598c060566305835e82ab02a40aac15502b303ec0acc80f02b32f440acc4c902b32ff40acc5fb06d102a607d80a98c1e02a600780a997a202a60aa80a9901e02a65f580a9885a02a607d80a9806602a631780a9815205665fb8159959e0566153815987de05661f881598e7605660c3815982b205f6083817d85d605f6069817d846605f61f1879e82ab224c00740a98152055607d8155959e05560aa817d8c0605f6305817d83262ff20aac0a902ab03ec0aac15502fb23440bec60117f90556007815597a20556407831e81530554054c0a917d105662d7899282ab003c0aac87d118d02a65fb80a981f602a656780a9815205565fe81558bf61e7a054c0a902ab183c07d40a981f602a640780a997a202a600780a9891a02a60aa80a98c4e02a605481598b860da2054cbeb015330d4054c0fb015300cc054cacf0153203c054c17d015105560078155901e05565e8831e815302a40aac35917d102a6054815597c20556056815597d6055628981558c6605564ca81558c360556119815481f7003c07dc89301f7203c07dcbd101f70dfc07dcbe501f703ec0acc00f02b305640dac6fb036b231c0dacbe1036b087c0dacbf3036b2fdc0dac577036b01f40dac1ad036b16ac0dac265036b1c4420f41ad888e0da20accbd102b32fdc0acc9d102b31d040acc37b02b3189c19b40fb97ca03ee07d81598836056620e8159918e05665fb815997e60566091815997e605660d6815997c205662bb815981da0da207dc15901f72f4407dcbf701f7274407dc74101f711ac07dc0fb036b2ff40dac48117d106b603a81ad815206b60ad81ad8b5606b6070872082b32fac0accacf02b310640acc41b02b310740acc41502b31dc40accbf702b305645f94187959e061e20d818797e6061e37e81878832061e20a81878ee2061e5fb8159824605661578159936a056604f81598152056639f8159860205662bb8be08183178c060cbf301831074060c8c701830fb4060c121018303045fa412397a2048e5fb8123936a2532084c09102130424091c12302b3116c5f9412394062fda084c0910213116c084c00f0213224c084cbd102132fcc084cbe5021326dc084c7e702130f4c084c0850c71036e4058b8681230cac02ec09100bb017406dcbf701b72f9406dc00f01b7149406dc51901b710ac06dc4eb01b7109406dc23b01b71cfc06dcbf301b7012c3f340919796024604880db97e61e2a048c00f0123224c048c8db17ed0176007805d9126017602e8091815e024605580918f6a02463e38091835a02464cf809197ea024656080918122036e3c58bf281231b24048c83b17ed0176195805d80ba024608480918122036a08ccb81023306dc5c640db979606fa048cbe50123003c048c09101b7036c08ccbf302332fdc08c40db849e036e00780db8122036e5e580db9126036e17180db941e036a084c09102132f2c084c00f02130424091cb8102472fdc091c5cb02471d04091ca090247174406d4109812204260078109849e04260848123959a048e42c8bf482132fdc084ca0901b72f2c06dc89301b7122406dc4b709d9024e5e581be8043008408440918f1602465f980918122024e5fb818681232f94048c24f0123024c048c00f01232f2c048c89301232fcc048c8d301230c74048cbe1012306d4048c6fd01231224048c3b501232554048c09101b72fdc06dc42501b71bf406dc00f01b7173c06dc73b01b71f0406dc5ab01b707d406dc07b01b701f406dc1eb17e902462128091849e024618e809197c202465e58091801e024644980918122036e5fb80db8f82036e4cf80db97ea036e56080db81b6048e21081238e1a048e3da81238f92048e37c812382b2048e4128123903e048e2248123970e048e5f5812397fa048e2dc81238d16048a0dacbf7036b06d40dcc24f0373024c0dcc00f03732f2c0dcc89303732fcc0dcc8d30373280c0dcc519037315b40dcc1c503732fd40dcc101037323fc0dc41c59796071603e81c3929a16aa0dacbf7036b093c0dac31d036b2f840dac093036b) (ReplayFast.packedGroup 6 0x16ac07cc73b01f319d407cc6b901f3099439240e5801e03965f480e597ee03965e980e59416039620d80e5882a03963b880e5929a03965f980e5817e03962bb80e581ca03e62ae80f997fa03e6054815281cb2fdc072cbd301cb282c072c94d01cb003c072c11901cb231c072c62701cb039c072c19b01cb1454072c0e50575005600780158042005611d801582320056463801597ca0056258801597d2005609280158a5e005621280158c4e00565fb801597a60056492801591a200565fe801581ce00562c8801582fa00562b3801581c600560698015818e00561fd8015805a00564a6801481cf003c073c11901cf231c073cbe501cf12c4073cbf701cf2f4c073ca0b01cf1064073c41501cf2534073c19501cf039c07cc0f90fcd06e65f281b989620ffa02dc69100b7016c12141b797ea06de03d81b787ee06de49986e8836b01f40dacbf5036b10840dac28d036b19640dac27f171904de2a18136835b1af40d6c629170d00b6297802d8a6e00b6016883881a7034c0d6c0c3035b22fc0d6c1d5127d066e2d5819b801e066e20c819b882a066e0ca819b87c6066e21e893e832b2fa40cac79d032b0a0c0cac5e5032b0c543e44193849e064e2758524830f282c0c3c41b0ba505f62f2817d82fa0aea0bfcbe102ff1aac0bfc85302ff068c321415d89d614220acc4ef0709055603e815597ea0556560821082872fcc0a1c04502870cf42ce414197ca050601f8141806a050648b8141894e2632049cbeb0127246c049c531012714bc049c093028305fc0a0c5070283139c0a0c997051504665f281198ef20466387856682132f94084c7e702131d24084c6df0213011c07dc19b01f7017c07dc4e70a6d02b62ae80ad861a0aea010c00f0043224c010409f815a027a010cbd100432fdc010c02101f7236c07dcbf30f1500865e88021804203ee0bb80fb97ee03ee22d80fb97e603ee4da80fb94060dca060c1950ffd00865fb802197a2008601080c191b603063c58bf280432fdc010c45b00432fcc010c0210183030407dcbd101f71cdc07dc96501f708ec07dc5c1170103060108108817f1b041f040b986121d3a056c0ad0173110c2d540b7847602de2738396813f0c0404fc633013f027c0ad40a983aa02a63e080a980061122050cb631711024e35e80938b2e2e22047c00f011f0dc4047c48d0115020e00780838f6a020e42980838156020e131829480432f44010c00f00432b3c010c0a90043224c010c02101071d8c041c083011f2fdc047c8db011f2fcc047c08f01270284049c3ed01272d8c5c6408f801e023e010808f8ef2023e5f0808f97ca023e5e8808f8152023e449808f97ee023e46d808f97e6023e022808f8106023e3b1808f901e023e1f8808f854e023e463808f81820402041c00f01070084041c77901072f84041cbe501071d8c041c0a90107224c041cbd101072fdc041c8db01072fcc041c0450107020c047c08f01270484049cbf501270c0c049c9af01270284049c3ed0127024c05bc1bd0b29028600780a19416028650486f08127003c049c779012701d45f0408f801e023e44988c68107003c041c02101071de4041cbe101072f94041cbd1010702a4041c89301072fdc041c8db01072fcc041c04501072fac041cacf0107203c041c3f101070a9c041c4bd01071e7c041cb8d0107231c041c0a101070484041cbe901072fd4041c9af0107023c041c40d010709fc041c5950107193c041c34711410086007802191260086407802197a200861bf8021801e00865e88021959e008605480218042020e5fb80838106024e04980b7912602de46d80b797e602de40780b7817202de05b80bf835a02fe3cf80bf971a02fe5fa80bf888a02fe21f80bf96c602fe23480bf92fe02fe05f80fb8fee03ee03d80fb91ce056a05fc7cd017f22cc05fc3ed017f1f2405fca0b0a9d02de05c80b7812602de05b85aa8173020c05ccbf70173003c05cc89301732b3c05cc80f01732f4405cc86f017302e405fc0fb0fed02de00780b797a202de56780b7804202de5fb80b7810602de05b80bf912602fe40780bf80f602fe03e80bf847202fe3fb80bf97ea02fe23b80bf860602fe08c80bf916613f205bc2ef016f25ec3cf4093801e024e44988c681072f44041c00f0107224c041c80f01070dfc041c14301070084041c00f01072fac041c1a901072f44041c89301072fdc041cacf0107203c041c79f01072e34041c6bd010702fc041c0b70107020c049c0b90127186c049c2e70127051404940b997a202e600780b9815202e644980b997ee02e646d80b997e602e638b80b98cea02e633e80b98f6a02e65fa80b981722f92049c00f0127224c049c61b012724bc049c2eb01271f24049c2810125020e5f580838066020e2e18083810605062de81418f6a05060ae814185aa0a5205fcbd1017f003c05fc0a9017f2b3c05fcbeb017f050c05fcbf7017f2e3405fc6bd017f1e7c05fc021017f06a405fc893017f236c05fcbf3017f055405fc141017f16ac05fc3e3017f111c05fcbf5017f11a405fc97f017d05065c681418d7a05060a0800e8287003c0a1c893118d03ee4558b8c816f008405bc00f016f2fac05bc1a9016f2b3c05bc80f016f2f4405bc07b016f01f405bc143016f186c05bcbf5016f02dc1734083801e020e01980838106)))) (q (q (ReplayFast.packedGroup 6 0x3d607380f581de03d608680f5820e03d6183866081df031c02f40e7815e039e05587b481cb2fac072c00f01cb1d9c072c10901cb0824072c57b01cb031c072c11101cb0a7c072c5d701cb05b4072ca330bbd038e46880e397d6038e31380e397d2038e2c880e39406038e07080e382fa038e28a80e3818e0af2070c76701c31f9c070c6c9131502b631380ad97d202b65f280ad896202b629b80ad8a5e02b603180ad8aba02b629f80ad8a2202b62c880ad8f1e02b634880ad82fa02b62a180ad8bba0922054c01501532f94054c62701530744054cbf7015301f4054cbf5015301d4054cbe10153019c054c021015312c4054c52f015300ac054c42501532f4c054c00f0153282c054c41b01531064054c41501530edc054c18701532534054cbf3015305dc054c8fd015302fc054c06901532ff4054c8d501531124054cb9901532fac054c00301532e1c054c28301531c8c054c0f5040101a629b80698a5e01a6031806997ca01a62888069840201a65ff806988b201a204ec07d01dd01a601b806981d201a6016806982da01a6089810e802b2fdc00ac193002b2fdc00acbd3002b003c00ac01500d30ff4034c02100d32f94034c4b100d314bc034c42500d301a404ec23b013b231c04ec119013b02a404ecbfd013b02b404ec917013b2f8404ec0f9013b038404ec461013b111c04ec0bf013b2e1c04ecb5b013b0f7c04ec821013903865fb80e197a6038601080e18aee03865f980e1883606ca056c0a9015b2ff4056c00f015b0084056cbe5015b12c4056c015015b08ec056c119015b14bc056c425015b2fdc056cbd3015b0ff4056c7b5015b1be4056c45b015b2fcc056c0ad01c303e4070c6c101c315dc070c44701c30f7c070c1db0ced02b65f280ad896202b65f080ad807e1f9a054c0a9015b2fac056c021015b2f94056c4b1015b0054056c23b015b231c056c52f015b14dc056cbf7015b2f4c056c3fd015b1444056c063015b2f94056c151015b1694056c037015b011c056c7a5015b056c056c37d125902a601080a997ca02a625880a9802a02a611d80a98a5e02a621280a988b602a65f980a9815202b60708bfc81530084054cbe5015312c4054c015015301a4054c23b0153003c054c1190153245c054cbe101532fdc054cbd301530ff4054c81d0153214c054c45b01532fcc054c57701531b04054c6ab01531ae4054c8c7015314bc054c425015314dc054c4ff01530824054c5ab0153003c054c81d0153111c054cb8701531f54054cb65015302a4056c5b7015b0a14056c7c1015b07d4056c1f910f502a634280a9800e01aa034c02100d32f94034c4b100d314bc034c42500d32fdc034cbd300d3003c034c01500d30ff4034cbe900d308ec034c8c700d301a4054cbeb015324e4054c7ff01531e94054c741015316ac054c45b0153034c054cbf30153042c054c107015300fc054ca0b01531054054cbe1015302fc054c577015302a4056c1d5015b2ff4056c269015901a60108069847601a65f28069896201a62978069884a01a600a806980d2038e23080e197ee03865e980e196ba038618180e197ea038604b80e1918e03861fe80e19406070a04bc447003101a611d8069918e01a65f28069804201a6258806997d201a609280698a6e01a6297806980c601a6212806997ee01a65e98069802a01a61fe806997fa01a607280698a2201a62ae806997c201a624080698ffe01a63d280698e8201a62d5806982b601a622d806981a601a6070806997e601a60858069820e01a603480978aee025e023809781ce025e0ea8097862e045a00acbf7002b064c00ac015012f05dc04bc021012f2f9404bc4b1012f14bc04bcbf7012f2f4c04bc567012f012c04bcbf3012f280c3ab4015804200565f280158962005600a809791b2025e5fe809781ca025e5f08097801e025e465809797d6025e1098097816e025e46380978232025e2978097884a025e313809797ee025e5e9809781c6025e07c8097835a025e04b81278ab6049e09381458d7205160a281538bb6214a093cbf7024f2f4c093c021024f2f94093cbeb024f2ff4093c213024f02dc093c8c7024f0f8c093c477024f027c5fa409797fa025e5e98097928a025e2c880978462025e04b812787f6049e56e8127929a049e3e0812797ea049e22a82b281cb1a4c5f240e397ca038e01080e38962038e00a80e39196038e5f580e391b2038e5fe80e38426038e05b80e3918e038e29780e3884a038e5fb80e397a6038e50580e38ee2038e4a6815a802b008400acbe5002b12c400ac52f002b14dc00ac063002b109400ac627002b2fdc00acbd3002b003c00acbe9002b06e400acbe1002b08ec00ac119002b0054071cbeb01c70394071c0e3024f158c093c55d024f2ff4093c8df024f1454093c19b024f05dc093c37f024f05bc093c173024f080c093c1c7024f0474093c45b024f2fcc093c12702a719d40a9c6b902a725340a9c6d102a718d40a9c61302a7155c2db4127801e049e05f81278aee049e09381538006054e0ea81528337231c0cdcbf703372f4c0cdc021033703e40cdc0d30337041c0cdc10d033713b40cdc04b0971038e00780e38232038e5f480e397ca038e25880e397ee038e5e980e38b22038e0be80e381a6038e07c80e381c6159a07cc00f01f3231c07ccbf701f3) (ReplayFast.packedGroup 6 0x1e4c043c21d010d027e036809f97ea267a036cbf700db0054036c19300db2fa4036c60100db2ff4036cc6d00db1824036c03300db2f4c036c47700db1b6c036cb8700db2fac036cb5b00db0ffc036cbe100db159c036c78b00db1d44036c23b00db23fc036cbf300db100c036c07b00db0f84036c92300db0bb4036c42900db068c036c7c700db02ac036c25700db150c14a4069878601b2033c07d00cf0ff4033c7a5013d00ae5ac802b95820d0200acbf7002b064c00ac02b002b0054033cbf700cf06e4033cbe100b701f402dc5770de900ae010802b97ca00ae258802b8a5e00ae212802b8a6e00ae00a802b97ee00ae5e9802b80ea00ae03e802b97c200ae0db802b815200ae056802b80d200ae05e802b97fa00ae58e802b8056016e07a805b80fa016e5fa805b80ea016e5f0805b80f6016e5f2805b8962016e007805b8e7e016e05f805b9582016e02d806797c2019e05f806797fa019e5f280678962019e10480678cb6019e21a806782fe019e2bd827880b72ff402dc76700b71c3402dc20900b715ec02dc79b00b719a402dc44d0ff100ae5f2802b896200ae5fe802b87fa00ae03e802b97ea00ae03a802b97c200ae297802b836e00ae033802b8a6e00ae031802b8056016e212805b81d2016e5f5805b9272016e4e9805b88b6016e5f9805b8e7e016e560805b801e016e501805b81c2016e073805b820e016a05ec069017b2f9405ec021017b12c405ec015017b02a405ec0ad017b2fdc05ec075017b2f8405ec52f017b01f405ec1b7017b2fd405ec537017b018c05ec02b017b109405ec213017b144405ec201017b1e2c05ec209017b090c05ec037017b2fcc05ec049017b1cfc05ecac1017b01ac05ec0bd018f0794063c1ef018f0c8411140bd802a02f603e80bd97ea02f65fb80bd8e7e02f656080bd97a602f600780bd87fa02f603a80bd97c202f603380bd97ca02f625880bd81de02f624080bd940602f607080bd833e02f6073810680d32fdc034cbd300d3003c034cbe500d30084034c4b100d30054034c0a900d302b4034c3fd00d301f4034cbf500d301d4034cbe100d314bc034c1b700d3019c034c53700d3018c034c02b00d31094034c41b00d31064034c41500d30edc034c22300d32fcc034c3db00d30f64034c73f00d302fc034c92300d30d5c034c1e700d32b04034c35300d301a405ecbfd017b112405ec821017b1aac05ec7c7017b1b7c05ec1370f1d01a629b806997ca01a610980698a2201a603480bd840202f610480bd848602f601b80bd80d602f602481e4815b2fdc056c07d015b2fd4056c075015b2f84056c021015b14bc056c1b7015b019c056c537015b018c056c02b015b1094056cbe5015b2f4c056c627015b232c056c1ad015b2364056cbeb015b2ff4056c213015b14fc056c511015b0804056c0fb015b1e2c056c209015b00dc056c111015b2fcc056c997015b175c056c73f015b0a84056cac1015b01ac056c1e5015b07bc056c321044502a65fb80a9802a02a603e80a997ea02a603a80a997c202a601080a997ca02a625880a98a5e02a60db80a980ce02a629b80a980c602a601580a9884a02a603d80a997a602a65f480a9815202b61fe80ad815a02f607180bd97fa02f607480bd97d602f649c80bd8ffe02f63a080bd817a031e07380c7820e03ba05ecbeb017b2fa405ec00f017b320c05ec109017b031c05ec30b017b041c05ec0e5017b02ac05e40e997fa03a61fe80e980fa03a65fa80e980ea03a65f080e980ce03a65f280e9896203a600780e9803203a65ae80e9971a03a6074810b81ce042e085810d8cd204362bd810d81de043611a810d860e041a085c00f02170064085c42302171644085c99b02172c64085c825036903a65fe80e98ece03a609980e98af603a629e80e98cde1642071c0ad01c72fdc071cbd301c7003c071c0a901c70ff4071cbe501c70084071c4b101c72fa4071c12501c70054071c06701c714dc071c52f01c7018c071c02b01c71204071c55d01c714fc071c51101c703bc071c59101c71e3c071cbff01c7067c071c10701c7150c071c31701c702bc05ec5e50f8d02b65fb80ad97a602b600780ad815202b61fe80ad97d202b600a80ad80fa02b65fa80ad80ea02b65f080ad80ce02b601080ad97ca02b625880ad8a6e02b629780ad80c602b601580ad884a02b650580ad883602b620c80ad882a02b61db80ad929a02b65f980ad817e02b603480ad97fa02b651980ad889202b605680bd97d602f63b880bd8fce02f608480bd81d2121a056c003015b0a0c056c3fd015b003c056c019015b209c056c43f015b1434056c0ab017901a609280698a6e01a6297806980c601a6288806980d202b618b8bfe81532f94054c021015312c4054cbe901530494054cbf701530054054c07d015301d4054cbe1015314bc054c1b70153019c054c5370153018c054c02b01531094054c00f015302a4056c0ad01c72ff4071c0e3021705bc085cbff032d038e46880e38c4e038e5f480e3802a038e03e80e397ea038e03a80e397c2038e03380e380f6038e01080e397ca038e25880e397ee038e5e980e381ca038e07180f597e6116a071c01501c701f4071cbf501c701d4071cbe101c7019c071cbe501c712c4071cbf701c7003c071c73f01c72b0407140e597ca039600780e581ca)) (q (ReplayFast.packedGroup 6 0xb6547802d80da00b6016806f849e01be2748b80805b2fdc016cbd3005b0084016c56d005b2534016c253005b0474016c111005901b65f5806d919601b640e806d88da01b6247806d8332214a017cbe5005f00ac017c00f005f0054017c067005f1f24017c81f005f1ed4017c069005f016c017cbf7005f2f4c017c021005f1464017c06d005f111c017c4e9005f09c4017c52f005f2fcc017c425005f234c017ca03005f00bc037c37300df101c037c5e900df02545c6406d903e01b65e9806d80d601b65f9806d879201b648d8b8080d72f4c035ca0300d700bc5c0406980b6267a033c05b00cf00ac033c00f00cf0054033cbf700cf2f4c033c02100cf267c033c8c700cf1de4033cbe500cf2f84033c51900cf0484033c07700cf00fc033cbf300cf007c033c02900cf081c033c22900cf0d34033c0510f89016e015805b801e016e00a805b97ee016e5e9805b97ea016e02d80678606019e23b806780ce01a60358069806601a62fe806990a601a65fe8069904201a2035cbf700d7064c035c05b00d72fdc035cbf500d72b74035cbe500d71c2c035c01500d70084035c00f00d71464035c53700d714bc0a840698b6201a65ad818480cf2fdc033c00f00cf0054033c05b00cf2f94033c51900b9016e5fb805b97ea016e015805b801e016e00a805b8326016e5f2805b8a32016e02d806780ce01a6019806990a601a640f8069886601a611d806997e601a641d806982aa1b22033c01500cf003c033cbf700cf2f94033c51900cf2f4c033c09100cf05dc033c88300cf2fcc219405b97ea016e5fb805b802a016e0c9805b863a016e0338be080572fa4015cbe500570054015c0210057003c015cbf700571464015c02b00b72f4c02dc19300b70ffc02dcbe100b701bc02dc05d00b7016c034c06d00d301ac034c07d00d305dc034c3fd00d305bc034c1af00d301a4038c03300e32184038c52f00e32fcc038c42500e3280c1b9406997ca01a6038806987fe01a6007806990a601a63da80698c5e01a60418069915201a6219806983fa01a61048069806a01a604c806980d2071a03ec00f00fb005403ec8c700fb2fa403ecbe500fb2fdc03ecbd300fb0fec03ec0f900fb2d4403ec43d00fb034c03ec44300fb111c03ec42300fb149403ecb8700fb1fb403ec00100fb1af403ec42d00fb034403ec7af00fb17b403ec09b032901ae036806b804201ae5fb806b97d201ae5f2806b802a01ae007806b8a3201ae1ff806b97c201ae037806b80b601ae02e806b97a601ae23b806b80d601f6223807d806601f607c807d90c201f60bb807d91062fca036c00f00db2fa4036cbe500db0054036cbf700db1464036c06f00db0174036406f933e01be5f4806f97ca01be00a806f801e01be5fb806f8a3201be1ff806f97c201be0c9806f97ea01be0368067801e019e3b380678f16019e11d806797e6019e04e80679076019e56086c880bb24045f2402b97d600ae5f4802b801e00ae00a802b97ee00ae5e9802b97ca00ae28c802b87fe00ae5f0802b80ce00ae073802b80de00ae5fe802b91a200ae5ae802b87fa00ae0f1802b80ba00ae5fa802b80fa00ae04b802b8056021e3da80878172021e35c80ec80bb005402ec00f00bb2fdc02ecbe500bb146402ecbd300bb01ac02ec30300bb00cc02e406f801e01be00a806f81ce01be010806f97ee01be5f2806f8a3201be1ff806f97c201be0c9806f97a601be3e9806f884a01be036806f879201be5f9806f907601be469806f940601be05f806f849a01be4a6806f80de021e355808786e6021e0bb808781da021e06d85e880df003c037c7b500df08d4037c08300df267c037c6c900df00d4037c819014101b600a806d801e01b65fb806d97ca01b628c806d87fe01b65f0806d97a601b65fa806d80d601b6019806d840201b6025806d97e601b62bb806d80ba01b60bb888280d72f94035c3ff00d72f84035c00f00d71ed4035c08300d710cc035c7e700d70824035c03500d72fcc035c8ff00d70734035c47700d70e0409e4067802a019e007806797ee019e5f280678a32019e1ff806797c2019e5f5806797a6019e3bc80678ece019e3c5806797e6019e41d80678d92019e5b180679352019e4cf8bf480570ff4015c5ab00572e34015c61f00dd005600a802b8c0200ae5fe802b8c1e00ae636802b8c1200ae019802b97ee00ae5e9802b801e00ae036802b891a00ae46c802b88b600ae5f9802b87fe00ae2b3802b97c200ae47f802b87c200ae015806780d6019e0338087933e021e16380878232021e3f5808782fe19da035c01500d72fdc035c60100d71824035cbd3059900ae007802b802a00ae019802b8ace00ae47f802b98da00ae1ff802b97c200ae104802b97ee00ae5e9802b8c0200ae5fe802b80da00ae46c802b88b600ae5f9802b832600ae304802b97ea00ae2bb802b8a4a00ae5c3802b805601ae56a806b934e01ae491806b96b601ae035808788de021e41080878476021e429808780f6021e38680878852021e5948087833a21ea036c01500db1804036cbfd00db183c036cc6d00db1824036c03300db2fdc036cbd300db003c036cbe900db064c036c06d010f2fd4043c07d010f2f94043c3ff010f1e2c043cbf3010f027c043c119010f1ed4043c083010f150c043c08b010f023c043c247010f) (q (ReplayFast.packedGroup 6 0x1961c2806580ca01fe2d9807f8e3a01fe5f0807f80f601fe11d807f88ee01fe5fa807f94060d82032c54100cb0054032cbe300cb2fdc032c64900cb000c032c06b00cb183c032c07f00cb023c032c6a500cb1af4032c32500cb1514032c54300cb0194040c8bd0103024c040c081012b175c04ac2e7012b09f404ac281012b118c3b640938a82024e5fb809380d6024e00180938c1e024e04580939702024e1278093811e024e4fc838480cb1504032c01500cb2f8c032cbf700cb1924032c08b00cb2e04032c00300cb01ac032c60f00cb023c032c91b00cb1094032c7c300cb085c032c35100cb093c032c38500cb2fac032c8ad00cb22e4032c38f00cb0194049c1e101272fcc049c5f301271544049cbf51055023e2588be480ff01fc047c583011f022c047c003011f01ac047c60f011f1504047cb81011f246c047c0c917ed01fe001807f8c1e01fe03f808f97ea024a03fc54100ff005403fc06b00ff2e0403fc24f00ff192403fc08b00ff000c03fc60f00ff0cdc03fc62700ff025403fc91d00ff023c03fc60f00ff2f9403fc3a300ff12c403fc63b00ff01fc3ab40958a82025600a809597c60256001809580d602563078095866e02561e0809597d20256324809586c602565c08095849e02560458095910a02565f2809585fa025620580958c7602562cc809597c202561a8887481170054045cbe301171cec5fb406b802a01ae5f1806b80d6022e39d8bf680d71504035c08b00d72fd4035c01500d72f8c035c93100d7093c035cacf00d70d74035c87300d701ec035cbe100d7116c035cbf300d71924035c6ef00d7223c035c6bb00d72fdc035c9b51295000e2a08003802a000e5f180038a86000e04a8003800601ae5fe806b97ca01ae5c0806b8c9201ae43c806b8d7a01ae5ad806b97d601ae04e806b97ea01ae03580998132027e400809f8c4e027e1bc809f8c8225d204ccb0d0133244404cc351013301e404cc8e10ddd01ae035809997ca02662a08099800602665fe809990f202665f580998c92026635e80998a860266313809986f20266320809988020baa035cbe500d70274035cbf500d71504035c00300d72ff4035cbf700d721e4035cbeb00d71924035cb5b00d72e04035c09500d72004035c4b100d7093c035c01500d7150c035c7ed00d70824035c24300d708ec035c18900d70264035c07b00d703cc035c10300d7223c035409d8a82027600a809d97c60276001809d97fa027643c809d97d602765c0809d849e0276324809d97ca027604a809d8a860276045809d88ee0276258809d84860276415809d8e320276447809d8412027604c809d884a02764a6809b83c2252a04cc1890133100404cc161013314d404cc19317ed000e2c0800280ff2fdc03fc9f900ff08ec03fc94b00ff01ec4474003812a000e2a08003802a000e5f180038a8a000e5fb80039702000e32480038d7a000e04c800397ca000e03f80038136000e4a68003813a000e3ff80038f86000e5cd8003842e000e4a280038e72000e0018184813b150404ec015013b2f8c04ecb81013b026c04ecb491299026e212809b961a026e258891a80ff2f9403fc09900ff192403fc6bd00ff025403fc54500ff150c03fc08700ff200403fc07f0137189c04dc33f07e9026604a80998ae602662ae80998ab202665f48099810e02662a08099802a02665c08099849e02662a18099812602665fa80998132026e407809b961a026e201809b86a2026e5f5809b92c608ea04cc24f0133023c04cc921013304bc3c740938a82024e2a1809280ff2fa403fc80100ff189c03fc64100ff234403fc84500ff0aec03fcbeb00ff01fc04cc5a10f39025e2f080978312025e0c583f4812711dc049c0931701025600a809597c6025639d8bf681272f94049c4b10265023e127808f8aa2023e5f9808f802a023e5f1808f878e023e297808f8fd2023e212808f97ee023e4a6808f8e76023e15b889480cb2fac032c9eb00cb16dc032c9f700cb0194479408b97a225da044c01501132f8c044cbd30111021e400808799360fba041cf890ae101f61d88be880ef234403bc73b123901c600a8bec80df20543f3406d8c4e01b646c806d91a201b61338be880d716dc5f94069884a01a64da852e80cf2f94033c04300cf129c2fa405b806a1f1a01bc0350f6900be01a87c6802b003c00ac893002900b65f0869a8057003c015c893002900864208b80802b003c00ac01500432fdc010c02b00430084016c033005b00b4017c02f006f00dc02dc85300b7207c02dcbe500b7146402dc08300b710cc02dc03500b701ac5f94037805a00de007803797ee00de00a80378ef200de5f2803797c200de28c8916805f003c017c015005f00b4017c021005f00cc017cbf7005f1144017cbe1005f2f94017c03f005f14643f3402d80b6267a010c02b0043003c010c01500432fdc010cbd300430084016cbe5005b1464016c02d005f05dc017c175005f06bc017c13b005f2564017cbfd005f1b8c017c04b005f0824017cbf3005f024c017ca03005f10943d9402d802a00b6007802d97ee00b65f2802d8a3200b6017802d922e00b65f0802d80b600b6034802d80ce00b6073802d805600b65e9802d87f600b60a5802d8a5200b61da802d8b6200b65fe802d8dc600b601b802d809600b65f9802d817e) (ReplayFast.packedGroup 6 0x8e5ed80238152008e01180cd849e03362748b8081530054054c0a9019b2ff4066c033019b2fdc066c5fd019b17cc066c7e90929008e066802397ce008e07880238066008e5fb8023802a008e17a802397ea008e054802397fa008e5ed80238206008e407802381e6008e5f2802385ea008e5fa802397c6008e3d980238e32008e1c2802390d6008e21280238cea008e25380238d3e008e5f08023807e008a079c3e701e7109408840cd81e2033600a80cd97ca033606680f3807e03ce4318be0819b040c066cbf7019b2f6c066c893019b1b3c3f340a9802a02a65fb80a9806602a62f980a9819a02a607980a981e202a608180a98fd202a644980a997ee02a65ed80a98152043e3df810f971a043e08c88ce81e700cc079cbf701e70054079c5f301e71fa429240cd806603365fb80cd801e033606680f382261252066cbe7019b03cc066c103019b000c066c5b1019b2fa4066c0f1019b0334087c86b060903365f380cd81e203365f580cd91a2033608780cd8526033613180cc821f21ac5f340f3806603ce5fb80f3801e03ce5f180f38af203ce5f080f38cea17ca019c12100672fdc019cbdb0067040c019c0f1006703cc019c6cf006700cc087cbfd021f17f4087c1170f6500ce5fb803397b600ce081803381e600ce3678033922e00ce5f08033824200ce0788033821e00ce08c8033822e00ce5a880338066047658d811d882e2f8a087c103022103ce09080f3823a03ce44380f3912603ce47b80f397d203ce079810f97fa043e087812584c6049612b80cd97d603365fb80cd97b6033606682ee821f02bc14940f3815e03ce08e80f3824203ce44980f3910e03ce5f480f3821e03ce08180f38bfa03ce0798125884a0442090cbf702432f6c090c7ed1701035606a8bfc823b2f9c08ec893023b2fdc08ecbdb023b040c08ec015023b1b3c08ecbe3023b2f9408ec9b90fcd045e08b8be48233182408ccbe5023312c408bc9bb022f0fe43f3411182222fda089c7e90be504465e980a8821f0964149410d910e2502085c22f03090426306810990922fda081cbe50207040c084c4b50865041e5fb810797b6041e00a8906807727b401d410397e6040e5018bf681f72efc09d40f997c203e65f180f98cea1c6207acbe701eb04643da40c18922030630680c18bfa0302011c02301eb01441b540f397ca03ce40780f3830203ce5f280f3894e03ce271875281e32fdc078c73b01e300545f140a593f20292077c00317cd03b600a8bec81d317e407240e7847a2ff2072c07b01cb19d411d40e38646038e19380e38922038e3be80e38956038e35e8b8681c30c8c070c32701c31244070c0e101c71df4071c21b01c7025425540e197d2038624880e18c1a0f0206dcbfd01b727b406dca2701b7188c06dcb1b01b715f406dcb010ff1035e24d840281a72fdc069cbe301a7269c069c67d077903461a888f281931d7c3db40c780f21752061cbe5018700fc2fa40bf8186184205ec1a5017b08bc05ec8ad056102e603d80b9849e02e63f4823a815b10ec2e640a9802a02a64a68be2814301ec4b3409f97ca027e04f8bf680cb2f8c032c0af00cb02c4032409f9126027e007809f97c6027e5f3809f813e028605880a197c202861ad8966813f027c050c89301432f9c050c0a10153227c054c88701532fa4054c9090153242c054c29301531a74054c3050153096c054c0b901532fac054cbe701531b34054c96101532e34054c52501531e54054cb5d01530f14054c54b015316f4054c5c701532ff4054c0ad01531efc054c13901531ce4054c5530153108c1f9409f9126027e5f3809f813e02a605080a9913e02a644380a997d202a600780a997c602a648480a9921602a612780a9847602a603d80a9815202f62f980bd92ce02f644780bd852602f618280bd970e02f605c80bd97d602f65ae80bd97fa02f605e80bf97ea02fe3c580bf91062fca05ec8e9017b2f8405ec6bb017b25f405ecb55017b12dc05ec139017b1f4c05ec6050ead02b65fe80ad8c0a035a054c09f0153224c054c24f0153227c054c88701532fa4054c909015323ec054c90b015302b4054cbfd015308ec054c07b0153003c054cbe301531c64054c0af01530a4c054c305015302e4054cbeb015302a405ecbe1017b21cc05ecbf5017b0a9426a40ad849e02b611d80ad80f602b612180ad97d202b62ff80ad801e02b65f380ad96fa02b64b380ad920e02b614980ad8d9a02b618280ad878a02b621280ad84c602b60c080ad9592086204fc89f013f221c04fc893013f242404fc90b013f000404fcbe9013f2f9c04fc09f015b1254056c549015b21ac056c293015b1b34056c305015b2fac056c2ef015b2ff4056c0ad0173280c05cc41d01730fec05ccbf30173082c2f840ad8f6602b621280ad8bfe02b63c580ad8b760602054cbe301531414054c6a70e31028644980a197ce02865fb80a18006028600780a197c602862bc80a197c2028626780a186b6259a04fcbe7013f21ac267409d8c8e027631d87b281331de417040958b6a2522049cbf7012726bc26a408f80f21662045c6a101e102065df848280d701ac5f1407f8a3a2faa035c38f0e39000e5e5800280cb2f84032c35b0e31000e2a08003802a000e001806580d601963078065811601965fb8065970201961278065811e))))) (q (q (q (ReplayFast.packedGroup 6 0x865f3802197ee008617a802197ea00865f1802192060086010802d801600b62f9802d90d600b603d802d8cea00b65f0802d807e00b62bc802d805a0136014804d850e0136149804d8b6a01365f9804d8c82013602a804d8cf6234a01cc03300732fdc01cc4950001006e019801b9206006e17e801b8c4e006e019801b9206006e011801b803600e6040803991a200e65f4803997d600e601c804d809a016e435805b84ae0a5201cc83f0073016c01cc037007300e4033c68b00cf0174033c1f704ed01365fb804d804201363da804d8a32017201cc06f00731e2c01cc0dd17e5006e313801b8066006e00e801b97c6006e005801b8072006e0a7801b8e32006e431801b8cfa006e5fa801b8876006e220801b809a006e5f4801b9196006e5f5801b80ce006e5f0801b807e006e01a801b90d6006e14a801b805a006a026c627009b00cc026c01d009b00e4026c863009b2f84026c03f009b2f8c026c719009b19f4026cbf5009b053c026cbfd009b240c026c00b009b0134039c06700e721ac039c29500e7007c039c02d00e70a1c039c25900e70e7c039cbf300e70e840c0406797ee019e01080678a32019e02e87b48073189c01cc0330073240c01ccbfd007300e4033cbeb00cf232c033cbe900cf0074033cbe300cf002c033c07300cf019c03bc7e700ef1cf403bcbe100ef19d403bc5ef00ef229442940678c4e019e01980678016019e481806797fa019e01c806797d6019e465806797d2019e03380778c4e01de00e80778e7a03e2033c4b700cf2ff4033c5eb00cd01ce5fe80738ef201ce02e807397c201ce25b8073807e01ce2f58066809b2ff4026c00b009b00dc026c779009b0174026cbe1009b12dc026c03f009b17ac03340398c4e00e600e8039804200e600580398b2e00e65fb803985ea00e65fa803989d200e62e680398a3200e602e80368067008c019cbcb07dd00860118021804200ce5e583ee8043189c010c01d00430084019c00b0067240c019cbf700670bd4019cbf500672f8c019c4b100671c64019c67500672f84019c3610067280c295402b800603d2010c62700430074010c6d300432fd4010c90300432f8c010c4b10043002c010cbf7004317cc010c67500432f84010c36100432fdc010c3a10043280c010401d801600760e880ec80372ff400dc2f7014500460268011896e1f9a005cbf70017006c005c8930017002c008cbfd00231244008c02300230074008c60d00230424008c02b00232fd4008cbe300232e1c008c73b00232474008c86300232e64008c01117c100765fb801d80360076449801d8046007625e801d802a2f8a00dc00f00372f8c00dc01b003b1cec5fb401b97ee006e5f3801b90d6006e007801b97c6006e005801b97fa006e248801b8046006e00d801d813e007603b801d810200765f5801d97d2197a00dcbe7003721ac00dc00b00372ff400dc4910037008c00dc8010037190414940118f7e004644a8011883a00465f98011896a050a005c4910017008c005c5fd00171804005c60500172fdc005d0b100173ce4005c11500170224005c01500172f8c005c73b00170afc005c08700172f9c005c033001719d4005c88f001705ac005cbf700170054005cbe300171cec005cd8f00172f9c005cec10017002c008cbe9002321ac332400b97ee002e00a800b97c6002e39d800b8b66002e33a800b9c7a002e5f4800b839e002e00e800b9b82002e397800b873a002e09a800b9c5a002e722800b9cca002e00d800b9da2002e008800b9db6002e3ae800b879a002e0058039a17e00e6821803997d600e6780803982f200e60a6803991a200e63808039915a00e648c80398ed600e672f80398f7e00e60ab8039816a00e61dc803983e600e616c8039872a00e635a803987ca00e67bb80399d9a00e633680399f0e00e63ac8039872200e63b48039877600e676480398f1600e649480398eaa00e604180399f0600e61d980398d1a0522019c49100671814019c02300672fdc019c5fd00670054019cbe300671cec019c08700672fa4019c60100670454019c2bf00672f9c019c86b006738f4019c0890067189c019cd8f00673ce4019d0b100672f84019c03f006701cc019c36b00670734019c1c1006700cc01cc5f300731c7401cc88f007300e4046cbeb011b22b45c34039834a00e65f3803997d200e6267803984ae00e64578039812a00e65c3803984ea00e65ce8039845e00e605e803986ea00e60c8803996f200e62b780398b4e00e636180398e1200e61608039825200e6095813e80672f9c019cbe1006700fc019cec100672fa4019c1cf00670054019cdc100671cbc019cedb00672fdc019cbe300671cec019c86b00671244019d0bf006701ec019c67d006719ac019c6710067007c019cbf500673efc019c34d00670cf4019c28b00672fcc019cf8f00670234019c1b100672254019cba30067069c019c03900671994019c01d00670e74019c135006738b4019ce4500673994019c01b00673b44019c01100671d74019c3cd0067002c019ce5f00670e54019cecd00671d64019c3cb00670b64019c78300672fac019cf0100672334019c70100670eec019c697006702d4019c92900670f94019c08300673e0c019c66d00673e6c019c391031d008e07880238066008e5fb8023802a008e17a802397ea) (ReplayFast.packedGroup 6 0x274012c4b1004b1094012cbf3004b0eb4012c045004b0634012c0250419039627d88e881c727e45fb40d9801a1ee206acbe501ab00fc1b540a3801e028e372811e80b300fc2b3404f89d60422023c1ab16a100b621281108023047c008c047002300b4008cbf700232824008c89f00230044027cbe7009f1ccc027c083009f2054027c549009f16f4027c0ef0189011e08f8047808e013e5fb804f9412013e44f804f8e66013e088804f884a013e0a0804f81de013e5a8804f9702013e25b804f83560352016c11f005b00b4027c00d05f9011e0088047823e011e5f380478006011e3998124807b1f4c5fe4011801e0046008803d821200f64b5803d970200f603d803d8fea08ea01bc0e3006f05645fa401b801e23ca008c11f0023227c008c73300230034008c7ff00231e2c008cbf30023004400dc5fd0037182400dcbfd0037234c00dcba11129004608f8011913e00465f2801180ce00463998011803600463c5801197e6004600680118ffe00462758011802200de25880378ace00de07b803781fe00de09c8037823e00de01a8037824e00de14a8037847600de4928037829e00de06c8bea8023003c008c11f00232f94008c89f00231ccc008c00d00231ffc008c0670023234c008ca0f0023108c008cb4b002312dc008c011006f1f9c01bc6ed006f03ac01bc867006f177401bc853006f1d7c38c402f9056047a006c00d005f1e2c017cbf3005f280c5fb402b801e00ae09a8bf6801b047c006c00d00571cec5fb400d8056003625b800d801a00be041813c801b047c006cbe5001b027c006c02b001b12dc006c7e7001b012c006cbf3001b0824006c60d001b13ac006c3ff001b2f84006c0e5001b028c006c169001b2f2c006ca8f001b2a0c006c64b001b14dc006cb51001b018c006c167001b0034017cbe7005f1524017c0c5005f008c017c02f006f02bc01bc6bb006f0a4c01bc04f006f098c01bc4cb006f2ff401bc641006f060c01bcb1b006f247401bcbe9006f1ff401bc177127100be007802f823e00be38c802f8e762fda006c11f001b003c006c047001b0034017c9b9005f13e4017c037005f00bc01ec177007b017401ec337007b00f402c40a3801e028e08f80a389d6028e5f280a3896e028e1ff80a397c2028e07280a38fce028e00180a397ce028e4dc80a38e32028e39d8bf68057047c015c4eb00572f94015c09f0057028c015c13b0057050c015c141005700ac0a2c9b90acd050e0078143823e050e5f28143813e050e11d814380f6050e0a081438ace050e4dc81438e32050e39d8bf682832f2c5a5413b813e04ee051813b97ce04ee001813b97962d2a051c13b01472f94051c083014704f4051c4b1014504f6007813d823e04f61ff813d97c204f635c813d8e3203a209dc11f02771cec5fb4139801e04e638c81398ebe1ed209bc00f026f2fdc09bc9af077904d64d789068267047c099c73b17ed04ae00182948253224c5f341278006164208fc00f17c502465ed849281030a6c040c11f138501a60988be0802b12c4034400f8102003e00a800f97da003e40b800e81030054040cbed01030204048c17505f5020600a808197da02060ba80818102024600a809197da02460938091812204a63be8129892204a61658334824f0054093cbed0001020600a808197da02060ba808181020caa092cbe7024b0194267402d805a2fb2090c8010243027c48e411d97da047617b811d8bfe1ee208dc01502372f8c08dc73b17ed03be5e880ef913e03be077811b85c6046e5f986e081df2f44077c73301df0054077c0ef02371c6408dc52302372fcc08dc07b023712ec08dcbe10237244408dc0e9170101fe5f2807f97d201fe03f811b8516046e2f0811b8f0e046e1b7811b81be046e0af82048233221c08ccbe90233095c148411597da045644987a682272fdc089c9a70abd043e033810f815e133a049c1ff0125006625b8019895e2d2a007c175001f0054007c00f0033043c00ccb890033044c00cc08100330cbc00c41138f2a0cd2087c60d021f0054195410d92e22d2a084c24f1701035e25380d682072fb4081cbc50e8903d620d80f481f7016c07c40ef80ce03be077828881f3005407ccbe301f3106c07cc12317e502063068081892202065f48081802a020610d808181e612aa038ca9700e302045f94019803201c603880f982ea03e600a832a80332fac00cc0710033124400cc60d0033181400cc01917f9021602580858626021207ac36d17e500ee5de803a805b008c01640f38d7a2e1a078c01501e31eb45f140ab8162050203ac11b17c901960558064804301d401040ed8d2a2f92071c18717ed03362588518817704345f640b581f62fb2052cbbd014902a607e83988147224c244408981122fb204ac0150be502365f6808d9126023639d856a810f027c043c5ad010f2d2c043c08117e5020e007808397c6020e2bc8083899e020e5f08083815e020e0748718810312dc2194077913201de44984aa80e712dc05d40678d5e019a037c07900df25dc5fa4067860e2f8a02dca0b17ed015625b8055863601565018774809b2fb4026c335009b038c195403987a22fb2019cbed00670bfc3dc402d913e12fa010c07b00d5007604a84aa8037008c00dc01b003b2f2c48e401b8c4e006e019801b803a006e01c801b8036)) (q (ReplayFast.packedGroup 6 0xfbc047c60f00a305f4028c08f00a3189c028cbf700a3029c028c11f00a301445f2408f97ee023e053808f82fe023e0c9808f82aa023e0af808f97ea023e04780ff97c203fe01b80ff81fe16620afcbf702bf029c0afc15f026d05565fb8155832605560538155830e05565fa815582c205565f0815581620556121815582aa05e60bc812a830f023c0c3cbe1030f00dc0c3c0ff0b3105fe001817f97ee05fe053812482fb2fdc0bec0a702fb1ffc0bec01517c905e6084817980a6049e212828e81f303e4093c4b117c903e62ae80f9824e03e602d80f9883603e65f980f981ca03e65fa80f989de03e65fb80f9814e03e607c838482eb12dc48b411f97da047e01183ee801f003c4af4115822a047a074c0e9023d0236046811e82e712f408f406b801e01aa0b7c00f11e5034e00780d28127024c08f41238246047a0b6c4bd023d05ae21b811e82d3094408f41679372047a0b1c00f11e50586007896c82bf20ac08f415b85be047a0acc00f120d055e007891882ab20ac08f415385be047a0a8c90f023d053e00788f2829b003c38c414b8d4e047a0a4c00f111d0516007814c8287003c431414186b6047a09ec00f106504ee0078822826b21dc08f4133801e21a2087c7a5023d042600783bc81ff1bbc08f40fb85be047a07bc00f0b6503d6007858881df12f408f40eb898a047a072c4b3023d038e007871e81c3003c38d40d18cfa047a065c675023d0326358811e815b1afc08f40a98e6a047a053c73b023d026e399811e81171aa408f40598d42047a01bc6b9023d00be37f811e8053003c38e4025801e1c6200acbf7002b0054012c11f004b00bc012c6ad004b2f8402c40159792005608f801580a2005600a8025805e00960578025805200960708025806e009600e80259702009616f802597c200961928025849e0096012808b937a022e02d87b280df047c037cbf700df1ac4037c6a100df0b74045405197ee014608f8051801e014600a8051899a01460178051805201465c08051970e0146127805180a201be11d806f922201be307806f8fea01be31d806f874601be16f806f8f7201be016806f911e026a028c11f00a3003c028c01500a300bc028c4cd00a300dc028cbe100a32e04028c24f00a301ec028c06f00a318ec028c60f00a30ccc028c2df00a3000c028c3bd17cd00de08f80378d7200de356803797ce00de001801c8053047c014c02f005302bc014c0150053043c014c4cf0053243c014cbe1005300a401bc07b006f01e401bcbf5006f00dc028c13700a32624028c133095500de08f8037801e00de307803785be00de1de8037809e18ea014c11f005300bc014c0af0053133c014c10f0053243c014cbe1005326e4014c6bf00531aa4014c015005300a401bc0a7006f183c01bc4b1006f0b7c01bc20d006f014401bc0a9006f016c01b40a98b2202a60b180a9855a2e1a053c11f014f2444053cb85014f1af4053c4ab014f1cec053c0fb014f252c053c4b106c900be01780a7802a029e5fb80a7979e029e05380a9812a02a603d80a992222e02053c2fb014f003c053c015014f2fdc053c177014f1c64053c07b014f00bc053cbcf014f24445c0402f823e00be307802f896200be01780a797ea029e27780a78cf2029e5fb80a790c2029e5f980a785be029e06e80a797921d5a017c11f005f183c017c02f014f0b7c5fb402f801e00be38c802f805e029e12780a7802a029e3cf8bf6802b0054053c03f0acd00565f08015823e00560078015801a00562bf801582ee005600a80a78a82029e5f380a78d72029e0748718802b047c00ac00f002b003400ac57f002b05dc00ac015014f133c053c579014f02bc053cbe1014f03a438c4015801e005608f8015801a00562bf801582ee005600a80a797c2029e35c80a78e3203a200ac11f002b029c00ac4fb002b182c00ac00d002b2fdc00ac7b9002b0f7400ac57f002b05dc00ac079002b039400ac025002b091c00ac0a9002b2ff400ac11d002b0bfc00acbeb002b2fa400ac7d1002b207400ac6d5002b1f6c00ac015015b2dec056c351098902a600780a9823e02a65fb80a9801a02a62bf80a982ee02a65db80a98da202a61a880a9877a02a626280a98fea02a600a8b8c804b00fc012c4b1004b009431d40a7801e029e00680a797ee029e2bf80a782ee029e5fa80a7854a029e05380a9815202b65e483bc8153047c21b40a7801e029e08f80a7899e029e2bc80a7815e029e4718be0813b003c431402581ea0d9200ac015004b0034012c09d004b182c012c1a90f7100560078015801a00562bf801582ee00565f580158e32005638f8015916a005600a802589d6032200ac00f002b047c00acbeb002b003400ac57f002b05dc00ac025002b1c6400ac60b002b0054053c43717e9005608f8015801e005638c801581d200565f0801591e600561638015880a005627d8015815a00565bd8015814e0056065801597ee00560688015802a2fca04ec11f013b003404ec57f013b05dc04ecbe7013b150404ec045013b03a404ec57917c101160078718804b003c012c00d004b15fc012c177004b038c012cb7b004b1c64012c797004b01ec012c527004b047c012c0e9004b2f84012c07b004b0034012c57f004b05dc012c67d004b2fd4012c4fb004b0d3c012c247004b02a4012c7b3004b) (q (ReplayFast.packedGroup 6 0xe607980398c0a00e65fe803993aa00e601c804797ce011e026804780de011e2558047813e011e05380478652011e023806582960192037cbf700df02a4037404d97ee013601a804d97020136127804d81e60136026807780f608ea01ccbf70073275401ccb810073093c01cc0f3007301dc01cc089007300e4052c75f009b0254026c00f095500e65fb803981e600e603b8039970e00e65ae803997d600e6026803993f200e60528039808e00e65f4803982ee00e608d8038809b03cc026c077009b2754026c089009b214c026c3bf009b0684026c0f1009b01340714089815a022604583be80cb0bcc5f0403585fa00d65f68035818200d6443803597d200d64498035804600d65c38035970200d63fa8035806a01965f5806597ee01960448065814e01964568028806b2f9c01ac665006b00d403240c197da030601180c181de2fda035c0d100d502ee0688028816f181405bcbfd016f2d745c2404d82ee0136054804c81630f74058c2f902d102ae5f680ab814e0fba016c887005b2fcc016cbf7005b01fc016c0a7005b280c016cbf5005b13bc016c02d01571f4c055c815024901fe5fb807f9406039203ec07d00ff0854122407589ba020a036cbe500db12d41ff4057814e2fda021c0af008700dc4264035814e2fda018c0b7006300c401acbd7006b1e2c01ac3a117e500c60188035804600d65f2803580ae00d62a48035801a00d62758035808600d62fe8035818a00d606b803597d600d601a806d97960e1a01acbcb006b010c01ac5fd006b00c401ac023006b2f9401ac4eb006b08ec01ac07b006b090c01ac057006b152401ac03500db01b403ac12f00eb060403ac42502b101b65f4806d80ea01b6402806d81da01b613e806d81be0ae2021c03100871e2c021cbf30087015c021c549008700d4021c00300872ff4021c18300872fa4021c04300db019403a404389d6010e5f280438046010e021806d841201b606b806d97fa01b62b4806d828e01b2021c0570087008c021cbe500872fa4021cbfd008713ac021c54900870734021c5e10087100c021c5690087051c0364031801a00c6018804397fa010e5e5804387de010e09080438bfa010a02bc0c700af015c03fcbe100ff03a403fc1510089015e3d08057818e015e006805780ae01fe058829480af2f2c02bc89300af030402bc00300af1e2402bcbf300af234c02bc7ff00af047c02bc0ab00af108c02bc62700af190402b406d8caa01b6058806d97c201b6063806d815e01b6074804480632efc018c00d006302ec018cbe500630484018c2bf0063189c018c8d100631904018cbeb00631954018c291006300c4036c54900db01b403f40f982362472063c0a717ed02de0538bf6807b09ac18d401987aa00665a88019803200f65c9803c8087189c021c78b00872fcc021c88700872fa4021cc9f0087224c021c003008702dc021c29300870f14021c07500871904021c043018f108c063c29f018f0824063c4b711c902de47c8064810704b4041cbeb080501460288083849e020e001808397ce020e4498083810602de5f080b7806e02de09c80b7814e2fda041cbe5010700fc2b34053892e014e251840280a30144029c0a717ed014602880539796014e029808397fa020e5c6808396b6020e001808397ce020e44980838f6a020e05680838df220d2029c00300a72f9c029c05100a7224c029c7c900a70034029c05301071ed4041c03701072f84041cbcb01071ffc041c62701072fac041c597010724bc041c26d010717ec041c3ef010702b4041c6f9010713ac041cb8d0107020c05bcbf5016f031c05bc1271295020e001808397ce020e056808397ee020e4a58083884a020e4d7828e80fb13dc11d405380a2014e00680538006014e5f380539126014e3e4805380a601f65e5807d8ffe01f64538b8c80a7029c5fb405180a2014e275875e80930124029c05300f9014602880839796020e00680838006020e5f380839126020e04180b78ffe02de01480b7915a2e32041c0a717ed01465f580519796014602880838006020e5f380838c12020e27580838ebe020e1218083842a020e04180b7851e02de21280b797ee02de053810881070144041c4eb01071d7c041c23b01072f2c041c00301072f9c041cbf70107029c041c9ab010704dc5fa4051804601460068051800601465f3805191260146028808387de020e0538bf680a32f4c5fb40038006014607c805180a2020e44980838232020e5a4808397ca020e5f5808388b6020e5f98083810602de5c080b7824602de08880b7849e02de43c80b7884a02de258803c81070144041c0030107224c041cbf70107029c041406980f601a60748068811f2d945c3405181f201460478051804601465fb8051814e014602880b78c0202de30780b797fa02de3ff80b78c4202de32080b797d602de07f80b780f602de05b812b86f22f9207fcbf701ff259c09540f997a62fda047cbf7011f023c07cc00d01f303bc07cc08f01f32fdc07cc0a701f3000c07cc89301f3221c07ccc9f01f3046407ccbe901f3048407ccbeb01f3234407ccbfd01f317ec07c408f97ee023e053808f8006023e5e9808f8242023e04780ff912603fe08c80ff970e03fe5f280ff97d603fe25880ff915a03fe07b80ff87fe2f82047cbf7011f2f4c047c0a7011f) (ReplayFast.packedGroup 6 0x2f9c008c16100232f84008c019002317f4008c07f00232f6c008cbf300230104008c01b0021014e5fb805397da014e05380538062014e5f3805382c2014e5f080538032014e5f5805397b6014e02980598052016603d813080a72fdc029c0a700a700c4029cbe700a70584029cbe100a701fc029cbf300a70104029c22f00a70884029c7c300a71efc029c42500a726bc029c05b00a70574029c05300b314d402cc38d00b30e0c02cc16500b30d1420140538932014e252840280332fdc00cc01900a72fb4029c0a700a702ec029c22f00a723d4029cbdb00a700c4029c129023d0066029801997ee00665e4801880a7014c02ccbf700b3076402cc1db00b3019402cc0fb00b10196006806585e21ee202cc06b17d5014e24880538c1a0062026c02f01c100e602080398dee1a8a008c011020100664038019845e0062008c17700232ff4008c03900230044026c893009b2ff4026c4ad009b0764026c1db009b2f94026c081009b235c026c0fd009b1374026c083009b0084026c13b009b0904026c0af009b072c04b403982ee00e60b08039803600e602d8092803713ac00dc5fd00370e9c00dc507003713ac00dc05b0037076c00dcbf700372f2400dc01b00730e1401cc7bf007302bc01cc377007301ec051401b814e006e0ec801b83b6006e00d80398a3600e603e8bea805b0764016c1db029d003e04d800e80332fdc00cc02d003305dc00cc0a700332fb400cc01900732fac01cc2f10669006656e80ce80272074009c04900270064009c7cf002500664408019903a00660248019803200e63bc803997c200e620680398ef600e65f2803987ba00e601f803986d600e659180388033207400cc04900330f7400cc0530033151c00cc4c700332ff400cc2c90033013400cc0af0033000400cc42f00332fdc00cc6550031014e0268053806e014e5f0805397ca014e024805380a601665ae805997fa016648b805980b201965fb8065896e0196258852880b307c402cc1ed09e1014e02680538092014e1b180ea809b2074429401387ba004e46480139006004e5b4801280931ee4024cbcb0093000c024c049009b1ee4026c023009b0364026c031009b2f9c026c893009b2f2c1f740498f7201260538bf6808f011c024c4b117c9011e018804797da011e0ad804790d6011e48b804797c2011e0a184c2807700dc04c403985521fba01acbc917ed00b6068802880332edc5c2400f80ce03d2001cbf700072e1c001c00f00072fb4001c0a70007000c00cc019005b023c016c02d006b2f9c01ac893006b045401ac133006b229c01ac0470f8d00b65fb802d803200b643c802d97fa00b6001802d801e00b65f6802d814e00b65c0802d849e00b60168035807200d60838035829200d6212803586ce00d63e980358f7e00d625b8035806a00ee3c5803b96aa00ee5f9803b83ea00ee03f803b82ae210a01cc07b006b00d401ccb810073093c11d402d803200b6007802d97da00b65fb802d814e00b65c3802d970200b64bb802d874200b65fa802d97e600b623c802d81ee00b60a2802d915a00b6088802d961a200200ccbeb003300d400cc0390033003c00ccbed00332fdc00ccb810033093c00cc019005b224c016c887005b2fa4016c665005b028411d4019801e00665f6801997ee00660538019970200661f78019803200b604a80b88033003c00ccbf700332fb400cc0a700330fbc00cc7ff003306ec00cc6270033000c00ccb810033093c00cc275003303cc00ccb87003300d400cc03b0033041c00cc149003300a400ccb0d003308bc00cc0910033061400cc1ab0033011c00cc019005b2ff4016c02d017900ee03d823a8073000c01cc00f00732fb401ccbf70073029c01ccb810073093c01ccb8700732f9c01cc893007305cc01cc039007702b401dc08b0077011c01dc94b007700ec024c42500932c34024cbfd00931f4c024c0cd17c900e65f3803991260122001cbf70007003c001cbed00072e04001c24f0007000c01ccbe70073224c01cc03900930254024c75f0f6900e601a8039807201265f58049801e01265f6804997ee0126001804997ce01264498049814e01261f78049970201261278049970e01260568049811601264a58049961a0126024804d97fa01364ea804d826620c2024c4250093014c3e94039801e00e65f6803997ee00e6001803997ce00e64498039821e00e63138039814e00e61f78039970200e61278039970e00e601a803992b200e63108039914e00e6456803997fa00e63e38039805200e60568039811600e603d8039929600e61208039884a00e65868039809200e63e9803998da0a3a007c04d001f003c01ccbf70073029c01ccb87007300e402cca0300b32fcc02cc05900cb0524032c10b0051016601a805980f6189201ccbf70073003c01cc0a70073027c01cc03900b32e0402cc24f00b3021c02ccb4b00b312dc1c2400f81e6003e00784aa808f02b4023c037008f022c023c97d008f2f84023c55516a9003e5fb800f9702003e01a800f8152003e504800f8f66003e023800f801e016603d8059930601665fa8598808f2fdc023cb87008f02a4023c04700b3282402cc7bf00b3085c02cc03900b3032402cc05900cb01bc032c97d00cb2ff4032c74700cb00cc5f4404d802a2f92023c01517c900e6307803997ee)))) (q (q (ReplayFast.packedGroup 6 0x5400cc81d00331e2c00cc03b00332fcc00ccbe100330ffc00cc4b71075004e5f680138046004e44980aa80172f24005c00b00272fb4009c0310005002e00580138032004e5e48013802600a60a98029809200a60278029803600a65f0802997ca00a63c48029802a00a65f98029940600a60008029870a00a625b80298636008631e8b8c80172f24005c00b0043183400140199792006600c8021801600863068021816e0002005cbed0017002c5f240199792006600c802197da0086018800280332f2400cc0030033004c00ccbc90033054c00cc04900330064010c4b700430f74010c9ed00430084014c2ff00532fa4014cb250053011c5aa402183b600860eb802183ba00865fe802196ba039a00ccbc9003327b400cc3850033093c00cc4eb0929004e5fb80138042004e5f680138056004e07d80138052004e09e801397ee004e010801397da004e5e480138056004e07d80138052004e00d8013805a004e009801980e200664358019813a00663df801983ea006600c84ce80530084014cbed00532fdc014cbc9005300ac014c0fb00530e84014c02100532fb4014c01300532fdc014cbc9005300ac014c0fb00532fcc014c479005300a45fa402d804200b65fb802d97da00b6015802d81f600b6009802d81ba00b64f6802d826a00b65f9802d803600b605d84da80572fdc015cbc90057000c015c021005718345f6402981a200aa00fc08b003f03ac00fc1850a2d004e010801397da004e5fb80139792004e5f380138006004e306801381f6004e024801387ba004e5f28013802a004e009801f97d2007e17f801f81b6007e00d801f97c2007e036801f97e6007e501801e80270084009cbed00272f94009c01500272fdc009cbc90027000c009c60d00272204009c013005301cc014c135169500865fb802197920086010802997ce00a60018029801a0232010cbf700432f24010c03100050076011801d813e0076024801d8c4e03e200dc0cb02ad006600e80198a822d52007c0dd16a90016002800f8036003e028800f80522fb2002c029000b2fb4002c057000b003c002c019000b0014010c01b00430084016cbf5005b2f94016c04b005b010c016c081005b03f4016c02d00e900865fb802197e6008600c8021805200865f6802191260086010802f803600be053802f940600be003802f8f6600be5fe802f884a00be2fe802f8c962d2a014c029005f2fac017c01b005f18340324029803600a60028029801e00a65fa802989f600a600c8029805200be01b802f97c200be03c823a8053006c014c00d00530764014c1db0053053c014c17700531834195402197922fda00dc00300372f245fb4005800a0162003c1d9000f077c003c98117ed00160308005800e00160018005800a006e5fe801b801a00ca003c061000f000c003c5ff000f2ff4002c021000b2fdc002c04d000b00bc002c019000b0014003c053000f006c003cbe1000f00e4003cbf3000f0134003c059000f00a4003c00d000f001c01fcbfd007f17fc01fc2ff065900a600080ce800f019c003cbed000f0014003c019000f0134003c02f000f014c003cbe5000f006c003cbe1000f00fc003c0b3000f016c003c1d9000f077c003cb6b000f1124003c7c1000f1834003c029000f1094003c92b000f0cb4003c533000f0bfc003c3dd000f02c4003c64d000f001c020c4730695006e01b801a80430764010c05900430134010c02f0043003c010cbf50043076c010c17700431214010c021008305bc020c0f7008301ec020cbf3008302bc020cbe100830104155406797922fda02cc01900b32fb402cc89300b3008c02cc16d17ed0136026805997da0166011805980320166449805982da2fda026cbeb009b013402cc2f100b3003402cc60d0f71014e03380538152038a010c17700430374010404d80c2000a014cbf70053280c014c9b50f8100865fb8021977a109a00fcbf7003f2f543234019803e00665f680198032008624880218c1a000a00fc019003f124400fcbe7003f00c4001401b8196013200ccbe70033003c00ccbf50033006c00cc01f0033000c00cc03100332fb400cc1d90033077c00cc77d003300cc00cc0d90033019400cc17700332ff400cc3dd00332fac00ccb5d00332fdc00cc4270033112400cca030033193400ccbf30033074c00c401f97922fda00dcbe70037003c00dcbf50037076400dc1df00372fdc00dcbc90037000c00dc0310037152400dcbed0037054c00dc0330037036400dc06500372ff400dc3dd00372fac00dc44900372dac00dc64d00332f9c00cc4fb0033225400cc7c300332fcc00cc45d003311e400cc985003303a400cc0af008900465d98002801f003c008c0110033003400cc60d00330cac00cc1770033006400dc029003700bc00dcbeb00370bc43dc401982d600465fb80119792000a007cbf7001f2fb4007c00f00232f4c001400f97ee003e5f6800f814e003e0ed800f800a003e0ec800f8062003e5f3800f9126003e0b0800f97c2003e029800f805e003e016800f8206003e010800f801e0046057801197fa0046008801997ba00664d78019812600664ac8019895a00665f2801980b600661d28019810a00661fd8019817e00665f98019820a00661058019803e00661a1813e80232ff4008cbf70023029c008c0310023) (ReplayFast.packedGroup 5 0x5e5f58017802e00661708019903a00664278be8802f000c00bc013002f13ac00bc75f0299000e001801797922fda000c00117ed0046253801189ca14ba000c00100232fa4008c00b0023004c008c011002f213c00bcbfd002f2ef400bc005002f005c00cc527003301ec00cc0450033006400ec14b17c1005e005801797da005e00980178002005e5f48017800a005e0088017909e005e5fe8017977a005e3068017802e00765f0801d8f720076435801d81aa007614b86548033000400ccbe90033002c00ccbed0033004400cc60d00331ee400cc0af0033195400cc29701a9005e065801782960092008cbc90005000600080119792000a000c01700030044000c00d0003002c000c0010033004c00ccbed0033183400cc11d00332ff400ccbbd0079005e00880178016005e0008017823a005e5fe80178026005e274801797ea005e089801797e61e2a008ca0300232fcc3c5400197d60006005800197da000600c80018022000630280018002005e00c80179792005e00180178016005e5f680178f16005e5f980178656005e0bd801782e2005e00680178a4e005e340801789d6005e00b801d8636007625b801d8c960076038801d8a6e0076031805e8033280c00cc78b17e500465f5801180320046006801197fa00465de8011963a00460098011801600465f68011803a0046008802196aa008602a80218c1a00862a4802180e6008608b8021818a00862048021944e006a00ec013003b050400ec151029900665f08019801a00663c4801997e600665018019979200660ba831a8027002c009c01300332fb400cc17710ad004e0bb80138016004e5fe80138efa004a00ac2e1002b009c00ac827002b207400ac6c9002b0a3400acbe9002b2c6400ac005002b113c5aa40139766000a006cbe5001b002c006c01517d9002e5fb800b814e002e0c9800b8026002e00c800b97b6002e006800b8062002e5f3800b9126002e00e800b8bfa002e5fe800b816a002e5f4800b8272002e5f2800b82ce002e002800b8fce002e00580ea803b2fdc00ec013003b2f6c00ec019003b029c00ec031003b2f9c00ec893003b064c00ec78b003b2fcc00eca03003b09ac41d40199796000a009c0130033014400ccbed003300545f2401397ee004e5e48002800300045fb400b896e0432000cbc90003002c000cbe70003000c000c01300031834000cbc90003002c000cbe70003004c000c01d00030064000c88100032fa4000c84f00032ff4000c00105dd0066005801997ce00665e4801980060066009801981b2006600c80218002008200ccbc90033002c00ccbe70033004c00ccbe50033)) (q (ReplayFast.packedGroup 4 0x1c002cbf7000b0034002c035000b005c002cbfd000b004c002cbe9000b0014004c01f0013053403440078002001e5f38007802e001e5fe800797ca001e005800797da001e00180078c1a001e009800797ee001e0038009801200565f98015896a005602e80158022005608b801597ee00565de80158afa00564fc86f280232f9c008c08b00230b84008c8210023209c008cbe9002301945f5400997ee00265018009936a0062003cbe5000f001c004cbf3001312d4004c04b0fcd001e0068007802e001e5fe800797ee001e5de80078002001e5f3800797ca001e005800797da001e00180078c1a001e00980079406001e0698007800e00265fa800989d2002600e8009802200262978009896e002600f800996aa002658e80099636002658c800997d20026032800997d6002600d800997c200260618009801200560b18015881a005600a8021924e1e5a00ec001003b2f9c00ec017003b2ff400ecbf7003b2ef400ec013003b034c00ecbf5003b280c41e401997ee00665de857c802f002c00bc001002f2f9c00bcbf7002f005c00cc8810033213c5f44017806a005e5f28017801a005e00b8019896e006625a801997e600665018b4a802f000400bcbe7002f005c00ccbe50033059c3f340178002005e5f380178016005e0018017823a) (q (ReplayFast.packedGroup 2 0x45c003c3ff000f2f84003c00700130024006c1dd001b0044006c75f02ad00265fb80098afa0026172800993f20f3a003c001000f2f9c003c00b000f2fb4003c003000f1834003c7b9000f06a45f54005801a001601a8005802e00165fe8005800a001e58e8007801e1bd2002c001000b2f9c002c003000b) (ReplayFast.packedGroup 1 0x2c000cbed0003004c000c0010007000c002c60d000b005c002c4eb000b00d4002c7b9000b2fdc002c3dd000b0014003c4b7000f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000010000000100001000000000000020001000000001101201002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000010000000100001000000000000020001000000001101201002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000010000000100001000000000000020001000000001101201002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 36, 45, 48, 56, 60, 96, 113, 168, 188, 220, 244, 249, 253] 0x2210000010000000100001000000000000020001000000001101201002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 18 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
