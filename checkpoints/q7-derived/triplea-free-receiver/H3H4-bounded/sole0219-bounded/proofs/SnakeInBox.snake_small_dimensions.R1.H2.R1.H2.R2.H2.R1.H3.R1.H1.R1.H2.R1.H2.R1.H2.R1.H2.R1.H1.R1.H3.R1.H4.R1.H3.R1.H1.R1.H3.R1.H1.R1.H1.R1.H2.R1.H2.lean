import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10760740c)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0x9e12c2380f) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x158900)) (leaf 0x1aa33462885)) (.fork (leaf 0xfa1e43a855) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13365f27c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842c821) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x11de34270)) (leaf 0x15229c51827)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1546a1540)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd618c2582b) (leaf 0x620b414825))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1ee39c718a7)) (.fork (leaf 0x114195) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x111e1c268)) (leaf 0x1c62ac528a3)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d434859) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x142e7e284)) (leaf 0x1762dc59893)) (.fork (leaf 0xde19c31827) (leaf 0x3a05406805))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237468861)) (.fork (leaf 0x1622844888f) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x128e4a492)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xfe1842f857) (leaf 0x2023fc6f87f))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc38841) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x16fed829e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10616f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 37 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 34 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x10c611266)) (leaf 0x1c22844e899)) (.fork (leaf 0xe218428849) (leaf 0x1fa3e47a8b5))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1408d0)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c4788b) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12363f272)) (leaf 0x15229c52829)) (.fork (leaf 0xc21742a81d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b819) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x116e2626c)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xc21642b849) (leaf 0x2023e46c879))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x14c69128a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12de54278)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc217c2c851) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x113183) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x17e6f52a6)) (leaf 0x1822c450841)) (.fork (leaf 0xe21b428831) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11519b) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 40 [36, 48, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x109e0c416)) (leaf 0x17e27c4d88f)) (.fork (leaf 0xe214427849) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2bf)) (leaf 0x1ae32463887)) (.fork (leaf 0x108175) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13f84e)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x5a034))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15226448889) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11fe38270)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xf616c2981b) (leaf 0x1121fb))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1d239c648a9)) (.fork (leaf 0x1ae2644b817) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x11462126a)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215c29817) (leaf 0x2023e47b879))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1448d8)) (leaf 0x1ea2d452895)) (.fork (leaf 0xd219c24829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x13c8c8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021f430841) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0xe21bc34851) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a26c4581b) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10e615266)) (leaf 0x1822844c821)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b8e7))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x108177) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13e6754e8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea19431825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13a2344280d) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x126645274)) (leaf 0x1622a452829)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fa3b46e87d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021fc3e879) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x168eca29a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644a819) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11a62d26e)) (leaf 0x16a2b452825)) (.fork (leaf 0xb215424819) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61b435863) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225442815) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1306594b0)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1c21842e859) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b634c6589b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1422744a81d) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 26 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 36 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x108e0a412)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2b7)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x13466127c)) (leaf 0x1de2c45788f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x42004))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13222442809) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x11ee36270)) (leaf 0x16e2a453827)) (.fork (leaf 0xba16c2981b) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1576a7290)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe21b43582d) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2644b887) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11361f26a)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xea15429815) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da334658c5)) (.fork (leaf 0x1f22043c859) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x145683286)) (leaf 0x1141b3)) (.fork (leaf 0xe21a433849) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c236450861)) (.fork (leaf 0x1a625449883) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x129e4c496)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43c861) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x10d613266)) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c428849) (leaf 0x1f23d45a875))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x13b66f280)) (leaf 0x1101b1)) (.fork (leaf 0xea1b432863) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x124e42274)) (leaf 0x15229c44829)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023f46e87d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1656c3298)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23a464869)) (.fork (leaf 0x1b22844c895) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x118e2a26c)) (leaf 0x1ca2a452885)) (.fork (leaf 0xf21642b819) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1468dc)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21a424829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x12f65727a)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1c21842f851) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c698cb)) (.fork (leaf 0x18a29446885) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x181efc5f6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1e21c434851) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 36 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 59 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x10ae0e41a)) (leaf 0x1822844f899)) (.fork (leaf 0xe21842884d) (leaf 0x1e234458871))) (.fork (.fork (leaf 0x620a413809) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b857) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13766727e)) (leaf 0x1822c456831)) (.fork (leaf 0x1c619431823) (leaf 0x43))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x19226444809) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x12163b272)) (leaf 0x10d1a7)) (.fork (leaf 0xba16c2681d) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15e6b5294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b42682d) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x114197) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11562326a)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xee15c29847) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x149e8c288)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1d639c71863)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12ce52278)) (leaf 0x1762bc5582b)) (.fork (leaf 0x10c15f) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f236464899)) (.fork (leaf 0x1021c430841) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e21c437831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17626c4981b) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [38, 48, 56] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10fe18268)) (leaf 0x10e1a1)) (.fork (leaf 0x1a616c29813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1428d4)) (leaf 0x1762d459893)) (.fork (leaf 0xd219c31847) (leaf 0x3205404805))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c50861)) (.fork (leaf 0x11718d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13b8c6)) (leaf 0x1d22c454889)) (.fork (leaf 0xc217c2d84f) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3c871) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x16c6d129c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b226444819) (leaf 0xfb5ef25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1b21842c849) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233464851)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xde1ac3184b) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a25442815) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x13165b4b4)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc216428821) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e23c43883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15787e)) (leaf 0x1aa32462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x119802))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x106605408)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 36 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x108609264)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2b3)) (leaf 0x1ca33462845)) (.fork (leaf 0xf21d432855) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x133e6027c)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c220430821) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15226444885) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11e635270)) (leaf 0x16e2a453887)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43683d) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x156ea6290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1c43686b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c49817) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1358ba)) (leaf 0x1c629451883)) (.fork (leaf 0xea15429845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1438d6)) (leaf 0x10f1b3)) (.fork (leaf 0xce18c23827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c236468861)) (.fork (leaf 0x1a625c4a893) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x12964b494)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc30841) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x108a0f) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 25 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(start h 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 37 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 34 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10ce12266)) (leaf 0x1822844e891)) (.fork (leaf 0x1a218428849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xd219431845) (leaf 0x7f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13a8c4)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc21742681d) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14c868)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1c43786b) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b22644b819) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x117e2826c)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xc21642b819) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10117b) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14d69328a)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21a424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2644a885) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13d84a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1c21842f859) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18a25444885) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1816fb2a8)) (leaf 0x20230450841)) (.fork (leaf 0x1e21c436831) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422744d88d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [36, 48, 104] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 44 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x10a60d418)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xc214426849) (leaf 0x1e23a468871))) (.fork (.fork (leaf 0x105127) (leaf 0x1ce32463887)) (.fork (leaf 0x10c175) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x13666527e)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1c619c32863) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746685d)) (.fork (leaf 0x1922a44c889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x139842)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xfa1842e85b) (leaf 0x1161fb))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x114e2226a)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xee17c2b853) (leaf 0x1f23dc6c879))) (.fork (.fork (leaf 0x10712b) (leaf 0x1da374668c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x148e8a288)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12c651278)) (leaf 0x1d62b45582b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23846c899)) (.fork (leaf 0x1021e438841) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1528f4)) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h 18 0 2 (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 35 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1348b8)) (leaf 0x1c230450821)) (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3e47b8b7))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc3a869) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x13f6774ec)) (leaf 0x16e2d459833)) (.fork (leaf 0xde1a433863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c237c6c861)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x126e4648a)) (leaf 0x15229444829)) (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3e861) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14e86c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc758e3)) (.fork (leaf 0x14226444819) (leaf 0xfadee25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11b62f26e)) (leaf 0x16a29442825)) (.fork (leaf 0xf21842c849) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1478de)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xda1ac3182b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a885) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x130e5a4b2)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1c21842e851) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x188f0a2ac)) (leaf 0x19a32462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744681d) (leaf 0x105e04406)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 33 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 36 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10960b414)) (leaf 0x14227c4b88f)) (.fork (leaf 0xe21442784d) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x2bb)) (leaf 0x19e32463847)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x134e6227c)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15222442809) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1ce2a453827)) (.fork (leaf 0xf617c2d853) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x157ea8290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x113e2026a)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xbe1642b853) (leaf 0x1181f7))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x146685286)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c234450861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12a64d498)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1be1842f81f) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b235464899)) (.fork (leaf 0x1021f438861) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x151872)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc36851) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a26c4981b) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 37 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 28 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 34 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x10de14266)) (leaf 0x1822844c891)) (.fork (leaf 0x1a21c430851) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x13be704de)) (leaf 0x1161b1)) (.fork (leaf 0xda19431825) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10d1df)) (.fork (leaf 0x15a27446885) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x125643274)) (leaf 0x1622a452889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d47687d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x14d86a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1c437867) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22644a889) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1378be)) (leaf 0x16a2b452885)) (.fork (leaf 0xf21842c855) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14fe9828c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2644a885) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12fe584ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc21742c851) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6989b)) (.fork (leaf 0x3105209411822042804) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422744a88d) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨(up h 40 [48, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 36 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1338b6)) (leaf 0x1422744c891)) (.fork (leaf 0x1a21842884d) (leaf 0x1fa3e47a8e5))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1131c7)) (.fork (leaf 0xf21dc33837) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13866927e)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c619c31823) (leaf 0x64048))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c4688b) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x12263d272)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba35469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14b866)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfa1b43284d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1f23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1368bc)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1458da)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12d653278)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc217c2e851) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1b23244c859)) (.fork (leaf 0x14621441803) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x2023045f841)) (.fork (leaf 0x1e21c436869) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 35 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x110e1a268)) (leaf 0x1151a1)) (.fork (leaf 0xb215429815) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43b869) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x141e7c284)) (leaf 0x16a2cc51893)) (.fork (leaf 0xee1bc33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1c23746c861)) (.fork (leaf 0x19e27c4780f) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128649490)) (leaf 0x1d22c454829)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3c841) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14f86e)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1de1c43782f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xfbdf025c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1388c0)) (leaf 0x1131a5)) (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x153ea053e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1de39c718a7)) (.fork (leaf 0x1aa2d44a885) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13e8cc)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1021842c821) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18e23c43883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x18c7112ae)) (leaf 0x1ca32462845)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb0559232))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2744681d) (leaf 0x106e0640a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 41 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(prev h 34 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨(up h 44 [48, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 46 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x132834)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0xbe13c2580f) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x18ff182b0)) (leaf 0x1ca33462885)) (.fork (leaf 0x1ea1f43c875) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13365f4bc)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1c218428821) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1922a444887) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x11de34466)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13583a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e43a869) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x143856)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xee19c31827) (leaf 0x5a09406805))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237450861)) (.fork (leaf 0x340580a012223044010) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x12964b276)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x1be1842f857) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1706d929e)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x10716f) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 25 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 63 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 31 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x10c611420)) (leaf 0x1422744c821)) (.fork (leaf 0xc214424811) (leaf 0x1fa3e47a875))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x139e6c280)) (leaf 0x1e230458831)) (.fork (leaf 0xea1a432863) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1962ac4788b) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a844)) (leaf 0x1622a453889)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023f47a87d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22644b889) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x11762726c)) (leaf 0x16a2a452885)) (.fork (leaf 0xf21842c857) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14ce9228a)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1d21e438869) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a25449885) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12de544a6)) (leaf 0x1622b4558a5)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14a23444885) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x154878)) (leaf 0x20230458841)) (.fork (leaf 0x1e21c436851) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1422744d895) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(prev h 26 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [36, 48, 8] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 39 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 35 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x10a60d264)) (leaf 0x17e27c4b88f)) (.fork (leaf 0xe21842884f) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x63e)) (leaf 0x1ae32463847)) (.fork (leaf 0x10a175) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13f8ce)) (leaf 0x1822c4568a9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a448889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11fe3846e)) (leaf 0x34c3985b0ae14e28843026)) (.fork (leaf 0xc21742d84d) (leaf 0x1141fb))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x15b6af55c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e25c49817) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x114621440)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xbe15c29847) (leaf 0x1f23dc74879))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x148689288)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21c434865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce39471863)) (.fork (leaf 0x1a626c49883) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x12be50278)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1c236464899)) (.fork (leaf 0x1021e438861) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc34831) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 40 [39, 48, 56] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(finish h)⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 31 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 43 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 35 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10e615428)) (leaf 0x1c230450891)) (.fork (leaf 0x1a615429813) (leaf 0x1fe3e47b8d7))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c177) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x13ee764ea)) (leaf 0x16e2d459893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x19a2b446885) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x126e46274)) (leaf 0x1d22a452889)) (.fork (leaf 0xfa1742681d) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3e871) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1696cb29a)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1de1c437867) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x11ae2e26e)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14785e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xda1ac3184b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x130e5a27a)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217428821) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f636c6989b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15687c)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 26 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x10960b264)) (leaf 0x14227c4d88f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2b9)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1346614c0)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x380400610bc17028020) (leaf 0x4c018))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1922a444885) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11ee3646a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xbe16c2984b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635469853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1576a754c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1b43582d) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13225c43817) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11361f43c)) (leaf 0x1c629c51883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x112a23))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f21e434859) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x145e84286)) (leaf 0x16a2cc52895)) (.fork (leaf 0xe21a433829) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x12a64d276)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43c841) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc36869) (leaf 0x19231444885))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 25 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 37 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 31 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 28 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 34 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x10d613424)) (leaf 0x1c22844e821)) (.fork (leaf 0xe218428811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x1131b1)) (.fork (leaf 0xda19431845) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x124e42482)) (leaf 0x1d22a453829)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1fa3d4768dd))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1de1c43786b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a819) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x13783e)) (leaf 0x15229442825)) (.fork (leaf 0xc21642a849) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c17b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14f69728c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1d21e434829) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2644a815) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x12fe5827a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1c21842f821) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18a2944a885) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x15587a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c434831) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [48, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 36 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x133836)) (leaf 0x1c23045089f)) (.fork (leaf 0xc214426811) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x137e6827e)) (leaf 0x1822c454891)) (.fork (leaf 0x1c61ac33863) (leaf 0xc3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x121e3c272)) (leaf 0x1131a7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x15eeb6294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1da1c43684d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b895) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x115623444)) (leaf 0x16a29451885)) (.fork (leaf 0xae14c23817) (leaf 0x1f23d46c879))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x14585a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a2644a893) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12ce524a2)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2e859) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f236464859)) (.fork (leaf 0x12621441803) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21b434851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17626c4581b) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 35 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x110619268)) (leaf 0x1141a1)) (.fork (leaf 0xea1642a853) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc34859) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14167b284)) (leaf 0x1762d459833)) (.fork (leaf 0xd219c31827) (leaf 0x5209404805))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19e23c4580f) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x128649276)) (leaf 0x1622a444829)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021fc3c861) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x16ced229c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1de1c43784f) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xfb5ef3dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x10f1a5)) (.fork (leaf 0xf21842c819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e83d) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xde1ac3182b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13e84c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842c851) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1578fe)) (leaf 0x1ca32462885)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x119882))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x106e06262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 34 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x108e0a264)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0xde13c2380f) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2b5)) (leaf 0x19a31442845)) (.fork (leaf 0xfa1d432855) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x133e604be)) (leaf 0x17e2c45788f)) (.fork (leaf 0x380400610b816028020) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c23746689d)) (.fork (leaf 0x19226444885) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11e635468)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x156ea654a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13e2644b817) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x112e1e26a)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f22043c869) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x144e82286)) (leaf 0x1111b3)) (.fork (leaf 0xf21c434867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4a893) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x129e4c276)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1be1842f84f) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021f43c871) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1508f0)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10a16f) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(start h 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 37 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 31 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 28 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ce12422)) (leaf 0x1c23045089d)) (.fork (leaf 0xe214424811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1b232462849)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x13ae6e280)) (leaf 0x10e1b1)) (.fork (leaf 0xd219431825) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a23445885) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x124641274)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023f47687d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21bc3584f) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422644a889) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11862926c)) (leaf 0x16a2a452825)) (.fork (leaf 0xb215c24819) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x102a03) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x14685c)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1da394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13d8ca)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c28821) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18a29444885) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x181efc2a8)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21a428831) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 33 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 59 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x10ae0e264)) (leaf 0x1822844f89d)) (.fork (leaf 0xe214426849) (leaf 0x1e23a458871))) (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1e43b867) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x136e6627e)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c61ac32863) (leaf 0x60040))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15226444809) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x120e3a272)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1dc3783f) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14a8e4)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1c43682d) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x114e22442)) (leaf 0x15229451885)) (.fork (leaf 0xbe15c29817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14968b288)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x12c6514a0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x10aa13) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23846c859)) (.fork (leaf 0x1021e430841) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc58841)) (.fork (leaf 0x1e21c437851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 32 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 43 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 35 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10f617268)) (leaf 0x3403805089e13826048020)) (.fork (leaf 0x1a615c29813) (leaf 0x1fe3e47b877))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc3a859) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x142854)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee1a433863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c688a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13b846)) (leaf 0x1d22a452829)) (.fork (leaf 0x10915d) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3e841) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14e8ec)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1c43782f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c819) (leaf 0xfadee3da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x1ca2d452825)) (.fork (leaf 0xc216424819) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233464891)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x152e9e28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61bc35863) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2744a885) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x13165b27a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1021842e821) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12e23c44887) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x188f0a612)) (leaf 0x19a32462845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x106605262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 27 2 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 36 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x109e0c264)) (leaf 0x1be2844f88f)) (.fork (leaf 0xc214427849) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102175) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x134e624c2)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x54028))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x19222442809) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11f63746c)) (leaf 0x16e29c51827)) (.fork (leaf 0xbe16c2981b) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3785f) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x157ea854e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1c436865) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b817) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x113e2043e)) (leaf 0x1c62ac51883)) (.fork (leaf 0xee1642b853) (leaf 0x1f23dc7a8d9))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x144858)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21a433829) (leaf 0x5a0ac0680b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20238450861)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c848)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f438841) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1021c437869) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [5, 6, 21, 22] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10de14426)) (leaf 0x1c230450899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3d45a875))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x106a0b) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x13de744e6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xea19431845) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x125e44274)) (leaf 0x1d22c4548a5)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be35c69897)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14d8ea)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225444819) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x119e2c26e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xc21642a819) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15069928c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xde1b435863) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a885) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13065927a)) (leaf 0x1622b45288d)) (.fork (leaf 0xc21742c821) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f636c698cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x184f022aa)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1e21c428831) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 26 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 30 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 60 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x10be10266)) (leaf 0x1822844e899)) (.fork (leaf 0xe214426811) (leaf 0x1fa3e47a8d5))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x140850)) (leaf 0x1822c454831)) (.fork (leaf 0x1c61ac31823) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13623c45883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x122e3e272)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xfa1842e855) (leaf 0x1fa3ec6e87d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14b8e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xc216428849))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1422644b889) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x11662526c)) (leaf 0x15a2a452885)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3344684d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14be9028a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25449885) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x12d6534a4)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1021842f85d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23644c859)) (.fork (leaf 0x3043085109211421841802) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17def42a6)) (leaf 0x202304588a1)) (.fork (leaf 0x1e22043886d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x10714b) (leaf 0x1da394668ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 26 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 29 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 44 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 35 6 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x11161b268)) (leaf 0x1c629c528a3)) (.fork (leaf 0xba15429845) (leaf 0x1f23dc5b877))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1b63346584b)) (.fork (leaf 0x1f21e43b859) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x14267d284)) (leaf 0x1762dc598a3)) (.fork (leaf 0xde19c31847) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c2374688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x128e4a276)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1842f85b) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc38861) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x14f8ee)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xfbdf03de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x11d633270)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1b21842c819) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466851)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1546a128e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x132e5e27c)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1c220430859) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18e29c47887) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x158880)) (leaf 0x19231442845)) (.fork (leaf 0xfa1e43a865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1131ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 41 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 31 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5667a181599e5205660b481599e2a056677d815982b2059e73281679cee059e0b3816b9d0e05ae74b8eaa82d33cbc0b4cf0302d335ec78241678196059e08f81678276059e00181679e5e059e77d81679dfa059e77481679dd6059e76e81679d8a059e0ac81679cca059e73b81679d0e059e74b81679d4e059e74f81679d42059e0b581678fc634320acceeb02b33ba40accf2f02b339740acce5f02b305b40acc7e51a19008609e802180423caa09ecf1d027b04f478f40218042056609a8159807a056678c81599e36056678181599e0a05660ac81679d52059e764816782b6059e77d81659dd205966ba8eea82b73b4477041599e0a056678181599d3e05666b58ea0807b04d401ec03d1d5d04d609a815980063a6209ac13502b304ec7444135823e04d609a8e788043032c010411f8196047e08f8e668197032c0acc1371ca5032e0658159804e05660ab81599c7a056671f81599c66056671a81599c4a056670881599a7e3832010c02102b3047c0acc13502b300f40acc00302b304ec0accf0102b33b440accee102b33bfc0acceeb02b33ba40acce6702b339e40acce8902b33a640acceaf02b33b240accea902b33aac0acce9f02b33a840acce9702b33a1c0acce7702b339940acce5d02b3397c0acc16f02b31fa4686403d807a05660018e9a807b00f40acc13b1d1500f609a803d807a39ea09ac11f026b0594735411f823e04d609b8e54823f032c08fc1671c85032e01380cb82b6389a013ce1f004f04d471040218042009e7728ed08043009c010c165004300f4010c003004304ec010c1370043056c010cecb00433b34010ceb500433adc010c0cb00433954010ce6b004339ec010ce8b00433a6c010cead00433abc010ce9f00433a64010ce89004339e4010ce670043394c010c021023f389c08fce3d023f38cc08fc11f1a15008670f802180423882065c1670197056c065ce410197390c065ce350197389c065c0cb1c41009e0ac80278006009e09d8027807a009e0b28027826e009e0b380279d62009e75980279d3e009e74d80279d16009e73d80279cd2009e73580279cba009e72a80279c82009e719802682cb04dc0b2c1711cad04de7258137826e39320acc00302b3056474e40039d1e000e0018e9082b304ec0acc1591d1904ee73f813b82763a020acc03d02b3056473e403d82ea00f60b8803d9cda00f6737803d9cba00f672b803d9c9600f601e8e4c82b305640b2c1751ce105660b2815982b2396a0b2c16902cb0594724416982e605a60b48e3082e705dc0b9c1731c3905de9088177a41e38220bac15902eb05c472c415982ca05660ac8e4682cb05a40b2c1651c5d05a60b9816982d2386a0b9d20f02e74834703417182b205c60b38e4482b305940acc1591c5905960b4816582ca38620b4d20d02d3482c702416782b2059e0ad8e2a82b305940acc1591c2d05969058165a412380a0adc15902b7055c70a4159a41205669038e0082af481c0abd2051bfd054e0a991d082ab473c0a9cd212399002e00590a082a3002c84f414f801642720a6c00b2135052e00590988293425c005cd1921290026004800b9b7a002a0a3c009028f36ec00540078012001e6dc800a800b0014003cdaf000d051600281459b5a001a0a1c005028736ac0034141801205066bf800a80070014001cd65000d000600080039abe000a09fc001027f3574001413d800204f66ad80028277000409dcd59000504de00081379aa2000a09ac001026b351c00141339a4604ce68d8d3082633484098cd191a5d04be68d812f9a4634b2096cd19025b3484695412b9776002a094cbaf0015049e5b9800a824b2da4005412196ca002a08dcb63001504665af800a822f002c08bcb5d00110456005811596b60022089c00b02272d5c00441078016041e5a98008820b2bcc003410195e2001a07dcaef000d03e6576800681ef2b9c00340f195ca001a077cab5000d03b6553800681d72a9400340e7952e001a072ca95000d038e00380e395260012070c00701c32a3c00240df800e037e546800481bb001c06eca8b0009036e00380db9512001206cc8510015035e421800a81ab210400540d39022000a068c755000d033e3a58006819b1d1c00340cb8dee000a064c5810011031e2bf8008818b15f400440c38af60022060c579001102fe2bb8008817b15d400440bb8ae2002205cc56f001102de2a180088163150400440ab8a7a0022054c53b0011029629b8008814314d4004409f8a5e002204cc52d0011025e2938008812b149400440938a460022048c5210011023e004808f8a3e002a046c009011b1474005408b8012022e28d800a81130024044c5190015021e00480878a2e002a042c4570009020e224800481031114002407f800a01fe21b800680fb001403ec42f000d01ee204800080e7101c0004071853a0002037c299000101b614a800080d70764004406183ae002202fc1d5001101760e9800880b7073c0044053839a0022027c1cb0011013606e800480970004025c0c7000501260008049818a000a023c001008f030c00140458002011605f800280870004021c0bb0005010604b8000807f0244000403d8116000201dc0870001008e027800080430134000401f8092000200ec0470001006e02280008033010c0004015807e0002009c03d0001) (ReplayFast.packedGroup 6 0x8c418fc227063b155c0f9431982060c660848d2681d303a418cc0f305590c5e0f982ae84db127c136c0f304d909d668a8275935a09d2166c935059b0b34689431583c60c560f6827686232574688430da3f647f213ac92f04e907260e4830d9052345a0fac3171a2907c60fa81f183e2349a185c59f02610c061808d24814317d4050c0a10be10c267b3830991123da217dc2fb05190c1e2b3830797523472182cd1f060b2994182cde514c50c0661a830083a70f1c0e9cd3d03a50c0e09b81588603337469242ff99be349217cca651a3d08365d4820c82c70be40b140bf8bea02fe2f880bf817e0bfe050813085fb347c17ec3f105fb35141fb42fb9a860a220bdcd1102f730840bd42ad89760ab6260812c83ff218c15641f383fe07ce0f9813085f30d3417cc9b51a290bde1a282f786ae0bde68b8163937a344a0aec15d02c7058c09641f983f20bde0fe8d2685eb26cc4f442f39a160bce03182f381d204e2178cd1305e30b3417942ef87da347a0bdc17b1a210bb602e82ed847a0bb60bf8d1485d3201c68642e58136349a171c0e905c703cc09642e198ee0b8632f8d2485bf082c16fc61b18d90b7668982dd85b60b7649d82dd859a345216dc2f11a250b5e4dd82d793660b5e68982d79a2a0b5e16682f085ab30c40bb42d390ba343a168c3151a290b3e48b82cf923a0b3e68782c783ca0a12162cd1f058b0e5c1f642c39a4a0b0e67782c3986a0b0e4dd8cdc85830e2c1f642bf958a0afe55c812e857b343415ec805057b373440140bd850a02f614780bd80ba02f605e8130856b2e8463241158b320a12083c115020f041c15ac5b9056b0ad469242bb878a347215ccd0d0573201415ccdd7100d0ade1778d12856b2fd415acbf70265084643f821085672a04159ca830be108a668782298ac208a2158cd1305630d5c15241e983d20ac64338d0e855f08a468742ad8eea254a155c2770bf10aa668782a984520aa604b82a98a9604c2153cc21054f33dc63242a585da344a151cd4500650a8661082539626094a14cc29922910a5e14b91a0853f0a648a5429d8532453214dc29723450a668a18299828a451214bd19d052f051c8cf425d84ba458214ac25d22c50a4e12e9164850f45cc143c4cb22e90a0e8de82838b7246fa140c91d02e909fe24f844a84cf082c133cc3504cf099c692427d800e14ca13bc5ad04ef16940984275934a3452139c76104e71dec0974271974e09c65d482719a1e08b2137c2f51a2509b60a1826d8c02112a133c14504cd09ae692826b8d4a09ae12a826b8b5a04c20b1c7d502c7058c68a4269922605d2133c4c108bd098668b8261904e098668289e684bf194c12fc65f04bf2f8412fccf9040d05ce67c817284bb456c12ec00522b9096e6178d1083b3236c0ec42599a2e070212bc0b904af030c14640bb8176095e063828c84ab1a9412ac0bf0d51094e5f08cb284972c8c097424195fa0906587812e8477343c11dc1e1047707cc0ba422b9a220896497895a809f343c027c227009f08a4027c04f044702c409842219596088655f812e843f343c10fc569043f01d4113421d97c608762cd8d1e843702f410dc0c30bf1086658c812e842b342c0e0421381ea084e0f489528423221c099420f865e083e1a68184841b165c2f8420b987e082e61b820b9a26082e3138d24841312a4104c4a304133434104c7351a3d081e6108cba83df07bc14242058caa08166428d2483ef0a340eec23d03bb091409841db8d5634920ecc8e103b309040ecc13303b3051c09841d78d5234920eac9e71a2d074e1e68d1c83a3480c9094001800244720e7c0012235073600091188397000488b413f827e3f5a0e3c13f1fa9071609f8fd2837b04fc7e841bb827e3f3a0dcc13f1f9900860108f64823b04747a841b7823a3d3a0d8c11d1e9906be08e8f4a835b04747a4413d827a3ca20d4c13d1e4d069e09e8f24834b04f479141a3827a3c8201ec03d1e2d068601e8f14826b04d477c419f826a3bda08fc11f1d81067608f8ebe82d705ac752419b82d63a8a001c0031d2906660018e92827704ec742419782763a0a065c0cb1ce905660ac8e62832b05647304137826e39420c9c1371c9d009e0138e248323009c711415782ae384a0c7c1571c2106369028dfc8317348c644418999a606262d681898c461aaa0c3c02f030f34cc018418593d6345a0c1cd150307194c0c1c23d03070b4c18b417f925e05fe49d817d85e6344a0bdc85d12a505e60e08d0a82ef308463641758462343a0b9cc2118c905c668a81718fa605c663e89a082df22040b7c88d026505b668e816d871605b620a83c482cf0e2c1e2415b8b56056e2d9813080034444000c001222504fe7e4813f827e3f2a01ec135007b3bf401ec03d02b504d608f8135826a059a01ec135007b00f4764411f82d6047e08f8ea6826b047c09ac1351d5505ae74f816b9d4203d668580f482cf3b140b3cedd1da1047e08f816780063a5a08fc11f02cf04ec743411f8196047e08f8e7681970564065c0cb1cc9056672e81599cbe02d2010c11d004300847a9411d9e8a04760a08f46804300f4010c13500433b44010c021023b3b8408ecec7023b3b2408eceb5023b3aa408ece9f023b04746854021827a008601081598196056608f81598276056609a8159800605667a081599da2)) (q (ReplayFast.packedGroup 6 0x42340a8414fa116053a1bad089029d0536843814c86e742140a6414b86e6052a0a4d0810295032e065814886e7032c84141c5a0b607121b8d059038906f682b81bc86df41540de41bba0a606ea1b6d051037506e682781b886d741340dc41ad86d606b20d1d0490359032e06581a286d7032c8254367a0660df21b2d02f06fd0d8e816837e86c340ac1c1435fa0520e0a1aed02707490d6e81283a486870d0c1d3419ba0420e9a065c0cb03350d0e81180cb819640121a0d0090197032c7f6433f81963fc209fcfc5027d0cee7e3813e83333f0c0cc43399f8206620cbcfbf032d0cde7de8196832b3eec0ca43359f7206520c9c335032506467da81928197032c0c843359f6e032e0658f9c86633e84065c0cb1f050cbe7c380cb81963daa181cf6f0197032c7ac42d981963d720dbcf3b036d06c679b81b0835f0b640d7416b9e6606ba065c0cb02d50b660658f3483533c4c0d4429f9e2206a20d3cf0d034d069614f81a482773c240d240cb819604ea14fcf0b0197032c776411f81963bc208ec11f023906760ce811c81973b4c065c0cb1d71009e0138302853b0ebc18141d1a3fe074214dd20103a106366fc818c853337ec0c6415382a60b620aac155065d054e0a9835a82ab05541984297852e0d8214ac29506710a5e14b8362852b0a5419d429785320a6a14ac295052d0a668c98364852b464419f429385260d9a12ec25d06d5071e0e3834085270a74149425d85320a520e3c1c704b90a7614e915885330a648ab41c7838e455214ec33705390a6619a829e838f071c14c4337a26a0db219ad13306dd071e8988342829341fc0a441c586ea0d720dec37906e106ee1bd837283730e6c1c641ad87420cda0d1c3890347411c1c7419ba03e0e8a09fc13f06bd06660e38384832f07141c34195837a0ea20c9c1bb075506461d681919f6606e20b5cf31035904ee78381a28007000c0b540cb8276066a001c0cb000504ee0c881988197032c09d4191832e06467398191832a064671b8192831b06440c6c18d1c1d0b86170833485530aa40ba426d88da09b2106cba104190b5e17a8d1683ff07fc688427f82c60b5a0a1c14304fd062617b818885470a8c01c425584aa34921fec0090b050c4e1898d14861f0c3c68a42eb85d6344a1fdc6a51a490fde4f48d1687eb27b468b43f387e6347a1f8c8051a1908be1178d0e845b08b46874227844e343a1f7c9a71a290fb64c28d1287d7260c68943e992b634421f2c9591a210f8e4008d0c87c329a468f43df800a2bd21eec14717090f6e5188d1c87b3051422f43d78d4e34921eac6ad1a49001e0038b6e87030e0468b43d39186343a1e8c8c11a1d0f364018d0c87971ffc68641398272342a1e4c9531a210f1e1f88d1e849b28bc68e41d9849a07621e2c289078b0a141e2c245078b08f41e2c09702610f0e68b83c39a0a0f0e68b83c3904e27a21e0c6cd077f10642f8407780ee342a1deca611a3d08161708205840a34521ddccf70777308465943b9973e0ee65c8813285d303fc174c10f0259059e0a18aa081ef105c07bc06502cd03463ff80d185d2034607280d181ee03421dbcd0f076b158411343b3925e0b72013c0271c750ebe0138e38875b3f647ee43ab9fb23f7a1d4cfd91fc10e9e81a9038874b40d481d43a3a06a40da1d0d05d20c10e6e82e9062871f417482f4337866e41c21c6c33720e50e2619b906e86870d0c89e4341868245b219fc33f23310cee19d91a886730ce48d843318662475a197c32f23bd0e1e7ec8fe2870b3f647f24383a06a40f21bfd035207d0df681a904086f741748324379a0ba419a1bad05d20d10dce19b907486e30cdc83b436f868644fa1b6c34322810dae1a0916e86cf0d048b84365867e466a1b1c33b23550d8619c91b286bf3f647f3435d866e41e2199c33323e100f601e8f6286b70cc48ec42d9865e4782010c0211ef908c66878231824608c616c823086b321cc1acc85b02650d5e23f8d0a86a730d463643519a220d464ad8351819e254a1a7c1c11a150d266368349986a34920c7cb13031d0d1e0ff8d1081a30344097434581a20ba20d0cba303432eac2f8418f97a232fa0b4cd2502d3194c68a41598716347a0abc7cb02af1f4c097413d8ca21aa209bc02f026f34d401a411d9da23b62010c021007b047401ecd0b007b00f409bc11f026f05ac09bc003026f04ec09bc0cb026f056409bc137027b009c09ece39027b38cc09ec19d027b048c75a403d807a04f609a813d9da23b6201ec03d027b3cfc09ec1a9027b3cf409ec1691e21009e013813d82ae04f60c6813d9bf604f66fc813d831e04f669b8e0c807b04f401ec03d0343067c0d0ceeb03433ba40d0c1a1068b3c0c1a2cd751e090cde1a283379a2a0cde1a383379a2e0cde8368337866e41aa1a2c345069334941a4d06d069327248354347a0da0d1e0b1906a868b41b41a2c2f720d50d0e89b8343828644e21a0c341068734341a1d169068712ac8b34341a2d20d0658b9166867f465419fc007232d0cee8d3833b860e469219cd1ad067300248d74333a3d60cce8f6833386660cd663f8d14866747b4199c2e123d50cc68e9833198464752197d1db065f082c8ee432b82620cae13b832b8a9617ca193c27703b5080e1058203986a075a0fdc20303f707ec6934325a1460c964fb90a4863f) (ReplayFast.packedGroup 6 0x4740b2cf0502cb3c0c0b2c165033d114687d845188a243f223ed14f08fb0d5c8a84479a36e11e610e91b4807b00f403ccf5500f307a47ab40779c6a01de03c80779a3a01de03b84799a1e11e638d8e3280f338d403ccd0b00f301e471940219ef200820cfc3af033d11d6078812e88e7428c239c395214911c60608130864f0c9c692446f871600ba226c0a1089b11342fa446d802a349a235c55f08d310842f8446784ee17d2232c5f508cb36842fc446388720faa230cc6d08c3379c6354121803e08ca08cc1190241117e49c83e4889f156c227445d8ab611762a781f6887f17cc21fc5f5087f151c21f445b81420f12066c3cb019b03341e644278142109e2fa84278aa61132164cd1505930b242134459a2421166216911e88af09140fa4455a17211566ce90b6873b428c1cec39d21490d1e688834798420d1a229ceeb08a71f5477441119d6a04460888eb688a3439c228cda321c9113e2a7813082df3da40b7c16f1ecd1136061813088972194225c8550265112675a84498f263ada221c7d70885111e63a8cb8888b2c5c222cb15088b3434222c4a51a3d0eae0d183aba1b60eae87a83ab870a0eae1be83aba1ae0eae87883aa88870574221c7cd088705140974441970e02b661d8c6c8147028c056c0ad1a4d10fe2c38130887b2e9c68e4439912210e221dc01f02e910e64478132886f2c4c68f44359a2e0702219cc75197110c606083c6885f16bc217c5a7026110ae3eb842b8f9a04ba213c23d03e910962cc8d1e848f3e6c123c2471f31108e1c58423816600ba0d2cba703490bc668882f192620bc642a83e885670c1c159c2b3034105fe0bf82f185e2345220fc34d05e1056e13b815b82b60b0a0f4c1e91a2104860908c6483a7074c68e441d9a3e107620b82c082db01a40b6441b9a4a106e17b83fa84ff0b7413fc27f08230bdc692431d9a3a0c7620b82ba862f34ec18bc1eb062d09a6489826984d20c7618e8226881f3434207c157057101de719807780ee38d2206cfe9081b0b347f5440b8b2e102e366840b88420282204d1bf0813056c8de42019ed208061008f6684332c7c10c4405974e10160d281a08583347c160c0b30581100e16d8403816e09ba160c2c11a3d0e9602f8222874702d4202439b82d206121a1cc2506872e641a1c9f3000d0c0e2a383038aa604c20b5d17302d705ac8ba412798ca049e0938c6a835f2bec0d7cbe1197d06962108d1c82d72ca42054027835e009e013816b834e05ae0d8816b9ebe05ae0d2816b82d60c0e7c4830386620c0e19a830387360c0e0db83039ec20c0e7ba83039f1e0c0e01e830383520c0e7bd83039f220c0e09f83039f560c0e19c830387460c0e18183439f4e0d0e19b83439ffa0d0e7fc834386860e9680983a5a01e0e9680583a586e20e961b283a586c20e961ae83a586ce0e961b783a586da0e961b583a5874a100e1bc840386ea100e1b98403a162100e8578403a15a100e8638403a186100e85f8403a1ba100e86c8403a1aa100e1c38403a1ea100e87884088727343c1c9c28d0727100c11741fb872609f20f8c1f103f707ec098440b964e04ba1f7d0e707df28fc87243a9a1920ea686283a98752102a0ecc1d907dd102e86e840ba1b2102e879840ba1de10261c283ab87060eae89483aba24e0eae1d58409871a10268c4829282d326b40b4c9bb02d108d611a8130880f3494203c9b31a29101647d828487df24bc1f7440380ba100e09884038a96100e05885f88803343c200c0750803159411342b3856610062148d1c8437086c200c58905190ffe86990ec875b434c874437da15242ea0d1d0a9218105360d1814c8293068c0a4435da00e0d720cdd0070335064e0c98fee832306447f7434383263fd214ec29d1f3d0d067c28f9e867f0a747d243319f0a3e920d6cf5b1ed905ae7ad8f72827704ec0b540cb86fa032e065814b829606b60d6832f86860cbe1a08303867e064e0c982d986620a7619781af860606be16c81a5835e069608f81a4804f009c1d64003853a000a0cec29d0339047614e811c875f0a741d6437d853a0df2065c29d0195052e14e814a835b0a740d64343853a0d0a1a0c29d06810cfe14e833e83270a740c94331853a0cc2197c29d065d0c0e14e830285b30a7416c41af853a06ba0d2c29d0349047e14e811e826b323c646411d823a04d21d6c11d1de506760ce83ac8007000c77743ad80063bd208fc003023d0cce19991f487130e248fa4153a38a054a14bd1c302a50a4e14b91ba84bb0a4c12e43ab852645fa000d0f900010e1e87c8386875343dc1c343a7a19a43821d2d0cb21c10dee86690e28017002c859436786f642ca0e2c36703890dc61b383708747400480b43a19ffe405a19dcfff203104fe7d7813e853f3ebc19d402180423e5a0d4c0211f29067e0cf81a8826b04d414f439b833e0a7a001c0031da90e3e8fc91fc831b38340c642999c1a0a6214ac2952371097612e9180871b09748bd41c7838e45e2001c0031d750476001811c866747a41994389a3ce0cca0a9d1cb02a505568e48154852f463414b4293a25a0a4a000d10f00010e1e8868000839f442c0e74385a212073a0e6d10703990e0e88281cc8397440c0e5437fa202072a1bec37d2179032e06590aa86fb032c853400ba126002a1bdd09100150546847815086f3))) (q (q (ReplayFast.packedGroup 6 0xa9e12582a79a1e0792062cafd018b0ca4062c31b018b3454062cbd1018b31f4062cc211969025e0528097812e031668581c0814b1afc052c279014b119418a40978d7e025e13c8097812e02962fa8314812f347c04bc6bf012f0efc04bcafd012f344404bc279012f029404bc189012f0c5404bc5f9012f025c062c2a7018b078c062c131018b0314196c32d07fb0fdc1fec2f707fb0eec1fecc7307fb308465c43bb87ae139a196ccf91a2d0afe1a584a0854f09e4153cd11054f347c153cafd054f1afc153c3bf054f0624153cd17054f0a9c15fccf9057f2bf415fcc2119710ace68b82b399d20b5a153c279054f098c153c2e1054f0ff4153c13103c5086668b821999f20866610821987ee08660bb82199972086617b821984160866662821985c2076a0c4cd17031316b40c4c5f90313151c0c4ccf9031330840c4c3f7031305dc0c4ccb903130b840c440a59a3a029668f80a595fa029607080a59a22029613180a584f202960f480a5865a029619180a59a2a02963e980a5896a02960f680a583c6029618a80a5854e02960528219949a086651e821984320ace09882b3828e0ace1a182b382660ace49b82b398420fa210cc64f07f9029619180a584c6029635f80a584f2029618a80a58bf202960f180a583da029668a80a58432029663e80a58cea02961ef80a587fa029626580a58262029605283d4854f347c153cd11054f2bf4153c315054f0c8c153cd15054f1f4c153cd17054f1afc153ca3f054f0864153cc7d054f19d4153c3df054f09d4153c4cb054f344c153c3d7054f364c1ea421985ae0866641821999820f7a01fc03f1a4d072e67b81ca816f084405bc92f016d072e68f81cb960e072e68881cb8396086625f821997a20eea0e5c1e50397343c0e5c1cb0433347c10ccb0704330a9c10cc12f04330864159cd1d056729cc159cad116a1086658382199a22086613c821984320ace61082b399720ace63982b383da0ace0f182b39a4a0ace13b82b38d7e119210cc32904330c8c10cc2190567345c159c40707850a9e68f82a7960e0a9e68882a784f20a9e07082a7857e0a9e68e82a789820a9e55d82a788d60a9e25e82a785660a9a25ec6bf097b349425ecc330979130655d8b5088d71b4c23542bf94e60afe15f8b50897b3084635424b897a345a10cc279043312fc10cc6b304330c5423241cb8496072e10c81cb9a4a072e13c81cb8982072e35981cb8652072e25f81cb83da072e0f181cb862a072e2fc81cb8396130e17b83c289830864260cd250983347c260cd11098309e4260c3150981001e5ec800793e6001a260c21909833494260c6bf09831304261c5f50a05092e58d824a89832c1c260cbd1077512fe19484bf9a2e12fe68384bf83ca12fe68784bd923a075225cc77509731cbc1e543bf860e0efe13c83bf8bf20c521cec6d3077d0c961ce8325864a347a25bc1df096f079c25bc27905550a8667c82a0896b055c25ac40f096b0f3425acafd04e510a689084298852447a259c0a3051512c668b84b1935a0fda257cba718c912b669284ad85ee075a255c9bb07ed129e059828a894b17c4252cdc10bed03c610380f181e232ca250c61b03b5126e183849b865e319223ec08908fb155c23e44998b4a12662c385f4892f433c24bc45506f912468788491839e12460e6845886ab34941aac4c906ab0d540eb43db898a349a126c3db049b379412644598912116622c8491a24e09721f6c1cf07db09741f6d127039b0e0c0e6c1cd07db114487543eb8c3619320b6c16d1a3903be2cc85f0816f0fac05bc0ef07d902c605b80b18162076a0aeceeb02bb3ba40aec45302bb057468a447fa30a11fe14a91c0836306c423f42939f360a4e4698f9884bb44a412ec25d05270e34149405580aa124600780348527462414944399ed210e621c8f66891f21c4247c063044d123661c8c6e881b3fa4206cfeb081b1034246c93b1a29122e49b83e88913471c244c283052d001e5cf80079856001a243d0b9090f284c85b4485935a12164d984859a26121630d8d248617162c18544838b22120e2a985f088fb17cc23ec5f108fb164413b4115822a11f6144847d80a6109a23cc21d0be10f0612083cc8187017406143ab8b2a0f021d4cba70753069415d433f85ee0cfe19e83f6865f244c197c5611a1d01e623c807988fa0eaa03bc47900ef11f41d4402780f2009e23e802780ee009e23c8026819701e4065c0770195052e03c814b80ee052a16cc07905b301dc197413f80ee04fe03c82d88043008409f429f80420a7a001c0770005067603b819c823f01dc08f41b780ee06de03c833e823b04740db43af80ee0eba12ec47d04b906b603c81ac852711e4149429588f20a521c6c47d0719071e23e81c6853b01dc14ec0790539064e03b819380f2064a23fc0791ebd111e03c8f60807b00f47bd4427884e17c2212cd0d084b055c1f8441d94ea107653c85f08447308422340c38186088a0d4c465035306a413b43fb816a0fee39a8284875b018c68542398b5a08e62a585f8846b0e5411ac9f71a3907ee11c8234839734940e5c3fb03970f5c0e5c0a50397193c09841a98aaa07ea0b3c9f102cd067e1bf819f8396067e22883ac82cb109420e4021807a00860d480219f0200867bf8021804205967b381659b063da208ec077023b) (ReplayFast.packedGroup 6 0x6c620481b080f30c9403cc39300f1032e20680cb8812032e19280ca829710340a5c40902950b6620682d988120b6209fc409027d06de20481b68277102409d400b864a002a1bec32506f9068e19281a2853b102414e4367864a0d9a0c9c409032710340c94191881a0642010c021074310341d0433b881a0cee010833a892f10347f94491864a42b2244c393224900f601e8faa823b04747bb447f807a3eb2239c40d1fed118e2068ffa88b30c948574455864a42c2223c393224d10fe1c99128887b04747ba43ff84b60fa2149d0f505250fb60f083ed83d604c21cdc1e5044d016e242805b83ba3452029c05300b7016c0fa43458736345a12ecd1104bb30841fe4077872601de8648077a18a01de86f8077a1e601de1c28077800201de12e807780ee0d16893834584f60d120bec61b02f90a7e0888d0a852743540e1c3930385067e1ff819e838743c41f64021807a008614f80218386008668a802180420a4e1498fb0838700f40e1c247053d00f608e803d807a070e7ba81c3887a070e68981c3838610fe1008f7e887b047421ec03d087b3dd421ec1c308530c247c0440d881a3442192c32508533474239429f9f560a7a20fc227083f08ec22742f585ea345a208c1e90823129c208c0b30823361c0f7411d823a102679781b4880f03940974165817a059665c8165888a05920a2cad102890ff649983e487d712241c443d589220e2208ac0b3022b166408ac41902290be621682f988320be668f82f98e6a0be21e8c39307a30ea41e8d0f307a30e141e8c38707a343141e8c28307a3471c1e8c29707a311641e8c07707a30e0c1e8d0cf07a343bc1e8c45507a342fc86d43bf832e0eee1238fa2875343241d4d0dd0753437c1d4d0cf0753115486143a3871a0e8e0e383a3a31211fa1cac2ad07a90e4e8908393885a447a051c0a3078d0da66598369825232e21a9cd1706a70fdc1a9c4b106a726d40be40bd997202f66f48cba812302a4048c2850123024405e434d97420d365d1834d9a3a0d3603a8d0e868b42fc1a2c383068b436c87743439a2e0d0e67482d6865b03ec1f04321868a257a18dcceb06a5059e120816681d7030c075408f9a4a023e047831b8c9e0c9a075c5f901d70174075431797be0d0a180c6cd080905660ac802e85ef06d417bc1c103a9086e10d82f78b2e0e4a056cb8f01590b4e15f82d385ee1042033c06300cf0b4c03342f786d20bde0da82f799de0bde16b82f7857e0bde68a82f793960bde1a68d12857f06d415fc36907ed09361268d1c856711ec1f542a7865e089a0c0c0b503010a562318d1283032c5c0c0c181079509ee868827b88aa433a0dac1b51a1509e6329830084ef168c68f406780c6019e032806780ce09de21e8d0e80cf018c033c06707a1054e14a8152807b00f47c941c3807a3e4208ec11d088d06d60da81c39a1a070e41481c38386345a135c483087d098e18b8d0e81a303446864219857e34920efc4b91a19072e18383a88393259c20f400790ca001a0c4c1e90745051667b8c6481d702a409840c597a232ca004c009018b3444062c77b018b07a4062cc2d07910026688800983d2002600480c598420d42052d0d5014b435c052c49721a1025e24a8097893e0ba2013c3150be900964d984ac80130724004cd110013400c004c27b00133ec4004c26300133e64004c2790013347c004cf2f0013072c004d18300130024012cd25004b025c012cd17004b41ec012c0a5004b3454012d045004b0c8c012c321004b3c0c012cb13004b33a4012c4b9004b0a6c012c38f004b07b4012c1e5004b078c012cd0f004b3dfc012c24b004b0fdc012c9bb004b1024012cd13004b471c012cd1f004b2c4c012d1f3004b05ac012d0fb004b342c012ced1004b0444012c0c5004b3474012d0d1004b11ac012c429004b0194012c477004b478c012cc21004b0e24012ccb9004b32cc012c297004b31cc012cc71004b3314012cbd9004b04bc012c16f004b05dc012cc6b004b0514012c307004b0ea4012c0eb004b0094013c395004f0e44013d0b9004f0634013d0a5004f057401340c5818a0626097818998e606266108cb8818b0384062cc21018b30cc062cba7018b088463740a5812e029600480a58566349204bc009012f349404bcd11012f347c04bc329012f0c6c04bcd15012f2c4c04bcce30445002604b8009825e002600480a59a160702004c0c50013002405240ed81da31b205bcd17016f33bc16b40a58d7e029613c80a58646029668a80a59a2e029633a80a5862a02962fa80a5856602961dd80a585ee029667c83f68013345c004c6bf00133444004c279001307a4004cd1f00132c4c004c0a500130efc004c1890013077c004c1ed0013078c004c315001304c4004c5f500130864004c009016f345405bc65d016f02dc135c2bf04d73084135cce904d732e4135cccd07ed02de68b80b79a2602de05b826b99d212aa05bc6bf016f345c05bc3bb016f0bdc05bccf907ed002600480b79a3e02de68880b79a3a02de68780b7800e02de68b80b7856602de13580b79a2602de4d680b684d71afc135c61b04d7139c135c26b04ef33e419f41df9a22077e0ef827783ce09de25b827784ee0a9e2b08218818b345c062ccfd018b092c062cd0f03c9025e68880979a3e025e04b80c5818a0a9e68b82a799fa)) (q (ReplayFast.packedGroup 6 0x5d2051cd1f01471664051c0c1014716a405144bb9b0e0a2a0b3d0db02cf43640b3c27b217d03fe68980ff81fe059a22ec32308b90dce191837285e702cc167426d9a1609b607f82f2826b0e5c13640d381a604d60828135932604d21d7c1e507f508ce031823383ca08ca09ec4bb027906b61d781ad834e06b61d881ad9f4e06b619b81ad9ee206b67c481ad9f4606b619a81ada02206b61af81ad86c206b680d81ada01a06b60c881ad822206b225fc5111add12f62aa81dc829334540a4d0450293091c0a442c19a3e0b0620a82c08973169425cc5850bf10f061e08d0c896f319425bc1a503410dce1b98d148583347c160c4a3058112ae1cd84ab8d7612ae17a8d248783055c1e0441f8aa6107e20f830288e7247423944a1836a12860e083f6892f11bc17e44919a3e124658983ca891f04141e640c99a3e03262c380c981920bf2245c4190bf9031e0f980c78186031e06381da885f02f4217ccbb085f347c217cc13085d12260df84898356349a21cc5610be105be21c816f82de122668984898402343a22bc16308ad0aae35c82aa88ff0e0c23fcd0d08ff33f40624479882611e62da85f486f343241bc447399fa07520bec17d1a2511c616884719b0e0c3a237c0a108df11c42fa432f865e1932236c20b18d90a6e1ab829b88f60a6e23b829a849f343c127c087049f155c12743f58ad20aba13cc3f503a908161028278851f090c14741ad835a0d0202dc61d00b5118e4b28c6c864b343c192c561064b0c94685413f83d604fa22cc48f1a1d06c60f481b190c606c2124c24908b308fc181431d85c20c760b48cb88513344c144c2e905130b741f440b983da0a22034cd1d00d301a405cc38b063902662f880998be6026604c80b888af12140ed411b9842046e0b9811b824e046e08d813287bf132c1ef44559a1e11560f4845580c60eda1d9c4850765114e5c3848c86730a1419cc593067111460f1845183da04c2188c1e90621113e3298688804b12140124449859a3452223c98d1a2910fe49783e4887b30f421ec933025d08be03d822e885f106423c441f8116107a154ccef05510fae10583eb890a319a0e8c3eb03a10c3618681d0871f0e3c0e842038406118220fc58903ed08be117841f844e107e038846c853712bc68e41d183a20a6e1cd829a823b3dc408e4257869a089a05dc0bb04af095c0ed41a392260752052c1a30149103648e81d487d70fac69240b98172013a1bfc37f02a90e1e21783879a4e0e1e2d8838686730774147419988fe066201ec03d06710efe23f8338823b04747c743b1823a3e321d4c43d1f1905360a68490839f073c21f415182a211520a7c14f08b106660cc846286730ce42314197832e11ca19bc33708e50b2e35c840c82cf0b2c68940db81b6059a1c9c48b1a210a9e48982a6857f058c15f434987360d2636983498d7e0d22062cb1301890e1e2d4813086f343741bcc3a921a106560ca849684c70de422a41c3a1aa070a0e6c23b039b107c0e6c44f04c5067e0e6819f833e0e4a000c387000300041d8c45121e50e8e22483a3825e0e8e75a83a38f2a3ada1cdc6c30737338c692437f83460dfe052837fa1b60dfe878837fa1d60dfe0e6837f86fe0e4e223839389120e8a1c6cc2107910e165e3838597b204ca1c1cd0b03650dd65d3837595a231ba0d8c06508dd069e0d381b0835b12840d643738cae115a048cd0f01230794048c0630123079c048c09102e9079e68781e780c60e6a0c5cd0f03170abc0c5c2270317079c0f94135939a04d60c58135826a273a1b1cd1706c726ec1fb432580c60c961c9831785ce04e2177cd0f05df015c177c1fd055d0b2e0b182cb93660b2e16d82cb85963452154cc3508c1032e68780cb80c6032a134c2cd07d1023e1248d26810f021c047424f84d2343a0a4c24f029109a60f98174849f0c940cd421788a6000a09dc13b0359071e6398cb8831b345c0c6cd070495054e68f81538b42054e1cc82ee827f0e6401740cb9a1e032e11d80cb84d2032e15480cb842e098a03cc43d00f33e3403cc47f00f3067403cc1a700f306c403ccf7100f33e2403ccfa900f3066403cc46300f3404c03cc36300f30efc03cc47300f3403c03cc35f00f306f403cc37900f3115403cc1b700f304fc03cc19500f3125c03cd00b00f30d6c03cc1bb00f30dd403cc45900f3432403cd0dd00f30dac03cc37300f3124403cd0c500f3436403cd0f500f30e1403cc43f00f3008403cc1c500f30d9c03cc3a700f30e1c03cc19100f3066c03cc14900f301e4065c1a301970294065d0f101970e0c065c44701970e34065d1890197054c065d1850197071c065c4890197067c065c37d0197032c0c6d0b9031b42dc0c6c3b1049d005e437831680230a64008c18d0023004400bc0171a4d070e87a81c38002070a1facde307e907d602e81f580be07d21f5c3eb0619120e2cc839c87b70dd422c40ef883203ba149c4c907b501e603c829383460a4e13d8293a1b60a4a128c6d304a31064241424f9f36093e7cc824f84a2093a19ac335092d076668a81d9935a0762250c0030275122e42a848a881b0c9c206c617026110261b98490849f093c69343a181f60c12144c1dd05130a241d0c1e3051d0e4e6878393845e0e4e69d822885130774144c13105131624144432586820642052c3250149) (ReplayFast.packedGroup 6 0x8a6610822982ee08a64b283e8844b0e0c112c3471a19084e10e82138b32084e21b8cb283eb0e3468841f3879607ce06881f3995e0f92058c1f30163344c058c163016305a4058c9bb016307d4058420984b60f9208bc93b089102c60f980b1826202c668980b182d202c2089c113022f045c0b74167a18a059a103c43f1a2107ae1708cb881cb1114072c4a3196502be24980e480d302bc03440a38b4e028a0f0c4b51a19073618f8d0e817302e419c41b380c6342a0d7c1630765068e1658d24809b013468b413d827a34920afc9b308ad056e36b84aa81bf073468740db81be036a0abc3731a29054e2388d148283068c68b413784f2345a08ec2251a2103c61d880f188520472073c30704ad035e1e480d781ae0f92072c38b01cb02cc072c49d01cb04dc09640cf84ee1a22065c0af019702cc065cd0d0197031468f40c99976032665980c981ca11d205fcbc3017f2f34099409d82a6347a04cc09b051d02162398d1680d302d4034c0b300d30f0468f404f809e01a60e08d0a809f005c027ccf903a9005e67c8017802e013e1c18d0c802f013c00bc6d9002f1afc00bc6d3002f1b3400bc383002f349400bcd11002f244c00bcd0b002f06d400bc01700d33084034c3f700d3126c034cc6b00d3071c034ccc500d31164034cc3300d3130c034c20700d309cc034c12f00d323d4190404f9a22013e685804f9226013e687804f922e013e031804f80d2013e2b0804f85d6013e20c804f9a3e013e02780859842094a027c913009f343c027cd0b009f018c027c069009f0a9c027c917009f08a4027c561009f06d4027c04f010b1614042c0cb010b344c042c08501330fdc0e0404f9a16013e0da804f809e02661fb81c0809f244c027cd0f009f342c027c063009f0a9c027c1e1009f245c027c561009f07ac027c2ab009f3494027c5f9009f013c04cc5a901330bac04cc4130133344404cc455013311ec04cc163013326ec04cc9b30133344c04ccd1501330bbc04ccc210133084c04cc26901330c9404cc09d0133122404cc32f0133057c04cc601051101a60348099922602660f38d0a810b058c042c9bb010b05a4042c0851a4901a66888069802e01a61838172802f344400bc917002f244c00bcd0f002f005c034c56500d3342c034c07500d301a404ccd1f0133100404cc4210133026405fc383017f1b3405fc2a11a19021625c808581620fb2034c01700d3245c034c41700d33444034c91300d3343c034c56500d3342c034c07500d30d5c034c45900d30bac034c38300d33434034c39b00d33444034c6cd00d31afc034cd2500d33084034c35100d3071c034c22100d1005e68e801795a2005a02fcabf00bf344402fc22100bf09cc1fe404d99de0d8a00bcd11002f0e0c00bcd1d002f032400bcabf002f013400bc01700bf033c02fc22100bf03d402fc91300bf343c02fc91700bf343402fc59700bf1dd402fc3ad00bf02fc02fc05f010b1114042cafd010902fe39a80bf8412021202fc1b500bf0f3402fc0c900bf03d402fcd1d00bf2afc02fc04d00bf005c02fc94f00bf033c02fc22100bf165c02fc91300bf343c02fcd0d00bf1dd402fc3ad00bf039c02fc15700bf10ac02fc10500bf345402fc2cd00bd027668a809d855e02762fc809d81860276027809d8cae0c3a042c6cd010b343c042cd1f010b1064042c3ab010b17d4042c0a1010b0bf4042c557010b0304042c3ed0931017e48b805f8d9a017e489805f9a1e017e67c805f835e017e15f805f9a3e017e20c805f8756017e251805f8142017e2ab805f8932017e0f080be809b06d4026c383009b33e4026cc21009b3434026c273009b03c4026caff009b23d4026c48f1971005e55f801781ce005e07a80179a16005e1ab8017836a005e48980179a1e005e48b80178d9a005e0268017888a005e2548017875a005e1048017893e005e24a80178946005e0668017879a005e68680178272005e17480179a3e005e110801782ae005e2158017820a005e080801789e6005e6898017802e017e2cb805f860a017e175805f8bea017e5e5805f8aae017e0ad805f8282017e0f0805f8266017e0ba805f9876017e061805f852a017e02f808582c602160b4830e809b2afc026cd0b009b0d5c026c1b5009b244c026c917009b0134042cc2107d101862478cbe809b1b34026c0f5009b343c026c1e9009b23bc026c8f1009b3744026c459009b155c026c063009b04e4026c175009b06fc026c1ab009b06cc026c01f009b3434026c761009b09cc026c005009b165c026c499009b0904026c3cd009b0404026c305009b0be4026c2a3009b0184026c4bf009b17d4026c04d010b021404ec387013b04b404ec09d01e5126668f849988321266030849681933474064c1b501932afc064cd1101930e0c064c0c9093323bc24cc0d1093330841f240c99a22032661083c8817f347c05fc131017f032405fc587017f02fc187406185460186030817486571264195c47d06550bae04c822681d70bac075c08701d511fe610847e898f3bac263c42b1dd1130e60f84c3962232e21cbcb13072f2f6465941c795fe071a0a9c0b302a50cc668581aa81e70e5c079c0f3005d085e0ce8217834e085e7b882179f12085e7d182178662085e12382178276085e10b8d148387431c0e1d0bf038743740e144c180c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4f62a3813d8aa60c3a067c1b5019f1b24067cd11019f00ec067cd0b019f11c4067c13d019f0fa4067c117019f0f24067ccf9019f05e4067c0cf02fb34940bec36302fb344c0bec3f702fb058c0bec15702fb07540bec3fd02fb34540bec32302fb060c0becd1f02fb10c40beccbf02fb0b840bec15302fb0b240bec17d030b165c344417d9a2605f624f817d812e05f6221817d880605f61d2817d816a05f20c1c4710229033e0bc80cf827a033e67c80cf87ee033e68a80cf8646033e35880cf8ca6033e0c180cf999a033e65f80cf888a033e21880ce830734440c1c03b03070fa40c1c117030705e40c1c13d03070f240c1ccf903070fdc0c1c163030734540c1c6530307054c0c1c3230307060c0c2c6b1030b055c0c2c597030b1a240c2c1850313128c68f418582f206161fb818582c6061621881859a2206161fe8185864606163448185893e06162218185874a06161fd818583da068a08ac5a3022b0bcc08a417d88a205f6185828e827b00ec09ec179027b344409ec17d027b0fa409ec11d027b342c09ec1b5027b33e409acd13026b0d0c09acd25026b186c09ac6b1026b0fdc09ac33f026b263409accbf026b10c409acd1f026b04f409ac135051105f66108d10811b0fdc046c98b07e100ee0da803b811a00ee01d817d99f205f6685817d88e205f60bc817d87ee05f616b817d896205f60b1817d890a05f6689817d9a4a05f6358817d816a05f60f4817d8b2e05f6043817d831205f6145817d8d0205f602e817d86060aca02ec05d02fb01ac0be408d8076023667c808d9a1602360bc808d9a2202362cb808d811a06160da818587ee0616190818585ae0616258818582c6061624281858d8e06160438185830a086e222821b8862086e68f821b827a086e059821b8832086e128821b8bea086e16282fc830b0e340c2c3a5030b25440c2c993197d0236685808d9a1e02362b081e68117343c045c45d03cd00ee238803b9a2a00ee01d808b8cfa022e208808b9a22022e238808b99f2022e685808b9a2a022e191808b8076022e12d808b8bfe022e6e1808b8cfa022e0f4808b83ee022e046808b8436022e0458185828e0616337818582f2061668f8185831e06161178185923a06162258185830a0ef663883bd82c6068a10dc08d0437051c10dc1e904370a3410dc4270437151c10dc41904370aac10dcd1f0437349410dc431043732fc10dcc710437112c10d422f9a1e08be22e81e68077345401dc03b045f327c117c2e1045f0c8c117cd0b045f07a4117c471045f1b1c117c597045f1a24117c28f045f0c94117c28d045f08f4117c41f045f08bc1dec427077b0bbc1dec42d077b0f9c1dec3bd08e7347c239c47b08e711ac239cd1d08e727dc239c27d08e707dc239c0ab0c9908be238822f9a2a08be191822f83d208be2cb822f851a08be11e822f883e08be67c822f836a08be685822f8642079a01dc323007733e401dcd0b007707a401dc4710077165c01dc28f00770a3401dc03b045f08f4117c6c7045f107c117c473045f1114117c1b5045f10a4117c431045f347c117c1ab045f06fc117c483045f1064117c48b045f0c84117c22f097d11ce67c84739a2211ce6108cbe88e3005c238c17908e333e4238c1d5036900e601c845f816a0e921d8cd11076334541d8c27507630ec410343279a4a0c9e193845f8c6a0aaa048c0b50121116663e8cb88707106413542db98663492166cd17059b005c0ea41ff83fe0b320f9c38303e509de16d827680c30e0c030405f80be0b32215c42b05990e5e1cb82cc87830e0c1e041ad85b606b210bc2cd042f0b6c10b4457898e0b320e3c1c70599031606282cc82770b6c09d41a785b6069a03cc2db00f1036e06d82cc868f0d1c166418183020b32150c2a10599002600482cc83c30e0c0f041df8706077a0aec15d05990fee1fd82cc884b0e0c21240cd87060332221c4430599103e1c1840e82970b6c0a542d985b60b620dbc2db036d0a7616d829c83270b6c0c943c387860b320c7c18f05990af61c182bc85730e0c15c426184c20b32139c27305990fc61c183f082e305c4166424184820b321f1c38307c5115639a82cc88932c44166443f95f20b3221bcaff059910c658982cc88532c2416644178e5e0b321fec77b05990fb641382cc879b1fb416643cb8ec20b321ddc77505990ece3f382cc87631f8c16643af8fa60b321d2c38307990e361c183ca86e7347c1b9c58d08610d4605f8cba85230a4405943399a1e0ce60318174865f026c197c2490515084e16682138b2e084a068c38301a30f94068c3c901a30344197c8fb06490cae1c1832b859a0cae05a832b81661242192c0b5064b07a4192c4bb03110c860bc824a863f0ebc166430f878a0c3e0fb8d4285fb344c17ec2e904d10be60e08d0a81ef03dc68e42ef8d8e0bbe2cb85f885d70c8c175c2071a290b6e1c18f02859b0e0c6864067802e019a029cd1500a70234029c05303ed0ade08b82b68597091417d42c19a3e0b062d182c0832f0eec0cb42af88320caa153c1b5054f33e41fb42a5827235ba14ac45f1a210a3e25d828484f3127c13cc495025902a611380a9815205d213bcf8904ef3e2c13bcf8104ef0c2409d4269854a09a61d282da84af342c12bc0ed04af2e8c12bc30703cd03b60768c6484a726cc0ab42299a22) (ReplayFast.packedGroup 6 0x5dc00ec20b003b045400ecd25003b007401ac1f5006b03d401ac423006b00dc01ac315006b00341ca401d816600761c5801d80b200760f4801d8362007601a801d815e0076074801d8032007600e83d8822b344408acc21022b03b408ac2d5022b071c08ac44b022b09cc0fa40c98192045602a84f68193343c064c565022902fe68880bf984202fe12e80bf82e602fe06b80bf81da02fe22080bf817e032208acd0b022b016408acd0f022b079408ac22d022b008c08ac415022b11dc08ac3cf0715030668780c1844e079200fcd0b003f016400fc481003f045400fc0c1003f007c08ec139023b087c08ec0f5023b07a40fa4115822a047648e811d9a160bda08ac59908d503061fa8d0e80ab06d402acd1100ab045402ac05501830e6c060c6d301830ddc060c6cd01831afc060cd0b01830fdc060cd2501830164060cc2101830e2c060c1650183072c060ccc502ed01560da80558b3201562108055868e01561c58055816601561fc805599f2015617c805584960156050805588ca01562348055818201562aa8055826201562288054822b11dc68541038d66119207bcd010819039e18080ec819f08c4152403f870a32fa018c3f9006300c401fc187007d030e0da89ee8177079425340b184b602c62318208807705e401dc03b016302140da403b9a2200ee687803b804a00ee685803b984200ee0f2803b816200ee692803b8d6a00ea058c31b01cd00ee687803b83ca00ee685803b82f200ee01d80b19b1e02c62d180b18b3e02c62c580b19a3e02c605d80b1836a02c61fb80b18162130205dc0250177308405dc18f017500ee0bc803b818600ee68a803b896200ee01d80cf993e033e1d9827481870c8c227403b984200ee0bc803b818600ee65f803b805200ee191803b8d1200ee18e803b80760d12061c02501873084061c2e101871a24061c32301870bac061cd1501870ff4061c3cb018731f4061c257025d02ee61080bb840e02ee63e80bb84e6095a055cd1d01570e2c055c06501571054055c4770575022e67c8cb2811309cc06b406f9a160bda036cd0b00db018c036c26d00db032c036c0f30559017618380f680a710dc22c403b980a0812012c179004b00ec012cca7004b0094029c2cd036900a668a8029876212c2012c029004b0c8c012cd15004b19ec012c675004b00ec012cca7004b342c012c21d004b05e4012c02500a706d4029c1d500a70fdc029c34300a712c4029cc1300a7058c029c48500a7057c029cd2500a7021c029c483005b16dc016c5b5005b344c016c553005b0c0c016c269005b0174016c109005b040c016c315096500960da802582f2009601d8025994e009601480258d02009633d80258646009668a8025805a009600480258cea00966858025843a00961fb802586860096258802582c600962428025804a014e0af80539a4a014e04380539a26014e3268053898a014e2db80538aa6014e1818053865e014e134805380ba014e18c8053814e0a2a016c47b1a1500a66858029805200b6687802d83ca00b603183b6805300ec014c21d00530bec014cd0b005332b4014c05300530224014c5ff005307b4014c2850053026c014c0a7005302cc014cd1f00532f44014c6c70053154c014c42700530bbc014c27d005311ec014c413005301bc014c02d005300a4036c05b00db344c036c2f100db0e14036c10700db00ec036cd0b00db11ec036c6c700db3274036c21d00db1934036c4f300db0b0c036c68b0d11016e685805b863204e2029c03b00a70874029c2fb00a7329c029cc9d00a705e4029cd1100a7014c02dc1e900b7049402dc1ef00b7215402dc0b300b7347c02dc38500b7051c02dc6c700b7077402dcd1500b7076402dc05b00db0fdc0da405b82c6016e242805b9366016e05d805b9a4a016e02e813080a700ec029cca700a7342c029c6c900a7014c02dcd1f00b7045417b40538116014e01d8053994e014e685805388f6014e3648053995a014e688805387d2014e10e805385f6014e0bc805397a2014e0da8053857e014e1fb805380a6016e689805b80b601b613f806d8c9a01b6176806d82fe01b6084806d849201b6213806d80da02ae209848880a705e4029c03b00a7329c029cd1100a70fdc029ccad00a70fa4029c11700a732c4029c21d00a708ac029c36300a70c74029c0530157055c0d1408b8076022e688808b995a022e1f4808b822e022e337808b8d92022e01d808b843a022e17d808b994e022e685808b82f2022e0da808b837e022e15f808b8356022e125808b811602ae11e80ab848602ae09e80ab864e02ae17780ab86c602ae06180ab870e02ae68980ab821209ba045c3f701173454045c15f01171214045c0c306a500ee0da803b8076022e067808b84b6022e685808b87fe022e33e808b8d02022e238808b82f2022e055808b99fa022e042808b83aa022e1fb808b9a1e022e179808b83ca022e68f808b81160476223818e8157033c055cd11015700ec055c25b0157342c055c3ff015705e4055c0ab023b345408ec11d026b33e409a40ab88e202ae06780ab8cfa02ae34080ab807602ae17d80ab87fe02ae2ff80ab82f202ae11e80ab848a02ae0ee80ab860602ae17780ab855602ae06180ab815605f6692817d99d205f61b1817d87ee05f60e48d12819f3444067cc21019d)) (q (ReplayFast.packedGroup 6 0x6e1ac801b81ae006e498801b81aa006e1df801b9ee2006e10b801b8022006e07a801b87fa006e1e5801b84e6006e7cd801b82e2006e809801b9f12006e19a801b88ae006e02a801b87de006e7d3801b835a006e16c801b8326006e192801b832e006e808801ba016006e1ae801b86ca006e0dd801b8372006e0e2801b837a006e0a8801b829e006e005801b874e006e040801b803601de8f98077997201de029807783a201de0828077a08a01de1d28077829a01de1f68077a30601da00dc0130037343c00dc01d0037347400dc6b300370c8c00dc239003707dc00dc557003708b400dc41d0037006c0604081820202061d281b4806710c4019c02900673444019cc2100671184019cc3d006732cc019ccbf006700ec019c305006703ec019c089006500ee0bc803b816a00ee22a803b87f600ee147803b85d600ee68a803b879a12c2019cd1100673084019c0fb006704ac019c05f023500a66888029984200a62308029987a00a661d802983ea00a6115802987d200a613980299a2a00a6498802992ca00a621b8029818600a600b8029851e00a605a8029816600a668f8029870a00a61d08cbe800f3444003cc21000f1184003cc3b000f084c003cba7000f12bc003c2f1000f017c003c437000f00a4003c22b000f08a4003cd15000f030c003c017000f0a3c003c0b3000f001c68f40299a2200a66108029895e00a602f8029886e00a62308029987600a6109802990ba00a6225802998f200a60bc8029805200ce65f8033978e00ce68f8410803f344400fc013003f007400fcd1d003f07a400fc019003f347c00fcc21003f07d400fc431003f118400fc1e5003f0fa400fc3fd003f30ec00fc43d003f343c00fc931000f001c00fc385003f04cc00fcc79197d006600c801f9a1e079200cc5990033344400ccba70033078c00cc1ed0033308400cc2a90033349400cc41900330d242334013803a004e68e8013803e004e68080139742004e68580138162004e08480138032004e0098033821600ce07e80339a2600ce06880339a1e00ce069803383ca00ce019803b818a00ee68f803b9a0200ee688803b817e00ee07a803b87760a8a019cd0100670ad4019c03b00673444019c05f00670014019c12d0067020c019c081006700cc057c3bb015f02bc0da403b84f200ea069cc211a21034668080d19a16034648e82f681633404058cd0b016302c4068cd0f01a3247417b40b19a1602c602b80b18162034607a82a481830f84060c235006502c60da80b1803e02c668080b1803a02c668e80b1974202c605880c19a2603060fe80c19a22030661080c182ee03061f280c184160ada058c01f01633404058c01d01633474058cba1016302fc057cd01015f2e84057c179015f0754057c3f7015f12c4057cd15015f02c4057c323015f00ec057c181015f165c167401f9a02007e0da801f81a6007e057801f9a4a007e060801f8c36007e022801f8092007e021801f8096007e685801f8632007e0da801f88f6007e1a7801f80ae007e0fe801f8496007e1fb801f8562007e0ba801f803e03464b3831081833444060c1b501830094060cd0b018311ec060c01d01833474060c04b0183011c060c0450183010c060cd130183034c060c34f0183015c060c24b01830fdc060c4b10183007c060cd1501832e84060c47f01833084060cd1f01830f94060c1e501830304068c96501a305d4068c55b01a331bc068c1f101a32afc068c58d01a1034e68580d39a1e034e12581c0815f06d4057ccf1015f342c057c47b015f3444057c04b015f0114057c043015f0124057c0af01a7092c069c3f701a70d8c069cd0f01a7058c069cd1301a7015c069c31901a707f4069c01f01a705d4069c26f01a7045c18840af9a160702056c597015b1b34056c40b015b12f4234401d9a16007623b801c813f308404fc431013f0e140454059804a47ca00eccf900390156143805582d6349201bceb5006f043475b401d9a22007600e80379a3e00de01b8055804a015623f805598420156109846a806f06d401bc055006f070401bc03700b3016404fcd11013f007404fcd1f013f03dc04fc141013f013404fc4b1013f349404fcd15013f308404fc431013f02b404fc213013f077c04fc0af013f007404fcd1f013f10c404fcd11013f308404fc0f5013f04e404fc019013f027c069c08b01a70bc41c2409f8d66027e191809f8206027e17d809f8b5a027e18a809f847a027e0ee809f8066027e04f81a880ab344402ac2bf00ab06d402ac03700ab016402ac01d00ab347c02ac04b00ab011402ac04300ab012402acd1300ab0c6402ac13900ab03d402ac2b900ab070402ac1d500ab050402ac3f700ab243c02ac05501a7165c05740c9879203261f280c9915e032623682dc815f3084057c431015f07d4057c3e5015f0e34057c08d015f0c9468a405598420156218805583ea015605e805583d601561b48055915e015608a80d2806f343c01bc1e50801007e687801f81ea007e0f2801f887604e200eccf9003b342c00ec059003b007400fcd0f003f1594060401d803e007201ac323061d007e2518054803b342c00ec477003b007c00ec225003b344400ecc21003b059400ec2e1003b02cc00ec38b003b032400ecd0b003b016400ec055003b039400ec1cb003b127400ec129003b) (ReplayFast.packedGroup 6 0xb340da40198746006614f8d12802b347400ac56902d9004e5d3805c801f05840a9400b88de0fca003ccf9000f3444003cd0b000f002c003c007001f343c007c057001f05d40f24007808a001e02480078086001e02580079a16001e003800f9a26003e18c800f802a003e0f4800f90ba003e028800f9842003e00d800f9a16003e152800f801e004e07a80138026128200ac00b002b011400ac049002b010c00ac04b002b342c00ac007002b344c00ac319002b308400ac2bf002b09bc00ac11707d1002e003800b9a26002e022800b8092002e021800b8096002e685800b8632002e023800b802a002e0fc800b9a1e002e00580198032006e61082128033003c00ccd0b00330a9400cc4a1003303d400cc85d003307a400ccc2100272754009c16300270324009c3e5002706bc009cd1500270cac147400f9a160bda005cd0b00170a94005c0f503e9001e00e80079a3a001e0078007800e002e154800b98423442003cd11000f3494003c00f000f002c003c07f000f01f4003c01d000f3474003c007002705e4009c6b300270ab4009c1b500270afc009c3f7002705a4009cc210405001e00780079a16001e00580078216001e00e80079a3a001e610800788c2001e003801380ae004e0f280138036004e0118013802600660b98019895e0066183822680270d5c1334007801e001e00e80079a3a001e610800788c2001e61d80078026001e6878007800e006617880198032007e04f8d1e800f001c687401b801e006e00e801b9a3a006e610801b9a16006e02b801b83ca006e138801b82e6006e005801b80fa006e692801b80fe006e156801b8d7e006e007801b803a006e68e801b88c2006e105801b80be006e21b801b83d6006e15f81d6802342fc008c1c300234354008c297002343c4008c3330023073c008c1550023088c008c19f002305241be400f801e0046008801b87ee06d2008cd0b0381003e685800f801e00464eb82f6801f002c007c9bb001f3494007c619001f1ae4007c07f001f01f4007c00f00230ab4008c41b002312b4008c2e1002306d4008cd0b00233494008c6b900230094008c1d50023004400dccb9003710bc00dc4450037174425f401198423442007c429001f002c007c9bb001f3494007c619001f1ae4007cd11001f13ac007c4ad001f308418e400d9a4a0036186800d850e0f52005c01b0017342c005c00b001b343c006c057001b07941da400b8036002e006800b8026002e688800b804a002e610800b8426002e801800b8042002e02c800b9da2002e685800b806e002e0ce800b834e002e078800b803a002e867800b9a3a002e025800b808e002e022800b8086002e024800b974e002e184800b868e002e1ba800b98de002e7b8800b8022002e8c1800b86ae002e55f800b9596002e02f800b80a2002e08f800b8692002e00f800b88ae002e071800b800a002e0e3800b886e002e13b800b9a2a002e822800b80aa002e171800b9a4a002e186800b9972002e7d4800b832e002e0db800b848e002e02d800b820a002e07d800b8332002e80a800ba01e002e14e800ba036002e873800b86e2002e1b2800b832a002e1af800b86de002e805800b86da002e005800f86b6003e0a8800f86d6003e1d3800f829e003e0078033883200ce68f8033a1f600ce15080339f6200ce01980399efe00e60f280398ac200e609082a480670de4019d0f300670a0c019d1c70067064c019c19b00670534019c16700674314019d0ef0067073c019c3d100670ccc019c14b06fd003e028800f8026003e252800f8bea003e050800f8aa6003e18a800f8b4a003e098800f836a003e0078038801b004c006c01b001b3444006c025001b3084006c213001b30ec006cc35001b30f4006cd25001b1ae4006c01f001b3454006c00d006707d4019c0d70067027c019cd1f00671064019c4390067343c019c17b08210036009800d8036003661a800d9a4a003635c800d987a003661d800d9a220036012800d98420036685800d80a20036014800d85e2003604f800d9a3e003620c800d801a00ce0f18033862a09aa014cd0f005315840f3401f9a22007e012801f840e007e02982728037007c00dcd110037342c00dc01d0037347400dcc210037118400dcc3d0037001c00dcd0f0037015c00dc01b0053347c014c029001b03d4006c3bb001b09cc006c2a3001b0014006c00d006702cc019c0f3025900a66888029984200a61098029805200ce230803387ca00ce103803392ca00ce68a8033818600ce00b84108037007400dcd1d0037004c00dcd110037308400dc2130037001c00dcd0f003700a400dc461003730f400dcc3b00370aa400dcd25003710c400dc01b006700cc01dccb300771acc01dc03b00c3018403bc2eb00ef081c03bc29100ef345403bc23d055d0186139806180c206d2019cd11006723f4019c3850067035c019c93100670354019c273006710440b8401b8862006e00e801b9a3a006e009801b9a22006e610801b8426006e003801b9a1e006e014801b9a16006e02b801b9f02006e230801b987a006e61d801b8552006e692801ba006006e010801ba3c6006e768801b806e006e0ce801b834e006e078801ba19e006e025801b808e006e021801b8092006e87d801b8066006e47e801b824a006e5e3801b870a006e7d8801b82de))) (q (q (ReplayFast.packedGroup 6 0x2e00f800b893a002e249800b85d2002e152800b836a002e015800b810a002a00fc01b003f008c00fc013003f343c00fc015003f345400fc213003f0a3c00fc1e3003f07b400fc497003f02140da40139a16004e00080138046004e68b80138036004e0f28013800e004e1098013802a004e68a8013851e004e04d80138196004e36980138ac2004e2f880138bf2004e11980138826004e038848880070d7c001c3610007406c001d00b00070444001c2170669000668580018002000e001801383ca004e1d6800d860e003617b800d917a089a001cd110007000c006c3fd001b0f2c006c055001b0eec006c0f5001b0004006c307001b008c006cd17001b400c006d1e3001b41ec006c213001b3b44006cd0b001b0054006d045001b3454006c01b001b3ec4006d1f3001b343c006cf7f001b0a6c006cba3001b2e9c006c1a5001b007c006c013001b471c006cd1d001b4344006c1d3001b044c006c2f1001b2154006d0fb001b0684006c065001b17dc006c4a5001b344c006d01d001b0fa4006c1cb001b04e4006c073001b0e3c006c111001b0cc4006c10f001b0364006c391001b06fc006c505001b0e24006c15d001b0a64006d18300f1000e00080038046000e68b80039a22000e685800381ae000e001800d9a1e003614d801e80070004001c3c9000722dc001c3070007342c0f340018046000668b80019a2200060038001842600066858001802a000668a800180360006636800181da000601680019a1e000600080039a26000e61d8003986a000e69280038006003606b800d817e003604f800d9a3e00361a4800d8832003623e800d847200360ee80288007006c001c1e50007084c001c01500073454001c273000710dc001c1b5000732e4001c28f0007041422f40018046000668b800198da0006000800392f60a9a000c023000341ec000c01500034114000c01b00033ec4000cd150003091c000c03d0003400c000d013000300b4000cf810003343c000c20100030ea4000cfa700030cdc000cd0b00030444000ced10003085c000c33500034044000c36500030dbc000c2630003402c000c36100030db4000c3db00030de4000cd1700033444000c0ed00033194000c1e500031004000cd1d00032b2c000c4570003000c000c13b00030d04000c19100030d74000c36b00031024000c167000343d4000c1450003460c000c21300030cec000c37100030d9c000c02100030004006cc6d001b478c006d1f3001b4074006c149001b0294006c037001b003401cc1c7007330c401cc27300730f2401cc0d70073027c01ccd1f082100de00d8037805a00de687803783ca00de00a80379a2a00de1098037851e032a016cc6d005b00b401bc039006f344c01b4039804600e668b80399a2200e61098039802a00e668a8039803600e661d803985e200e661a8039869200e604f80399a4a00e668f80278166009e20c8027804e0a3a01bcd11006f03b401bc213006f005401bcd15006f006c01bc037007310dc01cc431007309cc01ccd1f007310441e44037805a00de01180379a2e00de6368037841600de0038037842600de00a80379a2a00de00d803783d600de1b48037822a00de6928037869600de35f803783b600de1aa803788f200ce2db8033862a00ce1478033814e0b92016c023005b092c0da401f971e007e009801e80531064014c5f5005316dc014c47900530794014c4b30355008e68581c080430dec010c3a7004309ec86340159a16005600a80219a2e070200ecd17038100560da80159a1600560298015803a005621880158892005668f8015802a00861e4802187ca008606b8021852a00860f48021825e00860118021804200a6014802d843e00b61a7802d9a3a00b61fb802d844200b64c6802d88a60d42014cd0b005303dc0e040239a16008e0768023804600a614d8012804703b4011c3070047343c011c227004701d4011c34d00473474011c0ef00471184011c6bf05b5005600e80158862005668f80159a220056685801580a600561398015802a008e0768023860e008e0558023974e079a00acd11002b007400ac431002b347c00acd0b002b014c00ac47b002b056c00ac021002b008c00ac01500530704014c0851a1d008e13980238796008e11080239742008e63780238416008e6198023987a008e69280239a26008e19f8023804600a648e806e8047342c011cd25004711ec011c3bb0047343c011c1e500470eb4011c06d0047095406f402182b6008600e80218862008668f8021888a00866858021800e008600d8021890600860e080218426008620c80218c7a0086258802185ea00861698021835600862fa8021814600860168d24803b344400ecd0b003b014c00eccb9003b32cc00ec369003b087400ec021003b03d400ec3bb003b0f2c00ec273003b008c00ec3e9003b07a400ec01d0053056c014c03300533474014c221005300a401bc405006f1234225403388d600ce0328033818a00ce0658158803b10cc00ecd25003b32cc00ec21d003b0074019c0ed00672afc019c30700673474019c2570067108425240239972008e6858023931a008e1fb81c080430fc4010c99907c900761b4801d99660076688801d82e60076093801d82320076183801d826600761c9801d9a1e00761d6801d83ca089a00dc34f0037) (ReplayFast.packedGroup 6 0x8e0da802383be008e680802381ee008e0ea80239a1e008e6858023857e008e6b7802380c6008e0f2802383ce008e14080238476008e05480238616008e01080239a2a008e1918023806a008e04880238126008e04a8023871a008e07a8023854a008e0a182e880430794010cd0b0043018c010c00500430374010c0e10043038c010c015004301a4010c2d7004303d4010c28b00430a94010c02f00430ba4010c2e700430e7c063401f8b160b2a00cc019003f1b3400fc39b003f0084688401981c200660718019848200660bc80199a2e006600c801f803e008e04580239842344200cc1790033345c00cc0190047058c011ccf9004706d41fb4019803205e2010cc210005007e5e8801f843a007e52f801f97c2007e68b801f81c2007e071801f81ba007e0da801f8782007e68a801f9a22007e013801f9a4a007e674801f9842000a00ccd0b0033345c00cccf90033168c00cc019003f345400fc323003f007c010c2f305ed007e191801f8166007e2d1801f8756007e20c801f836a007e050801f859a0f1200ccd17003333e400cc4a30033344400cc5a30033037400cc0e10033004400cc019003f06d400fc40f003f03d400fc419003f17d400fcd17003f001c00fcd0b003f0b3400fc2d7003f349400fc479003f16dc00fc315003f129c00fc419003f02cc00fc1ab003f06fc00fc489003f00c400fc23f003f0e6422640198b4600660da80199a2e0066680801981660066685801981c2006606e8019859a006607b8019881e006616b80199ade0066687801981ea00660f2801980c6006609f80198176006600c8174803708dc00dc2430911006618b80c6802b037400ac0e108490046070801181c600461208011875e0042009c6cd0027165c009c3a5002702d4009cd0b002710d4009c00700270bec009c0b9002708dc009c24300270284009c4130911004620b801187760f8a007c3af001f3454007c0dd001f0384007c42b001f0a84007c179001f0c8c007cd15001f003c008c01700230044009c25f00273494009c13703690046685801185a200461898011822e00461328011984200461f4801187ca0046033801190ba004607a80ce801f005c007c34b001f083c007cce91a49002e692800b8bea002e68f800b8166002e04e800b862a002e145800b892e002e03580ea80070004001c00300173494005c6bb0017003c005c01100170314005c00b1a3d00460008011800600466928011801e004630d80118046004635d80119a2e004600380118426004600a80119a2a004600d801188f2004601380119a3e0046218801183d6004610c801186aa00ca007c001001f084c007c011001f11ac007c00f1a39004600980119a1e00460118011810a06d2007c023001f345c007cd13001f003c008c16300230054008c01b00233454008c0010023004c008cd0f00230bc4008c00300233494008c6bb0023084c008c0270023347c008c43100230e5c008c0bd002307ac008c36900230844008c13300230ee4008c1470023004400cc0b50033006400fc9d5003f0f4c00fcc3b003f31bc00fc05f003f289400fca2b0659006605a80199a3e006621880199a4a006635d80199a2200661958019874a0066066801987fa00660828019825e00666238019941e00661ee8019820e00662fa801987ae139a008c28f0023002405c400f9a161282001cd0b0007000c007c02b05ed000e6858003801e000e68f8003817a000e2508003998a000e0008003801e000e68f8003818a000e10980038046000e2358003a19e000e83d8003802a000e82280038036000e7d880039a2a000e1238003807a000e8018003a026000e00980039efe000e218800386d2000e1cb800382de000e1d480039f4e000e19b8003a01e000e1b2800386de000e13180039a16000e7688003800600461b6801187b600461bc80119a3a00466888011838e0046014801184e600462438011a186004686c8011a1ea004619d801186e200461b38011804200468f980119a1e004605e8011803e004600c8011842e004619a8011a01600461788011a03a00461ad801186d60046204801183fe004642a801187d2004606c80118532004608f8011827600461e5801180aa00468e38011999a00466648011871e00468df8011802200b61ba91828057004c015cd0f00570004015c00f0057347c015c43100570da4015c39700570314015c213005711ac015cd1d00573444015c1c7005700a4015c273005702f4015c13300570ee4015cc410057283c015c02b005b3324016c3dd005b228c016cabf049900ae68584a08053006c014c00f0053347c014c43100530054014c21300533454014c3c900530c94014c38d0369007e235801f9a3a007e688801f87fa007e56580da801f003c00fc6d30001003e00d800f8046003e68b800f8002003e688800f8166003e685800f800e003e109800f802a003e68a800f851e003e208800f83c6003e1f4800f822e003e00f800f9a26003e005800f8862003e062800f83d6003e659800f873a003e1c1800f94be003e181800f8b52003e2d3800f836a003e15f800f8912003e00783a4803f345c00fc9bb0941002e20c800b9a16002e011800b8036002e109800b802a002e68a800b8026002e687800b8822002e1e4800b81ea002e059800b851e002e0f1800b83da)) (q (ReplayFast.packedGroup 6 0x64dd80019a26000600280019a220006012800182f200066858001859a0006000800984e6002607680099866002600f8009860e002623080099a3a00260328009831600262cb80e68003000c000c3c9000305e4000c2cd00030094000c1d50003002c000c00700033494000c9b300033454000c0010013084c004c6cd001322bc004c325001312dc004c0ed03e5001e0da8007800e002600180098d6a0026004800d801600364d6800d9a260036002800d80060036688800d804a00360bc800d84260036180800d896e0036076800d84e600361f2800d852a0036203808c800f3454003c009000f000c003c179000f06d4003c2cd000f0c8c003c6b5000f342c003c007001b092c006c213001b0bec006c4790035002e0bc800b87ee06d2004c001001309646854001800200266108d108003342c000c00900030004005c597001706fc005c1ab00170704005c1b50017343c005c00900170004005c1e500171b34005c0070017002c006ccf9001b0b34006c2bf001b0fdc006c00d001f344c007c04d001f12c4007c169001f3494007cd15001f0c8c007c099001f0a34007c237001f349c007c293001f16d41eb400d9a2200361d6800d83ca0036002800d84e6003600680ec80170704005c00900170004005c6cd00170004005c3e5001706d4005c04f0017343c005ccf900170cac005c3f700170b1c005c2eb0015000667c800080173444005c2bf0017045c005cd0f00170794005cd1300171004005cd1d00171184005c20b00170b74005c1230017089c005c1cd0017094c127400980160026004800f9a2e003e0e08d0a8017342c005c1c10017009468b400980223442002c009000b004c002c2c1000b06d4002c013000b0024002cd1f000b0014005c00f001705e4005cd170017005c005c5a3001702cc005c1d50017002c00ac91d002b343c00ac01500330a3c0f240159a2a005668880159842005600280158012005668f8015802600560bc80159a2e005600b801585ae005669280158d6a00561fb801583aa00560078015816600560058015923a005668780159a3a00565d0801582c6005616f801583ca00560438015839a0eb2005cd170017347c005c4a30017342c005c0070017168c005c00b002b106400ac6cd002b345400ac4bf002b028400ac5f5002b0f1c00ac2d7002b01ec00ac373002b349400ac5b7002b122400ac041002b0a2c228400582f2001668b8005801e001600480059a3e001600980058b46001613080058166001600280159a2a00561918015859e002e191800b8b46002e1d5800b8832002e366845a800b0024002cd1f000b003c002c179000b345c002c3ed000b02cc002c3c3000b058c002c261000b3474002cad1000b10fc002c013000b005c002c5a3000b0ebc002c2d7000b0054002c2bd000b3494002c0f5000b1ad4002c00500172e84005c18d00170fac005cd0f001706cc005c1e5001704fc005c0bb0017031c14040059a4a001600980058d6a001600480059a3e00162518005935a00160b18005802e00166858005801e00162d18005800a002e1d5800b8832002e183800b858a002e1f5800b85d2002a00bcce3002f004c00bc39b002f349400bccf9002f345c00bc329002f0cf41c040139a22004e0088013803a342a008cc21002333e4001400f801e004668b8011802e00460da801199f20752007c1c11a150026004800f9a2e003e0e08d0a80130384004c0e300130904004c009001f1154007cd11001f003c008c3a503690026004801182f2004668b801199f20046001801198423442004c1790013345c004ccf9001305e4004c6cd00133444004c59700130064004c0e10013038c004c2410013004c004cd1500130044004c02300130024010c021004f1014013c3af004f342c013c6cd004f3444013c0e1004f038c013c241004f0374013c1b5004f1284013c1e1004f02dc013cd25004f3084013c2df004f19d4013cc7d004f32fc013c4ad004f29341ef40219a2e008668580219a1e00860da80218672008615f80208047004c011cd1500473444011c59700470374011c0e10047008c013cd0f004f06d4013c31f03c1008e00980239a2a008e0118027828e009e688802781c2009e07180278482009e61080278726009e63e803e8047008c013c597004f1b34013c179004f3444013c2fb004f004c013cd15004f342c013cd17004f001c013c0dd004f0384013c1b5004f06ac013c1bf004f0784013c0b7004f0fec013cd25004f07b4013c451004f11e4013c1fb011d004e0da80138046004e0bc80139a2e004e2cb80138646004e17d8013815a004e68e8013846e004e121801381c2004e07180138482004e00280138026009e082802781f2009e01380299a2e00a61fb8029847a00a611b8029848600a619180299a1600a636680298b2e00a600380299ade00a6244802988f200a620980299a4a00a62f88029814200a62fa8029889a00a61b18029878a00a62dd802980e600a603d8029812600a604a8029816a00a617f8029871a00a6105802981ea00a607f802987b200a60a1812c804f342c013c025004f1b34013cd11004f165c013c007004f025c013cc21004f1224013c413004f17d4013c20d004f01ec013c145097d008e0bc80239a2e008e688802381c2008e07180238482008e00280238d9a) (ReplayFast.packedGroup 1 0x42a000668b800199f200066888001984200060da8001800600060058001800e000669280019366000668a80018646)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000110000000100000000020002000000000111200200000020 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000110000000100000000020002000000000111200200000020 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000110000000100000000020002000000000111200200000020 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [5, 33, 45, 48, 52, 56, 97, 113, 152, 184, 188, 249, 253] 0x2200000000000000110000000100000000020002000000000111200200000020 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 2 ≠ false
    have hv : Q7.OrbitH7.ext p d 2 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 1) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ false
    have hv : Q7.OrbitH7.ext p d 16 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
