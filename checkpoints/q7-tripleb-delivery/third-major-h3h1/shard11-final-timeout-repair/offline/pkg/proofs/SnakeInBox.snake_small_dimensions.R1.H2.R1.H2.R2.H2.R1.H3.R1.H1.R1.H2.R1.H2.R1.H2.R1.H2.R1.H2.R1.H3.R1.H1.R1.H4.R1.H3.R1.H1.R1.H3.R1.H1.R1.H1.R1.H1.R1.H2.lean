import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d452895)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f87d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc53837)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11d80a)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xba1642a815) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d432855) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc70881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ae1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x17e2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43a83d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea15429815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be36c4f89b)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x12223c46889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x10c17b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b235c2c857)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5d03a)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1a626c49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c437869) (leaf 0x126e46274))) (.fork (.fork (leaf 0x104151) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107131) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10f1e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2d452895)) (.fork (leaf 0xaa14c22815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4b837)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x103145) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15226444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x104a07) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1101a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbf57723a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0xee1a433863) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14622c41803) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1c61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f478881)) (.fork (leaf 0x1a22c448889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1642b817) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1962ac45883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043e841) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822e45a899)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xce19431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc33857) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21642a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021f43d85d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc53897)) (.fork (leaf 0x1aa1d42a845) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1d1)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b21842c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x116a2b)) (.fork (leaf 0x1021c434851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbd5732e4)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4888f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10d197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e61cc31853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x101153) (leaf 0xc4d82302)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043f879) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434859) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x102145) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x10d1a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11d88a)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xb215422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c629c51883) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1181f7)) (.fork (leaf 0x15626c45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xea1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x105133) (leaf 0x1d239454869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021f43d875) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a432829) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6704e)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc21642b819) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0x107151) (leaf 0xbcd722e2)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae15c29847) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1de2bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de33c6384f)) (.fork (leaf 0xda19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0xe618c29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xc4581300)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1aa15429845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec4f89b)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10617b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x10e195) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b897)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x108175) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c31847) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ba1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x13625449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbbd702de)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c29847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10a133) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbdd742e6)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x117197) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x11f80e)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39a2147cebd02ce3afa13ccf4704f10a0e16a813084f7231c0ad424f849e3d4213cc24f1e9d09be51d8a3915f909a63bf87590441096e54e8a9715f909663a2815a84af1f743f08afc84ab3bdc2a88ef884a7296c2c34251920e2e04482424f9e9605b47a6424d95d208fc119424b8f9a2e543e7424995c61e9c5ca87a484732a6454f8afc846f35941368d66846b0a8c574421384262bb2119c29f15d108c62a08b590a8508be4498868845b24f40ab422b82da1922114c2a915d1089e263858c844b0d6c1aa81508117022c3718aec841b0d8c1064223810a021c5458aec8443058439e8734843f065429d421d951629d210dc45708a6056210cc9f313ea055a10bcae90cba09140ea829e8423260c10842159392271c57e4213822a258c108c98702b508361af8150810f021c405420795ce18a4052825c840b1d644fa873484071f5c5c987d0840304ec09e815883ff2b9c31580a904b907f645d8a3d142d07ee1fa83f302a107e65738267166e098a0fbc177014a18dc12e41f592062baa08acaed12be04544b141f38c522b9a0f8c3e907ce05420f7c3bf078a05620f6cf6d1ef9065e0cb8dc883d7065c6e341e9832e37120f3c1971b8507960cb8dc08243048466f41e3824233720f0c12119b5077e0908cd883bb048466b417982f233420edc179199d07660bc8ccc839b05e466541c982f233220bec17d1965071e0be8cb0838b05f465741c382fa32b20e0c17d195506fe0cc8c54837b066462941bb833231420dcc199189d06de05a8c32830f061c61141b5830e30820c4c1891829066e0c48c1282f730140cd817b17ed06ce0cd8bf283632b7c46a41af95be1d820d6c9bb174226fa0d5c0ab035312a409641a786b216420d2c935139e26e20d1c7d717021f520d0c3ef02a1067e3ed87430f5906760af86df12561b6a0cbcdbd000236fa0c8ccb50e9632da0c1c12d004a04ca0c0c08500fd00ae1c4802b072105f66538161195105e66628cc702ef065c573417599c2338c0b9c78515c50486669816519a904360868c7e8017002c6478c7f02e6002c0bf8199191e04846228c5518ce002c6488c6f18f105ce62c8b2b18b5048663f8c3b164230f2005c19d0242066462b817f1892064461c8187185205dc0ba817902fa06040b9800b1ef63de45dc400b80162f1a0b9c17317a906060c08bde82fb05f45f6417982f22ff20bac175181905de0c18c1a824306640bf80b5030e06246358c6d18b2316c62a8c45188e30ec61a8c23182a04840bd817717ea2fdc5f88be5016e2f8a090cc0502422ffa0cecc6f18f9066e0cd8be102ba2f8a0cdc17717c906666258163189905fe05a8191186d02d60cc819b02fe05ec0bb8c07181230045fa8bf717e22f9405a8be28337062460b4199830e30920c8c1910312060c60c4191830e309a0c4cc0f000630420c3cc1d02be307a0c1c17502fe302a0bac17902ea2fea0bcc17d02f22faa0bec18102fa2f720c0c18103063de47bb8bb68307002c5e2418182e62f4a0bfc17502f62fe20bac17902ea2fa20bcc17d02f22f6a0bec17d02fe3ddc7ba8bb482ff002c5e1417d82e62f420bdc17502ee2f9a0bac17902ea2f620bcc17902f63dd47b98bb282f7002c5e0417982e62f3a0bbc17517ae05dc0bc8f711ede2eba0bcc00b177905de0b98bca82eb05d40bb8f731ee22ec20bbc00b177d05d65e6817395ba2f22005cad9177500260048b7d001505c60048b7b001505b60048b79001505a60048b770015059e0048b6b0015001e0048b4d001500160028b0d000d05960028b0b000d058e0028b09000d000e0028b07000d00060008b05000505860008b030005057e0008b01000505760008aff0005056e56f8adb15f1056656e8ad915ed055e56d8adf15e9054656c8add15e5052e0058ad3001105260058ad10011051e0058acf001105160058acd001104a655c800a824f2adc005412593be002a091c8eb000d047e4748006823b239c003411b91ca001a08ac8e3000d044e47080068223237c003410f91ba001a07dc8db000d03e646c800681eb1dec00340f18ef2001a076c777000d03ae3b7800681cf1db400340e38ed6001a06fc769000d0376399800281b31c2c00340d58e0e001a068c6d5000d03063698006817f1b4400340bd8d9e001a05dc6b5000502e63578002816f1ab400140b58d56000a059c0070d520012058c0070d4e0012057c0070d4a001204dc0070d46001204cc0070d42001204bc0070d3e001204ac0030d3a0002049c0030d360002048c0030d2e0002047c0030d2a0002046c0030d260002041c645001101f6320800880f712dc004407986a2001203bc34d000901d61a4800480e70d1c0024071868a0012037c343000901ae1a0800480d30c14000406786020002032c2f70001018e179800880c306bc002405f8346001202ec1a10009016e060800480b302fc0024053817a0012026c0b90009010605b8004807f02d4002403b8166001201cc0b1000900d60578004805f01bc000402d80d20012015c065000900a60308004804f017c002402580b60012011c029000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd4c78b434f85463caa1a1c34306aa3aea1a1c28f1d8d07ae0f583551d7107ae1478ec483d307a41aa8eb483d30a3c76041e783ce07a41a68de683d30d6c6fa41e786ae380a0f0c1e103ce0d346f241e786b637ca0f0c3571c01077e0ef81e1069a378a0f0c35b1be1077e1ab8dfe83b307640ef834d1bc1077e1ad8dee83b30d5c6fe4197832e07641cb8dac83b30d746dd41cd83d607341cb8daa839b0d746dc41c383d2070c1cb8da883870d746db41b983ce06e41cb8da683730d746da41b5836a07840c48cbd03b106d60ba8ce8836706cc0ef81cd038632ea0d9c17519cd066e0dc8343069e06d40cd81b306cd0e360218ae086333c742e58f1e861727bc3a083d683633a9c75281b11d4a124475341b193962bb2035c001072200ac035830a835f05dc51a833d035e0c640d842fb9d023a0c17d838c8873000447688cb11610ca63ed832886ff2ba4449837e886f189c1bd433f80020cfa052c15f018a029403f443582be02a403f443380020c44265830a8563057c04283e300fd002600482b0833f067c571425d95ce14c429b825c86cb0d841ac8365034a2baa218ca8913da29d2102c16104090bde17b8af0885b11245ac844a885700e402c84468853113458f8446884f26ec5c489c2852f2b944098b83102104d614b813484d327d4134425184a22baa061c163018510964078ae48847203457244218f5e2b8a20ec42515d9106e00088b0883305a4531441382da2af2208c8fd15d505c60b886728207040c570440f90ce2ba2204c96115d91016000830a8803258c576416782ce27921ffc8ff15d50ff64808aea82d705840b543fb88462bb21fcc42915d90fde0b384c487e310ac57643ef82ca1df21f5c15f00fd03f607e8ae0820f041c57040ff81fe2b82080c10115c104160828ae080630574018406d800601b21f3c58915e10f6e2c68af087b3162c57843d782c21cd2130c26115cd098e1318ae684bf097c573426584ca2b9a1e4c59115e10f1e3d58ae287771eb457143b98f4e2b8a1dbc171158d0ed61dd8aea876721b457443b190162b92152c2a515d10a9e1538ae8875f057c36d41c5801219fa0ddc5530ab22bea0c4c1c50312327464a8c9302862b820c4c1bb15c231bc639818918b2033462d43ad85a20aaa1d5cae910ce2e64435436986d20db40a8410d8c66065408643a99a2a1f8c68b43a789a605421d2c0090cb219fa1b3c36718050bce1798f4087470bcc79f41bb837632221a7c34f185d0d0e1a18c3e87432b9c05582dd06950e7e71783c71c610e7674089891d0501ce1c4807307150e660028158872f368c0be8da0872b35d46ac8d50871b265457e438595c203fc59280fc8707224c432437f8e2e21921bec87710cd0dee19d854486f306542a1437787222c441c6437595ce09941a5854300760ba21b9c5c905ed0dc60c98ae686df2a145418afc85ef163c5ae858685b726144c08afc837b1b8c0dbcae1020e2c44081419995ce02ac0bfc633069505f644b82db15d105e6123824502a104861db8aea821b175417b410b82ba1ada074c131163e04da05ac9bd174626e2005c36f06e204840bc8187198605f40de81b7001602d40bf81991946324c6528c5918de042c62c8c93185603a4570410b9866311c0868c591926042c61d410d98aa310c6298c6918f2043464541b7836e318c6378c76837b31bc0de8c79191a002c652437182ea33b21b7ccff19dd071e0ba8cea830f071c1b781bb191a061c0de8c7a86df32840dd8c8718fe327c64a8b2d192506ee0c38c6f18ed06260bd8c5e830f05ec0db8c6482f706ec1b78371030e06241b3817a86e30d3c618436f868631021b3cbff00ae30021aecdaf000e36c21adcde9000a37aa1abcdf705ca37e21aaceb3095a3ac21a9cae31e26294478a42f39e7a0bcc79d43519eba05c47af41bf9eca00247b341bd836e31a40df834302fe31120dbc1bd06a20d3c0db43518686310a1a7cc2b15ca30b40458ae0869b377419e8dda869709745734349845a055c47689b8868f2b9454483458e92202a1a1cc3b015a30f21a0c15b02c6056219fc33506d20c2a194c7530fa50c864858320864f2b943a48ae51512220c408432590222b92191c74910210c86488815a863f047c0898a1686331d9c4ee88d686132b94545880c860f3bdc2ab8ef881bf2b9407380df1019038e3e880e301a2056a182ca191736286a181c95d15d90c064048ae481c71f3407187d085ff0f541e5815885fb35946b3885715c90bee7408e83053e266c57641a187d60682133c26715cd069e57885c7034d0be6221806f08910bde19d853a85eb1ea457142f395262b92178ca8713ce29f2035c06b02b10bbe2cb85a315f50bb643b8ae285d7064c12e42e98a9a153c0ac40d3819e034c0a842e789d2139c0a842e595e223c41b78aea85c72bb44b18b9b12c90b7e30684cf0c050b5e77b8a411df10b564cb899d02b50b36573818d04e2097a165c9cd13aa2bf202bc0570d8e2baa164c93f0e3226e2163cd6504ee359a116c93f04590b0e574878710cd0b063ea8b7f0fa50afe2e3858c8563276415842bd9a3634ba15dcaf109b6171c15442b992ce2bb215bc7870e7e1cd2158c89f15950ab6578858716de162a154c58715e10a8e79381691e510a865a382a0853f3a0422c8e82852f2c7409842939ca6)) (q (ReplayFast.packedGroup 6 0x64428f819b08a912ce0f684b2854707b4151446b83da11aa1aac1ed06a9126e18c849a892f0c6424b41eb836207aa1a1c1b11d460d0a2ebc3191d9d129618c8ed085c318bc2e284a505c2195c0e245cf832605aa2e1c711127e26e21c1c38315d117060ea81d702a116fe1ed8b41079116e61ca8d391a8516de42a885102b516d625481330262029c02881508ad32a1c2b442f595c610845c682f485e738bc1798e3089df00dc27745b395d61b1452b84108b5f05f413145ad878a00f41c745ab81162b922d3cae50dc2214c18045a58cbe26fa2d0c4c30b16055a2cfcef70b063be22cccae905a20324152459387ce2dcc1ec4591892212244e043c387160f061e083c315f5163e35d86b90215163643b8ae48b172a1c45b8a1480170644677858b00150c665788ec909c23b2a0c8cae303222b920f6c31915e1066e0cd838d03d9162e0c481868b130cec2c3c5c70a75103615a852d0761100e206840301fd011e02380330061160e5258a4902b515f638a86c1021515ee1998453085115e664a8143192515d6388871502ad15ae08e81130811148e19b840484630ba4118409d813a148a2b4c9e714ed14762ca8afa859f2ba4167851c8acf2a2c21245658fb6056a2b1c7dd0fa11566459841a8aaf39d4744442395ca108c5c5842482f731bc0bd452d8a5a2b92215ce0d1c4500a608180ff085600a40ac45539dee292c77c44679d02119c74145518a7e2d5c2a1454d9db63baa16ace8105aa3a0a06ac0d901aa10022a3c23b047a054229bc09f018514662a585188a6b0acc1578afa8a631cdc1eb452d8e922b8a191cae3056a0c8c572452995ca0ad4192874315c5149e1eb81568a4b39e4746452381020faa290ce8d1d39147e6e5831d1b9914760e782328a37171c1e4424d85a2093205fc3b9017e0eea28cc54915f5145e3bf878302ad14566a18d588a1f143c57845138de60eba288c5bd0b25143e0e785d10551143657482af058a0a92285c31102a114265738633032a0e82283c15b023e044c5094505876203541924501922e244c57e44ff95c61d245288a1a863b22f418e8aec89fb014c026810489f721dc3c0887089f307540eb81a089ef1e3c3c6815684df2bf41378a4d1431128645a88bf0835032e25080cb090513d652987e10fa1038e20883fd01f6038a279c7890f0e055a277c38b16a20e3a08dca1b02362852276c9e913d6055a26cc9e909b113ae51e8a3f02b5139627084db09c72a2453a426795ce0994591826689b322dc21c43a789a20e9a26bc30f0809135619c8404899b090c120815089970c4c20244c989ca138c0a840e581ca128424144c5806e074401844c393da27bc0ab44c193da12fe464841a8923272c2488aec897b3a34747829f1cea395c73044bb95d21e0443b83b2820f2b840838b1b020112e62ce835907b512de31981930a7512d6044810288c73b64776445b9db23ba20f4cecd1d5207a222cce851d2d11561a68e7688a3397473b444d9cba39c2225ce351c9510fe7048e1e86bb3824712435786ba0d5a21ecd6b1b0107c60f88d54887734fc6aa43d59a7e356a0eec1dd1a5d05d60ba8d0c879733d4686439782ea341a1beccf51a0d0d6e1a984631d0d0d4e1a6845b1ce50d361a684591cbd0d360f284551c9907960ec83971c6d07660dc835b1c4106e61a681b903b207946e9434d869a382a0dcc353037211446cc435386a211346c1435186a2112c6b6435183e210fc6ab41f183e210f46a041f183ba10ec69841dd8392077468e41c982ea0724684418182be004c0f8818082eb07040ba8cf68683073c57481d306fa2b8a03fc15f019e021411e807e85e70f54487891907960d0215bc78d13d605843ac87410e6906ce0b089ef056d05ee0bd8c8303660d4c64d41c182f607041a88c8485470a8c179436786ce0bca235c2a308d512ce1b3846a89633bcc78244a39dea3c0a24fcef31e05126e7698ee4892f3b4c77144939d420d0a245ce7d1d25121673f8e90890339f4748447f9ca639aa23ece2b1c8111ee7168e4088ef38b4721447583ce38520cbcd8d032d11ce6c7819688e3358c6bc41e39a6e352a005c00b1a5105ee0f1817b18c1078e62e8c74837f3d540df41db9ea606fa0e3cf551eb106d67a98f58830f061c688400b830e002c6894189836a33e20c3c471038e078c0ed8189030e3302238c1b519f911b60da8cfa837f3d5c0df424f9e92093a179cf3905e511ae79b82f287473cd41d144699e660e8a151cf1105450d9e78782a286ab3c2c1b3434f9e120d3a1a1ceaf068507ae75681ea851f3aac14783551d6d0a3e1478ec288c739bc22dce5b08b3392422ace33072f38741adc34d1c0d079e6ec81e683c3375c0f041df9baa077a1abcdd103b10d360f2835706b6373c1a68dde86b70d6c6f6435786ae37ea0cbcd9f032d07366ce81cc8387366c0e1435d9b2e06e20f2c45103ca0d746ca83971b490d761ae8db288a335fc226cd690897354c21fcd3d087b34b421dcd1903bb34140e4c17519e5070664c81b282eb0d4c0ba81dd039232e464b81c082eb05d4672435399020d4662e8c7083372fc40cd41ed97de066a0dfc1ed037e0d447b141bf837e3daa0f6c1ed06a60d447b04353837e3da2151c2a31e4a0d4c78d42a385463cba1b3c3671e460d4c78c436785463cb21a7c34f1e42) (ReplayFast.packedGroup 6 0x31fc2bc81c887b316a41ec46fb83821be662c80cd18b51b2e6a28d590d951ac605586b08def175c71346f58152110a181caed06062e8c204416588c2265c0b246f3867618cc2f1406986220ce41c4806908850bfe71782ff1c611bb605586ec8de3070c6b78d848ddf38bc2688e308ddb110c5b28444838712940e14357894a0d5a0e6c4a5039911ce2528472832f12940cb41d9894a07620f2c4a503c90fc6576815904360c541f846e78c7a08ec573416582ca0562372c32b08091b8e57589d701c5146605585188db72bc426d83da8db3046c07a815a8daf24a410e46d5873a39b2369c55f0ac20562270c4e115e11afe2488489091e26ec4948aec8ccf1afc33346d18b6e2b92367c5a90b3a0c12366ce2f123238c2365cd711a7210ea364c78115c51b1e2d4859d1425185e2b086168c9f02fc32783ba8d7723bc36184108d5f1afc48c83fe87af081435783d68d6f2b9436f83b08beb023c046871b0be9185e2af86168d6b2b9c168826300ba0d2a359c5870b8e017c2a246b185a20d2a357c1770b0d1ab60bb81b28c3f065430f46ab813e198a354c18d04c1048657583b5162e0482353c873110e0eca246c495091917562ea821e894b364c2838d90830f12940c386a51a15061e0c38d228d4b345468b8b451a051a8e72383e51c891a865728a8907611a7e26185268d3b284c34dcba914290cb619684048d3316741888388843f18a410f451b89b6146a0c0c63703010a865198ee6846b2ba4150823488032bb44e58400849b093457446978cae3a24745839d1cda11321f2c3e512522bb234ac94114291a4e49a89d3137111c62388d5d1aa11a465448a148b332b945448504893708fc2cc4497819a103a1e1c2ef078506c60d8849a86870d0c24d41df8686125a0e1c1c303bd12960c38d248937129424d428f894a3b820f3c28f1d0a3a6a0f0c1e10a3e079c70b468f83c2384a2ebc1e11c210a3e14785d683d73a7c0f5450795c6220c57240d195ca2b8c3a48a510a0a0eec19280d101da141a291c0150a4514de00f85368d1b2b8409e86370209132e1b48151074e132a289c91f0dbe144a311c62315e10ad615a852d07751a2e5788a5b098e0f22344c2b50a5a0ee227fc59d09fd130649c84c0897312e457844c586c613121bcc62906f10606006818089af0d7c26e84d68abb24dc28944d1921e0bfc48c816487bf3bdc77c83070ab90c4e26883df06260cfa153c2a715d116fe2df8af08d0f1cf43c383d689b3249c26c43cb88da0f2a25ac4b515c10fee1fd8af08d0b027c09946658cca2b9a341caa314f91a06543811a8cff2a2c53c467d89ba137c0a8467b951629ea33cc2e7080919de2e685348ceb2a8c53d467395e20834338c59d07cd19be74e81ea8cdb1b143e6466b95c200dc08245238992148a334c38d0209199e3ef87d28ccb0b440fc45318e9e14c207ec105164e03f2066c0cd15c10f4e0d88496879f0f3c1e98afa8cc704cc58b81368cc33a2432bc5d71d320a3a32aca451df10a0e02a82828acb1f7c2b2464f81e2056a290c52103d50f4e71783d31c610f3e71883cf1c5d19267178b631c61116622c81e88a330b4409941558a32053c0aa82e8884f29c4213407780ee05620e0cae118de070211bc2c7046e2bea29bc2010a6d01c629d80710a85191e0eb800d06c600dc320459b806e0e220ddc13f028206ec100451d8b361472322c0f301ee01cc100464395ca2a2c3708300854f0a9c593823289970cd41ef84ca8c83054406980308c7f12b44eb81828abb157457d463d95ce18cc17540db81b618e231dcd650b6e359a1a4c349137118e605383ea8c6f03140638150891b123457d4625894a3b7a311c5d10971187e2e4853a8c3b17242a1412f8e361c640ab412d825a2c94097409195d21c6c048461588922d5422340918122023430a8ae88c37012c09a45ab8b562b8230bc5830006056230ac87709e6103a309ca8b14fd184650b8b8d1439183e001846102b1183632e85ef0bf20dc45728ae30bd612ea305ca8b076117fe0558ae68bfb01d403b83768bf72a2453f45f5834a273c1a4c8ef0691179638e85e50be509865738265163a09822f9cae1007a123c08245f182e60f6a2f6cae910ee0eaa2f5c17d0bd62b9a117c781045d17ae055834a8bd3279c5518a7e8bcb04f457042f98e3608b2050c0a103060be40ac45959c3238ec702843e8a271c4428940a182760284099404181fe010408045639116158a288c5950a21178e25480ab0885178618d859d0711177e09f814115f5135e1ef833909ad1776571874914a20ee22edc89309f5124e05482b088df29441ac83d887f7197453a41c18af207021c3c38716ba0e3a1b3caed07f62d9420e4319892212b423789c2845f1c5c117416582ca056a0f6c1ed06cd06c60d8849283d30c640d881e8869f07b41a7428f83620a3a236c19108d90d5e28f83568373064428f819b037238920efc51f03bd0d460c8819b06a2361a0f0c51f03c111d628f8474831306440c44175833606440ba41878322061a1a6c19b0a3e06441a68e7083b3064428f819b03b107c60c8819b03e10d4e0cd851f03220d4a0f2c19b0322147c0f28e4a872f066c0c883968bb3066c0c883511b0107760c8819b03b907260c8819b039107060c8819b038105ee0c8819b02f5078e00581e288ab))) (q (q (ReplayFast.packedGroup 6 0x1b5c4f689ef025d160e572810d10ee0d1c54887490d6e160c26186950f6e0eea34ac71b10e1160e34a8a74821b1e0426d8ae510ee2b8408680550ee60ecc0be872d15cd143e5728a910a0a02fc2c18436821b143c57289290e561384572850f12521d940868ae68a1f2b9443b8a910e921adc2e8850f02e61e243c387750b41143e57287250cba136c28747758b5211bc5ba85f08ee71974287470191761c023b8c29309011dbe23785a08edb1b7c1a2476b90ee1d241dd47458e8a28fc18247698dc22052260c33102b103b65728743077603b414b425989d6286c260825887030e043b484e10dae2b9238ec6310e391da61c08ae7021a24a4572876595161c8a30ec1950c391b1e32b87471d111a760be866287030d641c045bd80aa21dc14e85bd15cd0e0625480550d3a2dd42e886c70be20cec1c083bc8d8f1b1c02a869d15ca21dc14e85bd15cd1b1e34e8b750d8e1d940b986228ecb1a7432e8ae510ee125a363c69d16ea19745728877063a2a443a487648d371a6c363476793ae1c1c05a47658ba2125c2f885a915ce28545098ba902191a7626d831d0d3a17445a883c88ebb073c1d9469d8ba22b9434e810d15cd1a762a78a910e921a72209c41315f912760e8849c87ef05041fb43559e0e0d5232ac6551ded163e2c781568c4f189c2c4473390ee103a355c13b0d55153e52883c88317062c2a785508e5b12a4096449d839605421dbca4f076d120e24e84828e4b21dc24b472394f22eb453a468582761a1224bc40f170e0eca14ec29d092d172e2e58af08dfb2b8463786fc869b38f40f2433f869a0cfa232c3610df1001e7418465000d1bd604b82d4838f2bac70d839f0eb906fe0e381be8a4f18ac0fd8602838735440e143098b560c220f5ce8903d513de3478e26814b090c05244bf83f618e20f4c2e703d10b2627b8526831f2b9c3158241031d076e4e785f50592130c25f8156836b06d40ed46cd8c561bd2365c0570fa51aee0bd837c8d5f38f41f546478ea21c9c366843f0c7610f2036c04b00d911fe73d8e8c88eb2b9c16e820683c33bdc30b8ef88303004c00a8180801f00440078646832f065c0f0447388e611d2127c19708e9071e12781c6836b093c0da41e583ca11fa2b3c1e51ccd0fae0f28e64830f061c39241cd9b160732158cd210e45022e57283eb0562022c2b38aec876b0ed457544358a8e10d230dc72d15d912fe49084be8c1f1abc575451b8a362bc22edc6bb15d514de38b85da8937126c574401d803a14da298c77f0a610d5e39983568bb304f430d45218bb20d5a132c34b007609921eace7b0a410d466a886ca83870d440e142fd9aca359c17e860e857b0af41ea42e39396123c17147339a721762234ca070e65001e234800705f51c9e71d87268ec705f41d945fd8bfa08022e7c1510a8e173a2f0cd651ace0e6613885e084eb35946b3863b04ea09c41cc4761851e3bba3afce0515d6386c1cf872e86b738bc71886cd06b5192646585b28b2b1c9c32485948ebb388c3a8475b9d023a0c22ec45d08ca2bea0a9c15302a91d666c481cc8eaf3bdc3698ef88337066c1be47559a3e1c8a291c2d10451089611285228ea7147c22c46f587ea1bd2291c1fb0a4605423a8ce390e4d1d3e5458a748b7b0b740d5418f831e0e8221dc2bd1a890e8e15e843a82cb3a04741846702c909e61d18278889716f4225474d887e1bbc225474b9c1e388a0b2c99d02c91d1e73a873b9c721c9c73047399b0a070a39bc2bd1a8a356239ac0ab0d691cce50482b8898b3bdc38f8ef8809f013c06384c483d307a40a8412d815604b2398c2010cc51cbe21f844a8e5b2b9437080d508451cae5458a74868b2b94548834486a735943858d66832306441a98e6d073a1162358c6b115cd1ca671785011c611c3646185588df30fb424480ca8d471c2c0f7460f909e2bf2085c6c3021512fe45b84be8bc31c2c0ac44619d021184741451f9d023a0c233860f05a9130645d85e0894b22dc2604115822a03540ad4031806600c2234ce8108ba3a0a1adc90f02b50cfe22c8191053e395a0f4c1fb067d0706234827883371be40e041918d461be469584a503d2147c0cd819106b63a5a225c6a3089506e669586f9094a06e21a8c6f91a560d4223fc6a308fd0a4e351829282eb1be40ba434d8d461be469584a5069907c637c8d2b03e10d4e3518d2b0df212941a943978df20e5a2ecc6f91a5617620eec6f91a5607720e4c6f9039105ee37c817a857b34ac15e41e39a56078a005cd2b001634dc6a644558d4634ac37c84a508a9093e386824e84f31c3413c47278d46393a392cd2b1a691c8e6958d3283cb1a8c7284031808a00c20c2c23f075505ae0c2816a83b334ac35186f903b2112c38781e48e3f1b4c0b1858286e30dc42f54007800e2bea30fc31d06ed01de319861e80b32a2453a402d80b200b403b471d894e0712389c9290cfd1c3e70c86491c351c367a186351e890e566af83948e1709d457345b99aa235742dc47098c4a3bba383c8ed11de055a1c6c38d07111c1610a82b88e07123c2cd45e1947a28722dec43f087b10f41ab43e395e2167424785e1006e1c0c03fc0a907c601fa21ac15101a607ec21a43b586b20f0457d85bd0769099e02f806104cd0e4618d83908e070e9c2e083e68e0328f430846ff9aca09c46b346fd8df2) (ReplayFast.packedGroup 6 0x16a41a387490aca0eea2dec9e7154624d42fd8ae48b1b1d44323890f1c5d124e24984ca8aff195c14f8e88889f0cec254844e8a8b043457144df95e2137c154420f85ba015410745418dba1ba41d744b7867612da221c33b08851006200831d0711142e5768097015e08444918408871b0d641c644b5830e062467743518b7a2bb2119c23315d107760ee8350888f2b9c0c6826100c21542076c0ed15c50c362c6830c87d31c94574430f94f62e9c53a40cf87d20c3a04ec3f5048e033c04e44438c661112104c17704121f4a220c36115e110ce02180fe885f1a9c574441d86660634100402b8b3a00aa1fcc59d0b7d0f9e4f38682876b21dc06683aa809b151459b8540806b013401a825e807f016c01f825e82ab0e4c327415382aa054c0a682e8876304ec25a423385a2151c11940db810a036a1d0c33908650e4e3a48a8902350e463998ae8868f2b943a488770b310cb633c8150861f0214052430d8b560d1a156c7491512286a110c59d0721043e087811d07fd08163b68ae4802f005c00881fb0c56110a0edcaf10b520f9a0d9c75507522b8a0c0c5bb0b8a177a0b4c23f14f5050619e88d3088d03160a084990265029e285837680670e7472c402d8cba2ba4571878115c20dfc0168aeb0bee17bc2fc864b0ca612a4572887709760a74573817d0bd602ac2ec86ab0266098c0a0813f00ba0564197844f08be0ed2016c65d15c600b42f68ae4805b1974574802d014e2b8c3c080c5040a1c64383822100661c6c10c812f0e1a295c2f785f90bfe05a432e8ae30bde17e40bb85eb09762b920b4c66715ca21dc31185b7052d031632e8ae915c600b401980c50e7a2b92062c12f116e10e2019c65d15d21c6c38c802d043200cc576402d818a2b9432e8ae315d22bb438c871b09861d2401640c58cba196c57185ef0bf205a40628ae90e32076c57381b3013e05dc1a5817d061903160b482ad0cb6273c32e8ae315d22b8438b8719019a1c6c11085f70bde17e45ba860d03022b9c54384c3006603140a881db03661cfc53f817704c20c3c09e8045006204d42bf84410a750c3e5728a8715d22b8c43b84bb10161b8414b8a99112a221c571874910ee1e04428827102b200140ad8565017e0bd45268a4f018202f411c821505b6059a186c4bb15c9076e38381da818b2ba438c871b09862b9c000812f03661cfc298817704c20c345438ae1019a000c01e813d0422031424882b9063a1352062c1050b560312186c2c302b22b941388877052d0b0e186832c83032b845738ae9014a2b942d58180855b19745748ae115c617dc5728ae70c1a083405285ab030105a632e8ae315d2196c1618b1f093212b411085ef0bf2192c3298ae510ee12ec3118ae70bd6221c44a81770e9206cc14b82ad04da215c13b8afb02d20852161c65d15c617dc2f785f905862b92080cae1007a04f408042c395d22b8438b80cd09762b9c0be85eb0156063405040a78cba2ba457180a70b562b940c040c580022ba457282c310ee04bc39e860a814f19740538aed15c62b842fb85f9061e03141618ae1009e054430642c380022ba4572887701220b0c0ab86df068903160628638861f17e42fb8ae30cba2ba4066863915c2013c2f7860d02a2000409786ad0741029e3068ae1009e029c0af84d702a1029e01984c315c619740488ae480df3a2c32b4033805a2b8c3a48ae4805b2b8c2f785f90cba2ba420e8a69006600b45728ae70156188a019c5ab0b1a0ec2016c5f915c210740538a69091e2b8c2fb85e70cba2ba43298b7515ca21dc192870b0c1a2b9c106827104ee09b401986b7061e10bc0168001080a13cc03783f9081d00b6570848f0c6e05441c9802d0cd50c3e570830f062a18dc0ac82010be50e4e1068ae1091e18dc0a8866b006e050410082ef062a0e4a20ec2210bf62b92019cae1091e1074187803287f317940ac4033814a0fe420e815100ea0564019868c8c4712ec0be82628c17182c572433195c2123c01b838484432b8c32e8ae9044221dc57242218cba24f449f8ae915c613cc53885ef0bf20ecc20785eb05f205dc1108ae4824305640f78331024110e638d8719087117c63a48690887308640ab822d0871174654484c314fd060643b8346814f029c0c0426b9512174200ec01d04d609cc57d45e982ae130c3a082c88ba324d42f442db910e225416d45bd85b61c122c1cae515221adc26145218e160072287c62b0bc513c60bb834a89db197453c44eb8c66113a1a8c6fb08da342c3aa835080ef0ce426e8076897328ac7734007800e3a02212c6e10849125e6a88520872f31fc2bc839688270ea4571405f80c2017c12f4381889212b4208436f86de104a156c1ad138604c6476812e821b0d641568ae5021a138436b410d855a2b9408689290ec90436572810d0ba204c41a084b8831713cc392413195c203341568ae510ee04341c085d10b3a17c41bb83bf0e2e1c4c31a818b040212a40984283950e130c53a413180aa0a0c3b18130855b043426782ad02e6188a156c2ad15ca21dc32e84970b790ab62e8810d055a04342678ae50ba2073c1a080910e3213ac27683c909e210da275c5d1021a133c2a78ae50e9221dc05f8a910a0a03b40ad88bb143e13ac287410d95ca21dc3a48a91021a1adc36b84e113da13cc572810d0ba2160c2d483db0682)) (q (ReplayFast.packedGroup 6 0x7540eb82910a4e2b8c3028ae10a6e015c05580a10b96198c062871d0b7e018c28e4183807613841ac816e80af21dc38684a901560b4435a81830cc613c4131805300ae05643ef80050da210942b2413386262bb4386813280772b941898aed0dae133c3158a8b0e1a012c1ac872515c200ec29b8ae280770b3c39384a901560b4400b803b0d6a056406283f5065e17042228511075a117c33b83aa86270d6418983e315c10b3e25485d282eb0efc0ba427381461884139826282671514167404783ae011a025c33b098e086409982e90b8e12a40258359078a0ef2099c13305da2ba438b861d07050bb626385c706b20fe2099c3590b8e131c2ce85bf15c22ba430e80a3095204ec5728133019a17b4571413395d204cc176876287570acc29a82c5094e0e92024c13d00910ac61e5875505621a941be43379a7212d46a883a2860301741d5425b99de05ea127c4dd066e161a10cc5c70099078e283852d060104e6120813883531dac571414b86fa0e8a02ac055035105264e789371371051e01680e8828b05240a381450296096c23d417b82f61d5415886a50d75065e10c8d0b05621b6467886ba830f078c127400b8016061c23885b9032d0fae71f83ea8ab738fc2b341e59c7e079223bc68f08ed15063478e2889ab175c23b44c98bae38a20e6cd71039912d66b88738890712d46a44187830e3522005c18700150f2e37d83ca88db1bec236417b82f60f2a214c5a90b960f220eec65f09f2120a0e9c1dd0ab504c60e9875c802b00540984095812a10a2248cae700be1a420e1c1dd0385121e3c0888710ea21c2239cae7015619921eec7110a8101d61ee807488cb122424843b187622b8216cc2d90c1903f607e8ae0806303841b181d700610c5e04c873e860b196c23241359c0a04d2127c471049d09c61b1835f0a8d065e3ac8196849f0c140cb41b3895210e209acae3026a061c37d846c826b002c69c8d4708e2093c23985b91afa2b9409a8d7d15ca14dc63f413582f611b40d9853718de04d210cc17b08d9042609d8089021105d618b8376826b31fc2bc81748263132426a41138f022b8a02ecae500ba1c6438d8219056e0be42fd4075890e1cb202ecae1022604c45788717019a01d409a812f022604c438b80cd00b901d65738aa315d61bcc55183e115da2b9c57585d915ca02ac31a827100ea166c571874910ee19e4050427187c22bb4575835915ca2b9c534863515c61d2443b8325014209c438585e70cf21a8a2f3c15906ee00142f3459b8bde0564355817d09762b8a03ac32f00ea1112050cae7015617fc31140578faa1f4c02b868280bb2b945518ae7015618d426c8aed07c210e457184bb0c4605f42f5805d014110e657380ab05a21cc40504113826a12a4575812f02622b9c0898ae515ce02ac31e817d05a212ec57141138226033c57684d8822729bc09a812f00022bc40898150826304d40668ae715ca2bc40978001099a2eb435e8aeb0872166c09846bd847e014457186830975166e2ce86bc82630c743958aed09b1044e09784ad09522bac098843911960c64128831d0226179c106859a826b2b8c1348ae4808b05641008045026917fe57382d10bfe098a3bac02d0ec91c9e06482d10d55174e06485d88773010c1dc459589c20bda0e3c1c70b2a1d42257c02d09b6180a21fc7510e4e1c3c21f41c5895e174c0e2477395e2075c15d45d5866e1752313c4db0c4d1c4e36b8bad0e251db657483910d0e0be23a0c50710ee0a9239fc0b30da118be27084c7142d143e16885c7095e18bc1d242eb8a5e0d2a09ccae70c520baa01dc0c915ce0b4411f850f015618ac254832f0d6a00ec0ac813d009604e236ccd0307521cca182c5b90eb103c636c830481d703c407587d2817729440d340b9817202ec1e347358b76171457d46e593ae170a2a0c93f0a8100ee57380a30076098a1ecc3d915e111ee4f385fa82f324d41f286f281b70f840a8817901b511de23b847b0e1e389a214caeb13ae232c3838410802f12a40558335002d0cae19586e500ea10a21bec6fb06f919263248aea8e67342c3aa47318e6a2b9a202c35f080908be1178ae88e5b1104065472b86c61c0a2aec55d0e0d1c96551892314fd0b1616282d315f518763c08ae288931874026853f02ee172c2e3866d15d50ae6576891f0571016e445889f15f900ee01d805b08911c360648ae08e0b1bbc3a84491891e2bb42488929137d1ba6573862b0d611af657185a915ca0e4c2f3438f863a0e3a356c0c915c11a9e57885c706d60aa218ac3bf062919c649a84e48ab734e40e1416f8ce22bc20b5c16f02d515565728877040906ee0dd85550ab6177a34dc17305511a56069823485570acc1554391927a24fc57484f307211a460c685428d1b191c21e458d9c461d442c68e308c8f0d4c323418b83162ba21bfcae90d920dfa18ac315071d089e2ce8226857f138415f46898b76152402644378b8e136c21b4683912605f40d58ae68cf309c414b405993ce0162335ca510d35191e31d8ae700061bfc0ac42038d7a1f7c101436995e20da415440398072014c12f4171856605c231cc4c300b118de1f08a7481d3130c544830e80930124074460d89560e922fcc929050517ce5128ee68463131c11845ef85a21cc2081cae10206041402186888bcf2b8c3c08ae510ee) (ReplayFast.packedGroup 6 0x198c02981f8877f38641ab83bf03b11006200840888af23b425240c39dee3be42a980c280ef01dc225c47915cd10c637f86f081f303e40c7440f9512130c53d43ff93ce19d21edce6d053e14921e8c51f0a490f2e00c847109890de600c83788067198401983ca879f181c30c84ae879b0ef4337425584aa3b521e5c4510afd0ef614f847e8243048457540e19cea006439d405781c2015a1a7c34f0cdd052e681814a86db386457587590dee113c35786f100420bca0a5cae319de0ea40a541c7838e398219fce6d1c322bac22c836d067d0ed60ea84de85bb3b7416e41d99c0a07621d2c66100de119c3a6844c82eb11b40ba4391927a10c2175c4830b7100fe29582ea807307040df4035806a00fc01c40a18c8e02821c4c5750d2505c63048170833b1c440ce41cf839e136c57843798e5e11420e7c06115d22bc40e7865d0b920bda1bbca7113de27b42ba89b886db119c37742b199de0ac21b2c5750b1d0d3e0b28524837b06f421143419cea11c439d417b82f633ba130cedb04c10c3e70284d483cf3a240f342ed88b63bf2147c28f09450b761478ef0853b189425142618c4a3bc2121ce7b1d1d088e73c848a843f39e4747420f9e6212ca105cf3108d5070679881c0824b26e409289ba828318540a0400d801a12fa0e5c59d0cd502962e280a4812b1734207401587e60052049c0930129011e1b68046832b164c578413982722b9a0c2c2ed15e104c60b98594821b0a4c24240ed8e0a3982061c55f149215841de4083917629245094071817e1414076815a80d718d42c3406195e201242e48061151224d4338830f0862117c4f7812f06ca0f6c57185a909f61e041c8406794a20f6a032c043071101865738ae30446136c2e4819500c20d6408685d50f022bb4067849d041e1f8c06181a880c3090c0e78ae302e6012457589cf0446172426d8629032a01c410f833d06f20b743a48877009e0d040e586530c9615dc2c2820b00c206142668131053a024438c800100ca1edc3e487c50f960f2c0ab837703521a1c1ff89ff0a0a1342030c2dd0c52065426d847504c2099424e80610106019c032815900d60ddc1e883cd091e2bec576826d052d072e571817309b6172443b81cb099a04c422583908397072c0e78ae302e6065426d85c908ea083425d854f0721090e1a7865d15c614241218241041a1e0425d87b70352030e52880c287231edc0d44341839e2b8c0b983e8844709ac02441f5879e05b4394415582aa13fa0c5c11104a10126570818b15e2136c27080490dae2bb4027867d00fe2b9a0e8c31b0e55062e57885c9031601240e782f6831f2bac1ff8ba103e9062e024829b0a11022604484570039029631683a480932bc45708ae70c662b8c43b82dd014a138426d84e50dae0f9449f893d07222a243a48aed031603341868049015615ec25382cd064902965718ae715e2063c0ca86330b922b8424c8a890e920ed4494834115c61d2443b8ae715e2063c03b8ae10396074424e845f03f6088c052434195e217241a082f6876b2bb418683b486832b8c43b8af106821384272876d127e24f427987c507650d061a08aed15e22b8c573818f032a18cc2e48ae109322a243a4830d076b02ac038887705ba124425383b50091129e10d81590a420c9224cc53715c50d06578802d15c6024436b874910ee160a0a6c3df029a07820c7cae315122bc41a08ae115e2135c571818f09310d0657689290eea01741a0449981220164134822c868317241a0839109ca0bda249ce050855063e573804f031d0286050843c87ef12641fb41978caa065c165447b8caa065c57e43819aa238645758e6d07560e8c706858d1c46156c73c84bc86bb0d74366414195d605041c044798a8e142217fc3e50c6d071e7078e23038d00866b383171ac9007e010801f05fd11c604b80990305006e05880b30305006600c801b05fd117e5788a89068229d421889ef025d113e702806288970d7c2a743af8dd61b741d741498e320522222c43f1cc10eae6a883aa884b2a4445b8610839b10ec0e6440f8ca61c721fcc7510ab50fae06686ad081d0ef617983bc839b35446ac837303990f8e209833680c7383403143ab88760eaa15ec43b0579018e2a0806286e734e41d1434f95e2136c1b940c38b921b6a01ccae701461c2c01c80c284f309e4783834e8797027c09d813687832bb406a8768877f1cbc37f835305fd0ef6323844a875b195c736855686030c0457443ab9ab20cda1c1cae90e2e0e0a02ec05d0e450116063804486bb0b94256847913710d6e70684c884e72b842bc8c6f18fe35ec57183a919de0d5c6a841ef95ce07bc13983c085571934155418f819e063c0a8432f85d20564189c33300990b662098356859f383c1ae422995d208a45a082a4852b18c416c41979dee291c77c418386b60e7c575417585621b64678416b867618cc25486ec826702ac22741139a06065a050c4130745018e35783eb0e1e388a01dc04b007619740318aed12521d94572406380760a6c14a870d00c6015c0508063015600ec14d8b410e1a134c0b583590b3a2b840ba85ee8143124c570406395ca14dc571403b8e1a012c572803b04762d1c11e823f0e262bb426580570a6e2b8a02bc051035500ee01d84e10266044c1898aed12522b94386804b06b21d943158a8b0306)))) (q (q (q (ReplayFast.packedGroup 6 0x2bb202ac5c70676110c31981bb048e14f42b8818d0bf900866be804f1a0631fc12d811315e2064400b8ae71a7216e43ac84a90ba61c9c3ab83a91cda0e7c2bc8e5715da04d474a8cef0d760cdc23b8d5118de125c010804f1a063a546be8c7f0af206441cf801715ce096c0898d390b721d640648cef07521aec19b813508ee35447368e57092e0d34357829300aa395c702843a80ab34e41d48c7f15da24a42b4806f13ce0b443a48af106b22a2c25984b9054206145178173055a07f402a879f0b321592037ce6d1cae2bb473a82430cde0d0c03781b480430d34773804b0d5e3b541498223097a00840dc401783222bc432e801715cd06465718aed04160e740278d0318fe096c08985791cae35f474a83a915ce34e42dc81870eb206446378397057a0cdc227810d093e3b9c7028d51003e11fc3378343038219842288cef1a060efa0c8cd7d15e22b9c168820b01921974126823f0936085c0eb850d009e2bc45768a8b0cba0b44064823f0e821d242de8ee71aa23a5472b8d0318fe096c0898d390b721d641d48cef0d760cdc227839d0af231bc24b81c708fe19bc0c3810d06860acc26d8e19064e10342cc85ab03220c5c2394191830638141df84510cc20b740c882c70156031421a873506be0a5417783c885bb0b7422f84b106aa07b40df848b04f1082e5718d7d009e340c63f825b02262b9c69c85b90eb2061c736857915da395c74a83a9087231bc1cb8337089e0a4c6a88cef092e071c73a824308ce19bc1a181c11dce0b5c10582dd067f39b472b8aed1c0a0efc226833e88732b9c05580c905a2031457886330cba093411f849b09b6085c0eb850d0e820acc0fd85270e9211cc21c807d09561cd417783c906be08340428434883b0144007413982720542173c4e909ce015c1738087086905c624a85b10c9a05c21f1c5910715087e0418564839f35446818cef039e1aec1f1416595ce18ac11f805703f606ca036c13d00d903867368e5715da149410f80e102c90f46573862b047e139c27480d30cba0f4424d82d10e6215cc32285b480db00f41e2806c87f335f421e8d3907450e6e1cd8218879734e40a543a1809e33bc0c486d90752340c1be83aa86f710ec23f43699aa20da205ec0bd02cd07c663f857903e10da669c8514869f010c200434186be0e82026c2e9098e08c420e804c836703240d9417b82f611c4111428f9cae018c2158e5715da149410f834105a9028673686f7053e10ac21f8ed5051e0f2c05042998a62055a123c5c706f50916123824505320da20bdc1d91cda088c25e8019069d03be1fc817b0865005e02b80c905a2126c00b82170b6a03bc21a42239cda0fe411184bd0cde0f6c10f8e570e8d0f4606480570465036e0eb81d501b5073e0898d0315c633bc1d486bb0e6d01de28984b4809f2bc40e7804f00ed073e0e7844b095e2bb2010c0210dfe0f4433744bf8ee212fa264ce7507a610c63378430897f149433784bd87a600e2222c21f088911861e98460896b24a454483fb072227bc2514227844e2bc2147ce6d0ee2018c14744b395e212e427f8194895f24a43b244a795120ffa03ac65f00e9112e578804f09ae112a251c5750ecd01de03b8ae6888b07ac22243cd88da0f4c39d83cd0071083e70c81c70e960ef4236820e803f38641f1842b003d104e26a84130399083e1e9820e893f2a2c1ff449d899e05ba222c1df00731c2414e803881430a7c73683f907b619bc1a1873b0141070e23a81c283cf11340f344318cc20702147c3d3051d083e24f820e851f127c1ed820f841e19bc21881be814339d433081c0803f071c39d801f00360282105c28f0073118c1058038877f381422243b59aa22b9c16c83bf0769079e0f381b488c319bc36381b483831d84258820f038206fa1b6c75906d9002654e800883cb395c0e38e75048619bc0d88499036b1d84258820f036a07060e0846306aa09542a640ed9c321bdc215844f03ca0f4c24f820f036a0704231870901da19ba218c43103810cfe22c8e811d06118419f44999cae071c73a83a4867f26744cb833e88cf34e42338ae489173bec12a82ec88631c24231436d889e10c41b64467882601ba158c2b10905096e12d848281db149410f8e811d06119c73a899d01d9121617986c6866f0af419b43a59cae0e9202bc2d100ad11e670c843f1c0a10aa23ace190e9611d219ac3350a8d11161df841288770b3c22241d988761b540f241ab889a1d4a037ce6d0cc201bc7408e8308c211344cb864703b1015605580550d9606aa1d2c479015e0e920e3ce19038d120636282d109e21f4a23cce5715da198437a83a59c320e94575433f8c8e0cfa0e4c45f1df5055657183c90d36153c0aa417b803e006c3464049839205ec1d581d31afa012468144759c0a10ca1dace05076911b614f843a87430fcc1d041c387b619ba0dcc1c3092e383c0dc42a39e020a8a1aacf0106a9082e77f820a88d73bfc15144639dfe0d5222fcedd1dd5116e76d8462869b383c2a0420f9e0e083a0f6cf0703d9088e1a6822283cb079411142938526088a21fc1e5090110ee0f28484872b10ec1ca4433887e156a1dac43f1cc502162d580850c162bb200ac43315c1004e1da8af0801b004c0064011802200520c3c759030e0c3a204ca81153229fa04fc4130746030a029cae7013e) (ReplayFast.packedGroup 6 0x275c32484a2805f2b9c5788aed003600ac0be823f054e075c0ea86290dc22a2c1a084350b82034c01782290b5e21540f14087868200f606987410a09006e015817d15e22bac5738aed098e022c00d88ef0e0e00f439e81d503ae2a2c11f8341086a17040698741010d00f62fc8aec80372bc4573802b02fa013c00b80f3098e022c0ea81d70b3a2bac6be8175007a0da407185cb14a61a2c3da87c306be08342a380d306163544576804f1a0605d41758759075233bc1be83ab1cae113c09a830f01023b9c44f801b1a7205f43a08af1098e3b9c6a880a90c6616bc24880e70e86067c18b83ef1415039e5758e9502b6147c1b2810d1c0a007c23f866f036206d425283ac81c7013c5768929002e2bac5788ae7005605f40798081098e022c01e89d70d8a0ff420880fb0aca0b0410480e301ba0872071c0f3002e2bac4eb8aed12522bc4071801715d61b144eb8411067a2bc4573802b02fa131c04585810c6614ea071c0e7000215d40ab859101c615f2073caf115da24a400b8ae715d603cc015817d098e022c03280930b81038e0218698812702a40bf406583aa075c2ce89d7047a151c1068001062215d40ab859100ca15f2045caf102de09c4153403d802e2bac02780f3010200ac0be8af10b3a275c3628ae7047e0a9c0ea803d0b96294c345835f01a61d0457881d5041a0d7c0eb801715ce18a4049809b0166034c11f888b113e2bb44948a8b03f610d4054808b0b5604542d7409395ce2bc40be81d5041a075c049820d06be1d0c04284348127013c00b8af101022b9c314823f098e056c0018375031a0274197403d847e0a9c0ea862902e2131c1fe8411067a03ec3448565041214fc132834b0a76152c17485c5007a054c04985c101a600bc286848d0209024e1f983110809020657589d70d8a09a452b83290e0e024c208836504f500ae0798af10b3a005c57589d7009e1b145768929151600ac0af83dd0dbe131c0a781d5041a1a2c3e88565021e15ac07c8302805702040798af10b3a005c0278aeb15da24a401582e50e0e1a2c33680dd043900ae09a8d7d009e340c5768929002e2bac0ba82eb0eb20c3c57380f301c6039c77380af012e0b54058863b0dc2058c0408d5113ae0ea45458e5715e23a54702811319de0da41be86f106da0fe408681c703ca11fc736866f068618cc108850b036a0b8c18e802b0b960062015c4c715d61b14336841102ee0cf4015411395e22b9c263816f06c60d7c2a382d1054d03de2578aec81cf2bac3628aed04d2295c04984a281c7395c6be804f1a062bc400b8aeb0d8a275c07980e7098e053c67781890db20bac3ac83a915da24a42ce808101c61a2c1be83ab089e2b9c0eb835f0a8e296409a830f1dce13d46a8801b0aca1f5c0bb86330d61006e677804f1a062bb41be8e1907522a2c72b8e950166026c00d82d5021a03dc3378343036a22ec3308e0508561cec73a84511cda1cbc10882b9138e272417e8373087903de57680b301360b5400d8e5708fe124c39d40e395d6275c3628aed0cda038c38380dd0439039e575826914ae1c1c0714081809e005c57586c501e62bc44eb84cf0102057c1ee814f06821702040caf115da005c57380f3009e2bac36284f50b3a275c494808102c21cf4073811f03ae03dc0bb824b0346296434587dd05ca0d7c4e18435042a214c18440f78c5208fc35840e7809e2bc4573801715d603cc2ce80e705ca1a2c0c5866c81cf2bc4027801715d61b144eb80f3099e053c0eb81610e7a2b9c2ce86e30d160d7c10680d3047e0b443a0811281032bb45738a8b01021b84206849a8103013c00b8aeb13ae03cc5788ae70e0e03dc3148171099e08fc362859d0dc6172c34582f706be07542e080d301022bc45768a8b15ce005c0278aeb0d8a03cc38389d701ee1b8c2e584cf05ee1674345835f0b82075406980e706c6296408e815a822b045442b82148057112429d82e90b0200aa0c5c177047e1ba20a7c2f702de172c17280e28033395c0e38e1915d61984228872f00320bcc0c68230823f08fc16882a68103000c3ef87d702ee150c1ba85490a960ba413f82c50102053c0db411d81a62bac3838aed047e013c36284f513ae24a454582d10e82081c0bb81a30fba044c3cd857d02ae22fc12885590ad6047408f890b14da109c40089c906dd044e042843481cf18a40b884cf047e013c3ed87d702ee039c2a1852904520b4c0a981bc81ef2bac52b85b3146a19b2079c0f302be05cc5788ae7098e18cc339823b03261ac2079c17315e216745738517000206541b1854705a20a9a076c8bb063e062c308409582e61e0c3b7406f9c3210ac72b844f15d62bb473680ed051e0a4c77b8ef90cde0d0c2b081b50a3e121202ace190dee395c576844f004310ac0bd401795da005c1ce8af103220d640278d0318fe096c08985791252395c6be81351d2a2b9c39385b90eb2008402a8ed500de3b9c6a88cef039e11dc7028063021a01f425e866f08fe10ec63782d880fb2bb454581e10eae1b844c3850b007a0f14171838e80df0084576801715160ffa02ac185032100865788ae7032210741ac865d09360acc064823f0a1a0b4410b84a9015618ac04a81fb07a2146406282630c0603dc079807d0785005e5718017032212a4578835901922b9c0558519004219643288055095e)) (q (ReplayFast.packedGroup 6 0x24a454582d101d6016c04b83dd00720c2c33d81770c6a093c2a3803c80b715940ad8209078e0304484833d00d629ea01cc9d706b215d40ab85910afa16b4021871f07360e1a01acaed002e275c4f789ed0aea02d2017caed138e013c52982fd15e2000c3a481850b5235f41d481751a060ac4677837d072a1d6409a84d51daa3b9c72b8e95077621fc23d8d5107560bec031810d097a19bc23f83f9087500ae578801903ae05cc0018ae7034e137433e854700560c2c0bb82d1012500ae5738af100060d6400885c70026069c26e80d30032075c2a3850d0cfa2bb40b98ee70e92001c00b8929151635f40158a5914a623ec16882a50e8234e4159802f0b4e190c06a884d042900be576892915e2013c6a8814b1cae06140d384e11c0a0ea40ba8d03056233bc1be83950eb20cdc0318a8b13ae057c017813509aa3b5474a80350166026c1c9812305aa167c5278469021a271c25e82fd0cde10f41bd4035830a069c270892915e20d642e3801309ba034c3a08a8b13ae057c01787490aca193c17a8a0901261c74021841b031a15d40f783e28057013c576801715e2000c1ac818509c200640eb867d15ce13742a385c70026034c0b9874913ae1b14545802b05a21d043198093015205dc10482630cce15942db8642805f1844212831d0aea055c2c8838d0af900ae45d831f0c220444484401995e2000c1ac85c7002606143a48ae715da2a2c1ec82f709c2137408d858b01a608d428386b70a2e01c2008c01713ae2bb413484d90aea02d2003c01715e2000c1ac8185000e171c26d82bb0a361dcc00980bb0d361d244eb86c515da2a2c313843702ee020c185801111ea1c1c10483dd0ac900463a4835912520ddc36785f10b160c742ba82250b2202742d686d2800f2bb400b8ae7000606143a48a8b13ce07f4027826914ae08fc57883590c56001c383819d07ba02b42b2848102e60aea003c26915da13642ba89d70169000e573804f002e2bb44948a8b1cae2bc46be81351d2a2bac70c86c513ae000c0168b410cb219440ba82eb0eb20c3c00882e511da23bc70286d713de279c26184ed0c6601dc2ba8ee702be06741ee86df1cda169423280ad138e272416886e7000e2bac4eb86c515e216741138a03140227f42e58303021e049c2b28019113e222c02d84190a0213bc05340198b96043c2dd824b02ee097c21180df0da209dc13681af0e6a117430783f6800f3b540038d5102ee34e421180df0a2a0b3401a836d0a3e078425f400780322bb436b84e11afa013c0ba82eb0eb2381437b82e51cae2bc474a85cb14b2294c47985bf05fa38c42cb83690de21abc003842b0526149439d84c880331c841254011802e2bac4eb8aed00062bc401685c30969000e02783a9002e2bb46be81351d2a340c00c8ed50006144c70280110056004407b402b9dce33bc0c486d905d61d64187802b06fa0eaa008c00315da2a2c36f840d09362b9a001caeb15da004447784c30dae2b9c5768a8b00061b84206849a80072bc4576801715d61b1400c801105ca23bc261870704d2136c01788ed0a2e1d2434f81f315ce08fc0bb81610532056c00182d1054e075c13281ff03f60544161833902b2099c29f402f8e922a2c45d831f07261844214801b8222063a008c0191daa354470c8ae7009e0ea45768e571afa04d474a8d0302ea0bac3ac830f0022006c057809701620b5431d8e05005e005c5768269011500be7738cef06d20df4378836d07f204340e383d308fe19bc0da80390cc20de4262401b802204d46be804f1a062bb400b817505d61d6418780191daa354470c8ae70752395c74a801b1dce00bc677836906fa0eac040844f09ee27bc2988e05030601bc215873b073a076423f83d30cde06d401c866103c211441a9806481031d6476a8d511c322bac72b8aed1c0a1bdc1b6842b005607641ce84a506ca167c25e866f08fe34e400f406587f21cba017c2eb0eb23b5457583a915da145c2528e0519de0df41d5802b80aa154c037401195ce2bb4017801915da005c573823f00560b4400882a6805f1b84545840d093500460278af115162bac36289d7047e0ddc3a480ed0aca006c26d8629005e07540eb85cb15e2136c11f874900ca10a40aa85f10e820c7400880d280cb08fc1af820d01a610d43a08084805f2bac1fe841104120cf429f82650a76185c268856f0b02187c308402b82e60b44153401b95d6275c04086490a2d006600b8aed00560064390819c8033013c00b802b113e05f40798af10b3a2bac5738aed12522a2c00d801905ca1c1c34581610e7a0374545823f010d006600d80b1012e18ec57680af05aa00ac0798d51002e2bac4eb804f0d8a38641d48e571afa04d474a8d0302ea0bac3ac830f005e006404782691dce33bc1b4837d07f21bc40e3874b089e13dc23f81d90cde06c40da830b081e19843e18e75082225e47364019805e04d46be804f1a062bb4494801715d605d41758759061e006c05880970c7602bc16a86e102c600ac0be80f315e216746a88ae707522a2c72b8e951c0a0064578859d047a08ec0328423041a19cc06c83a7006e100200cc2a719de0da41be83f90de20db40e3810d08fe19bc0d8808b1dce07940da8e6d094a00644c381570b020d3c2be40dd95da1b8430d8423138e2724429821d04ae0374160408b95d6) (ReplayFast.packedGroup 6 0x135c2ce82d101561b9c0e88150805f2a244ad840c804302ac062401180062bc4008803915e2004432e8021046a2b9a008c00315e22b9c0128e191afa013c6818cef03122b8c1d4873305d61d645738af11a720114637837d066e13dc0108003091e04041d887571aa221fc4408a8907fe3b9c2bc8135061e2bac4e7893500323a5411a83fb09da27bc54c8a9f0e5200bc0108af115ce000c2d5833109ae0042017c0330aba00ba019cc7f06ae1d2c23a846d1c0a0efc1da83bd0cde06c40e084bd00663b5422a8227044209d42e589790c1d01165788ae7000600940108ae715c61d24350800315e216ac19884d7002100f62d58014804b01fc26b85c080432bc4010800315ce19741268a89081a16ac012403989ae036a012c1d503ae135c21a40219aa22b9c6be804f1a0633bc0c48ae307521ccc2418d390b721d6428387491512006470c8003091e2bc40108287050a10342d581950b3a16a41248043020a0df40a5833709ee009422784751cb210f4102895b027a09d42f886b90985009670c804f1a0633bc0c48ae307521ccc2418d390b721d6454487490a0e2bc4142828707fe06542d4824918de0df419b84f70086167476a85971dce16641918ae7047608f413e818705663a5426b86330a8e19040128579015604ec08c8117059a078463f80a5008a086c24b85df03760ccc275820f04ee08ac2058e58806b3b5457885a90b322b8c06883bb017e38c42b2859f079a046c2c18e58805f24d40d2839109c627bc2ba402195e22b9c001807f0042135c2e082d1054d0086573807f05662a2449a848f15e2196414083e709ae18cc272840d064616ac05584730e621b9c385827702a200dc018810502b206ec0c0831280332bc4001801795ce0b4403f80ab0dce0832008c5470a4500260ae8a89000f09a4116872280072b8c576892915e2001c016821d009e340c67781890db2120c0088ed515da002470280af012e0b54058863b002e0f745788007005a000c1cf83a91cae35f409a8e9513de279c4f68ee70946386c23e837d072a1d6437b86af021a0f4c6a883ab07f210ec23f803508610046576800715e2000c4948b4106b2167415f8a8b07f5002657880071682000c5738aed12522a2c004801900220fec57685c70e920d6454584e100ce020c19d82188023001c576892915160fec57880030032171c773804f002e00247028ed519de062436c8007168200b41ac839f15ce0ea472b8aed1afa04d474a8d0309c2019c010819d0a2618cc1758e6d0eb200bc19d858909aa018c1ad86b302ee00442158e1b0d8a1b9447a8721049500864f689ef0aca3b5467781890db21d241d48e951a06130c28b84a30172386c1b2838908fa0df42cf82eb07561d64031835b0041004672b829307a62bb439d80111cea154c121851f086100665788007005a2bb449489e70e9d002657880071682000c1ac8aed12522a2c2ce82bf07f5001e578800306b20e7c57689291cae35f409a8e95009e001c70d847d00123b9c0c28ed519de062436c803d1c0a0064057809702c602c431d82d505d60da43ac80390de201f4227842b1cda038408684608033013c0018009030a381401e8aed1a0633bc0c486d909063b54773839f026a001c70d847d0752395c6be8e9506fa0e543ac86f70d5e35441d58039085607840ec873b06a600641fc875e807b0024001818515da2bc426d80bb00b600f457386e11516103424d40359cae35f422880350ebd016e3a48a8b010610da01ec00315ce0614578835915da00ac26d80bb0aca0ad424d402b95e2171c0098749151605cc3bf80950d361b7c26e840d0d2900263a48003073e04d40038e1b08fa2bb44948af11afa3a5416b89e700563b547028009007a1b3c01c84b905e100f60018af106b22b9c0d3819509ba14ac29781d70a8e1ac201cc04f19de062436c82eb0eb21bdc00883a10855004672b86af00222bb2017c37d07550026576802b1c0a279c545874903fa3b5416b804f04d2000c1cf8135000e386c23e8ae70752005c4948e5715e235f474a8d03047e00bc67781890db200e42d481cb0d9e1d1418e8a3b147200f404b86e107ba18ec16a8d5105d60da42d086f10eb21b04227842b021a1cec1be83d308fe0fe4337875f053a1144330826108c607b40df82791df6153422d85f308b200242b1844d042a084c736403d951607f402782690aca09641e382030d7205f42d082a702be075c0ea81e88073000c57883590a3500d61e5843c805f000c578835902e60aea015c1850005006672b8aed08a2090c33781b10d2e06d2008c1d90e76088c25e839d07a9001e57680070dae2bc401585a915da000c008818511de23d43a480170d8a2b9c54584e113ce130c1ee85c7003204c43198589048e087c104402b95da000c003801111da23bc3a48af115ce2a2c0158a7b0032069c0b981d709ba19f42a3815f0d3e0b440fb402b89c2069a008c749002e2bc40018ae715da24a40088185003205cc01585a90ae600d436785f10b160c74017809707ba00e4319833b07ad00be0018af1002e2b9c003801106b2171c0098019005616a42b98173006a061457687490d9e2a2c08d858b0be20c7401e8e051252275c2b281551102016c52c802e80b7270438a87110d3e103c0bb86350b1100f60eb804f02e61d244eb86c515da))) (q (q (ReplayFast.packedGroup 6 0x2b9c319801700050026135800580062b8c3c08af10012197426d800d06b2171c0d382bb048a004c2a782910352000c29b87e300da2a242e3835909b60324573816500a618a40bc800f088e1b4c090815909fe17d400289ef13da130c2b2812f075d00360128aeb00122b9c0018ae305a208fc3a48a8b10ee1e04006800315c615542fa82d1047e1e040cc8177061617a438384a4801b02ac0cc863d02ee202c18586df0e0e0c940018ae3019208fc43b8749151611cc40585ab001a1b7c370878105a206640bb830b0c521cc4578826d04ee009c2ce85a90bba00842d080b70d7d009e578820d09b6197406481950b7e075c14585c10b76171429981fb06561234014402580122bb4573801d80062b8c3a48a8910ee14dc00e402180062b8c43b87810b5206a41dc856501fa001409e820107321aa200ec2d1047e2bc426d865d01920f84010803908e60f3c19282f7055609b439a400995e2000c571853710ee1e040048a8b125219fc2728635003a06141ac85c70b7e1d242d481a915ce1f8c393806d001e020c038401d95ce0074575804f000602ac571853705a204d46818cef03120ea4399848318fe1aec1ca800918de07341878e19125219fc31a86d715e203242bc87811dce3a541c889ef00220124373812f011a05744778e0509ee10ac27d84870d7e042c09281ad0692225402189c9095a065c31f8519014a04fc012800315c614dc16880a501921a1428c8749004221dc3c0859d1402013403481a90b76054412b808502da14d41c240259daa015411180170b4607d200ecae30006002457585f50021005e573807f002d004636b88770e92160a004caf100062b8c29b80c90f022bb4247800905ca00442e3830d15ce1c9c0bc850f0c6613942df85a90b4606a43f1806d0032040a008cae71c0a386472c8aed009e340c677818915c60ea43998483000614dc63f86bb072a15e477381351d2a00440e68413003a38640048aeb1c0a013c6818cef00062b8c29b8c7f0d7606241d4873309060e5400881cd0dee04d420986330e922a244778aed1cb215e443b87811dce3a54074815f18de074c227842b006a005a00ec0a118de074a00bc2d115e202ac012801680132bb42478af100062b8c29b88770f0200241ac85c7061a1d24573872702f218cc28784e50b7e16a42d181a907721f8c036801901f900265768009009e000c5718537002204d46818cef18fe1aec0c483a90e66120c1ca81cd061e386472c85791dce3a5470280a118de074a00cc1bb001d005e57884d7091e032400b86e7032a054414d828d006e00c4398810900e60562008cae715da2bc4012807f0636131c2ce84d7091e000c571830d06ce140c0e885ce80132bac00185f5029203a2003c28f01320382001c003000e0024578865d06b200e415d400f8aa208640c684c080132b9c003800302d6129c0038af10b8e0d640018ae70012004c00784dd01a610740128232801f0024573800715e2171c001802505ed0026573800715e21074001800900fe19f2004caf10192001c0018ae70c6601fc26b833b0b8e0d6424784b70d66054401b8047062a0564051804109fa0a1c14081f8800f03240018af115ce0094003865d0499001e09a8d7d009e340c677818915c60ea439982eb0eb20c3c001801115ce01fc5788d5109ae0a7c7368e19091e3a540198ed5000e168c2cb801d15c6013c6818cef03120ea43998d7d00120df41d5400995ce2bc40018011004a001c007856d046a013c0198e05026a35f46818cef03122b8c1d4873305d61d641878e190b522a2400c8e95004e05740048e5901423b9c4f384b314f5009e5788ae709ae08ca00ecc7f05a202ac35d81cf1a72008437383a309ee11e40a88037006200745448ee713ce13fc25c8a7a803b00742e28294803b08dc00e843d038612f200ec3df0eae0abc08440098a0e1d242c18008801f2b8c0278d0319de06241d487331afa003c1be83aa801f001c5448ae300062b9c03f8af1001e057400e8ee713ce09a427f822d097229da00ec04f00062b9c03f8d0319de003c702837d15e2001c2d18ae3006635f40278d0319de06241d4873305d61d64001801115ce00946a880191d2a386409a830f01423964494842b006e057427b8a891daa0ea42478af109ca17e415483dd033a1b7c69c8659015a10341d180ff0806041c0778417085a01ec0a6817a801f2b9c3198af109ae151c0a881930d61002601785f0800f00cc5448ed5026a35f40278d0319de062457183a90e660bac3ac830f00060044573807f15e200941b48d5109ae0a7c73680191c323a540ca86590ca2001c5788ae7026a013c6818cef03122b8c1d4873305d61d641878e19091e3a54702801d006e003c004870300e60e2c77380270bc21bc40508e59015604ac2038415085900765788ae700fe18cc26b854702a2064c358400798fe0b4405586bb039e34e401086e709ee11e41d1815102ba00c4003804f1a0633bc0c48ae307521ccc0e786bb0e9213845788ae700fe135c16880ab0dce0544018829f1cda04d41758759061e386427b8479004a0654328865915123a54702870307020c74337862f003a3b9c25c8169007d007676a80a1097a39641838757083e105400e40078b7e16ec11b843d08ea0f6c33780071dce12f404487568067000c573807f15e2) (ReplayFast.packedGroup 5 0xd4411c82db042a22ec1e0815b064202f2000c00115e100360be80ab002604e2000c001000a000c5748ae310ee0022000c00115c61bcc008800e80130c04257400195c61d240028a9100062ba443b878115d6123c2f6863315e20c34494842f01220ecc06687190c7217442618895005a033c1a28297068e255c4a7895b0252002400a831b0b3a0b7c3958241099a083419680010d16088419e800d0a02063a00acae315d628543088a4d01ea0b2c57e832102ce050c082804305ea1ecc3da801b0ac9004e0018ae900a2031c341401180062ba42f680910e32051a007c00315d224d4272837f0d92123c0d385a90b462b8c319874910ee12ec2f6830d07d60ee40be85e5020a1aac0e28018800b02ac002400d8d861f042f4400595c62bb40018ae90c662a242478877097617b43a4830d02fa0c942f282cd043614841f8400395e2000c1b0800500062bc432f86f8800b0034576800515ce000c578865f09120d840558ae305a2032c37381a102ba0042006c00300ea2bc2005c49d15e100160018af10cbe110400289e700ea1be436b8aec800b2b9c0018af101ae0014005804b091200340018af10cbe035c571874906d600ac2e38a8b046a1a9c237850709c21a04038400d86d60772005cae715e234e400180d705c20d842448d7d0cbe33bc0c4804f1a062b8c1d4873300160bac3ac830f06d238140068ae715d60014545800315e2197c06b8ae308ae003c0b98517046a1b7c206400f95ce000c578865f01ae00141b08489001e004a006ce6d00ea1be40078e57046a06541b682b3055e16742cb82930eb63b540cd800c80272b8c3a48aeb139e2a2c5788235032a141c193859d0b521adc2cc80bf01e201c427084c3118a094c2ed400d9aa2007c006400f8cbe13e4072400d88fe077c70c8aeb1dce39d422281eb013e079a004c881076d00160018af100ea2bb2001caf1001a24a400280030eea12bc5458ae700120d6457185370f0221dc007800315ce002401d8af0801f09ac4f3874902ca1c0417381d503b601c2006cae70012000c0028aed04d62a244f3863305fe003429b8ae2801b2b9c0d98057066a178a004c00515d6000c0068a8913ce004c00289e700062a2400482ff091e2b9c31982b715d602ac52b8ae30f020c340648017127e0be411687070d8605040858453002a19a4144800e802f2b9c002801d00b1004e57689290c26051402e81ad152e271c4e48ae310ee1d24243826f12a6202a007c6b504010036578859d0012000c57380ab000a131c0068a8b125212bc02e8ae315ce08fc3198af109f605f41b885eb04ba14e42df835d04190036578859d15da)) (q (ReplayFast.packedGroup 4 0x62457183a90e660bac3ac84d51c321bdc000800f07da0f943c08383000a2bac139843303b2005463f81cf000e3a5433783431cda12643b084b11aa231bc0f883f307ea2b9c0558749152218a443b8e5715e217dc30085ed09760244066871902fa0dc42f584c3002208340a88177031a202c1648ed500161b8447684a10b3a008c2b2812d026e0bd418c86450079003e0018aeb002600545748ae30f0217b425d8091085e1c64007401587c20002009c00107c22bb2000c00115cd001663f8d031af6073c00a4001800200140018ae9001221dc571400195e2000400986f2802b09cc1674013800a247c00184e50c660004055833b048e04cc359807904022b8c574878110ee0fa425d83eb0d3900060008af0800f10ac7368006800300140018ae900c22b8c63781751a060ac42dc8e05026a386443b822f19de1bf42098d7b0eb20ea41d5835b0856000472b844f03b215e46a881f104e610ec2f68719097605f463f8781085e0244319892915d63b9c141800f1cda02ac1828e751d2a090c1d2866f0ec20d0c258801104aa118c2358d39037e0cfc0e48278802338645758ee71c0a15341aa82a3037e09e477d82ed1dee154c061805f0355003e49485d115c61d24261889510ee1e045458457139e102414c85e90f6206a42108a4d149e) (q (ReplayFast.packedGroup 1 0x17b2002c00107e60fd40018ae915c621dc3c08ae7000a000c00683b2800b000c5748ae310ee004c0048ee7002638140018ae9026a35ec0308d0319de) (ReplayFast.packedGroup 0 0x5728ae1000a000c00083e515c62ba404886390e32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408042008001000004480001000000000000080008020000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408042008001000004480001000000000000080008020000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408042008001000004480001000000000000080008020000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 77, 87, 103, 156, 175, 178, 182, 204, 219, 229, 234, 243, 250] 0x408042008001000004480001000000000000080008020000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
