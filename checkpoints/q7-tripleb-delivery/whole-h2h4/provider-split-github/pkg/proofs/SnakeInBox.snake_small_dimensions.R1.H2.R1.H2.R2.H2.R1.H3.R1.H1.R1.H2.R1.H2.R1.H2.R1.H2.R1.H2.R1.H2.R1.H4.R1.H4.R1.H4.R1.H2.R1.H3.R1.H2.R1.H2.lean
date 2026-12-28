import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12263d272)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x152e9e28e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61b43582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235464859)) (.fork (leaf 0x17a2744d88d) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x141852)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e635469893)) (.fork (leaf 0x1a228448889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1706d929e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x13e84c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15a2444688b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1616bb296)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe1bc35867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17e27c4d897) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x144858)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x188f0a2ac)) (leaf 0x1b633c668cb)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 32 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 54 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x129e4c276)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c6388f)) (.fork (leaf 0x18628c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15a6ad292)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1b43582d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x141e7c284)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xe619c31843) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1aa25449815) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x153876)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21d42a835) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10e615428)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1376674cc)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e2344668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x14d86a)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021c43786d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d639c718c3)) (.fork (leaf 0x14227c4e899) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14c691520)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1dc33847) (leaf 0x7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc558a3) (leaf 0x11a62d26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 34 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 44 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x125e44274)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2022043c841) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x156ea6290)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13ee764ea)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x102139) (leaf 0x1e635c69893)) (.fork (leaf 0x16626c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x176ee62a2)) (leaf 0x1181c5)) (.fork (leaf 0xfa1d439865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x134e6227c)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d855) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1646c1298)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1b22644a889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43a869) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 51 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x12de54278)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x19e32c6384f)) (.fork (leaf 0x13623445883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15e6b5294)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba3546689d)) (.fork (leaf 0x14227c4b81f) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x144e82286)) (leaf 0x1722d452895)) (.fork (leaf 0xea1b434865) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x15587a)) (leaf 0x1a232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11161b268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13a66d280)) (leaf 0x1101b1)) (.fork (leaf 0x1be17c2d81f) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ae354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14e8ec)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61d439853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844f891) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x14f69728c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1b627c4d893) (leaf 0xed5d33a4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2c4568a5) (leaf 0x11e635270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13a8c4)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da3746684d)) (.fork (leaf 0x1021fc3783f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x148860)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13de744e6)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1b635c69893)) (.fork (leaf 0x16625449883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1736df2a0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x133e6027c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xc21742d855) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2b44688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1626bd296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1be27c4d81f) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644b889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x18c7112ae)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d638c6586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12be50278)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x10c159) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3446788f)) (.fork (leaf 0x15226444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x15ceb2294)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b235462895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x154878)) (leaf 0x19231c62889)) (.fork (leaf 0xea1942a835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x110619268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1386694d0)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234466891)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x168eca592)) (leaf 0x202304588a1)) (.fork (leaf 0x1021c436851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219c32849) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1762744d88b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3583b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62bc5582b) (leaf 0x11c63126e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 38 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13b8c6)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x14622c41803) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1498e2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1b435865) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1428d4)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe619431823) (leaf 0x112a23))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e634c49853)) (.fork (leaf 0x1aa2644a893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x152874)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1cc32835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x10d613424)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x13666527e)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742d84d) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e2344678c9)) (.fork (leaf 0x13e2444788b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1656c3298)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10116f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c470881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2bf)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762b45588b) (leaf 0x11862926c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(start h 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12fe5827a)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19e31c4784f)) (.fork (leaf 0x19623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14b866)) (leaf 0x1822f45689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be2fc5089f) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x145e84286)) (leaf 0x1722d44a835)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x185703604)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722a453889) (leaf 0x1358ba)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13b66f280)) (leaf 0x16e2d459893)) (.fork (leaf 0x10915f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b6354698c3)) (.fork (leaf 0x14224446889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14f86e)) (leaf 0x1c631c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844e891) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x150e9a28c)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1d21a432829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c4c859)) (.fork (leaf 0x17627c4d81b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3446684d)) (.fork (leaf 0x104a07) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1622b44682d) (leaf 0x139842)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 36 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 60 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 45 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12363f272)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x760d419813) (leaf 0x19a3144684d)) (.fork (leaf 0x1021fc3b83f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x153ea028e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d673282)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b635c698c3)) (.fork (leaf 0x340580a012223846010) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1508f0)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15629c51883) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13365f27c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15a2744688b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x161ebc296)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3382f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x147e88288)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13225c4a889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1578fe)) (leaf 0x19e3346588b)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d22c454889) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 32 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13c848)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3446788f)) (.fork (leaf 0x15224444809) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15b6af292)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x14267d284)) (leaf 0x16a2cc52835)) (.fork (leaf 0xe61ac31843) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1aa2744c895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17def42a6)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1d432835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1111e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1348b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x137e684ce)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742681d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c234466891)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1686c9590)) (leaf 0x118a2f)) (.fork (leaf 0x1021c437851) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14ce92522)) (leaf 0x1822e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1762744d893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62ec578ab) (leaf 0x11b62f26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 48 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x126e46274)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x20220430841) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x157ea8290)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f6774ec)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1776e72a2)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10ce12422)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x13f84e)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742d84d) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2744680d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x164ec2298)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1b22844c889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2bb)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762b4558a3) (leaf 0x11762744c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x13d8ca)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de33c6588f)) (.fork (leaf 0x13623c45883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x15eeb6294)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10a16d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1be2844f88f) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x145683286)) (leaf 0x1722d452835)) (.fork (leaf 0xda1a432825) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x184f022aa)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x15229c52889) (leaf 0x111e1c268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13ae6e280)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ae35469893)) (.fork (leaf 0x16224447889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x16c6d129c)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61dc39853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14fe9828c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21e434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646b899)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeddd43a6)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x11f637270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 49 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 53 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x125643274)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x155ea4290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e6754e8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xce19431823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e635c698c3)) (.fork (leaf 0x13625c49883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x151872)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13466127c)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc21742d81d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14c868)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1422644a889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2b3)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1762bc568ab) (leaf 0x13683c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 33 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 47 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(start h 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12ce52278)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xf617c2d853) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1922a444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x15d6b3564)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1942682d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746689d)) (.fork (leaf 0x14227c4b88f) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xd219431825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1816fb2a8)) (leaf 0x1b232463889)) (.fork (leaf 0x1ea1d432835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x110e1a268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1408d0)) (leaf 0x1e22c456831)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1a233448851)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1696cb594)) (leaf 0x18e31461883)) (.fork (leaf 0xee1d439863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1c22844f899) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1468dc)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21a433865) (leaf 0x72064))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19a32c6284d)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1388c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 49 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x128e4a276)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be344678c7)) (.fork (leaf 0x14624c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x159eac292)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14167b284)) (leaf 0x1e62cc49833)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x1aa2744a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a6ed2a4)) (leaf 0x1ae32463847)) (.fork (leaf 0xea1cc2a835) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1131a5) (leaf 0x10de14426)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x136e664ca)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1a233c48851)) (.fork (leaf 0x19e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x165ec4298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x108a0f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14be9051e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xce18c23827) (leaf 0x5))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e2744d88b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d62b45588b) (leaf 0x13783e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 34 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x130e5a27a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc718b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x160eba296)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x146685286)) (leaf 0x17a2d452895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1568fc)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1622a452889) (leaf 0x113e2026a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13be70280)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842f851) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b635469893)) (.fork (leaf 0x1a224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x16f6d729e)) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c63867)) (.fork (leaf 0x14227448821) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1478de)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1d61b435863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3446684d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2b45282d) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x122e3e272)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x15369f28e)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1d61bc35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ba2744d88d) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1418d2)) (leaf 0x1762d459833)) (.fork (leaf 0x1021842c821) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e635469853)) (.fork (leaf 0x1a22c448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x150870)) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x132e5e27c)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x19a2444688b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1616bb574)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1be27c4d88f) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1448d8)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x104177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722c454889) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 32 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12a64d276)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21642a819) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c6384f)) (.fork (leaf 0x13224444809) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15aeae292)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x141e7c4f6)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619c31823) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1538f6)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1d432855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1101e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134838)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x137e6827e)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1fa3d479875))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1a233464851)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1686c929a)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021c437869) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c4e891) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14ce9228a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x87))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d81b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762bc5588b) (leaf 0x11ae2e26e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 34 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x126645274)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x20220438861) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1576a7290)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe21b435865) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2844e81d) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f677282)) (leaf 0x16e2cc51833)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x10b139) (leaf 0x1e635c69853)) (.fork (leaf 0x1a62cc49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x176ee65ca)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a29451825) (leaf 0x10ce12266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x134e624c2)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2744680d) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1646c1580)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1722844c889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2b9)) (leaf 0x1d63346584b)) (.fork (leaf 0x1021e434839) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15e2b45582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 33 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13d84a)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xb614c2581b) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be33c6588f)) (.fork (leaf 0x19623445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15e6b5568)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10716d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba3546685d)) (.fork (leaf 0x17e2844f88f) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x144e82502)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xda1a432845) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea35462855)) (.fork (leaf 0x16e27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1558fa)) (leaf 0x1b232462889)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11161b434)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a66d4d8)) (leaf 0x1121b1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1141f5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14224447889) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x16bed029c)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x20238440861))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1822844e899) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14f69752c)) (leaf 0x1722d454839)) (.fork (leaf 0x1d21c434865) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b235c64859)) (.fork (leaf 0x17627c4d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1da3345686d)) (.fork (leaf 0x1622b45288d) (leaf 0x11ee36270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 49 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 42 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 39 4 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 53 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x124e42274)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1488e0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63746d85b)) (.fork (leaf 0x17a2844e895) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e675282)) (leaf 0x1762dc59893)) (.fork (leaf 0xce19431843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b635c69853)) (.fork (leaf 0x1a625449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x173ee02a0)) (leaf 0x1aa33462845)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x133e604be)) (leaf 0x1622bc56891)) (.fork (leaf 0xc21742d84d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x15a2744888d) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1626bd578)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1ac2782f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e25c4781f) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644b889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x18ff1862e)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 33 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12c651278)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1a233c4784f)) (.fork (leaf 0x19226444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x15d6b3294)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1b43282d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746a89d)) (.fork (leaf 0x14227c4d897) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x142e7e4fa)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xd219431845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235462855)) (.fork (leaf 0x1aa2744a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1548f8)) (leaf 0x1a232463889)) (.fork (leaf 0x1ea1d432855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x110619430)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x140850)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e234466851)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1696cb29a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1822844f899) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14685c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219c32829) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61cc2d83b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d62ec558a3) (leaf 0x138840)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 35 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 52 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x128649276)) (leaf 0x1de2fc588af)) (.fork (leaf 0xf21642a849) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c6588f)) (.fork (leaf 0x18622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1596ab292)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1ac3284d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x140e7a284)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba35469895)) (.fork (leaf 0x16a2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1528f4)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f1a5) (leaf 0x10de14266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x136e6627e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1a233c64851)) (.fork (leaf 0x15e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1656c3584)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x10716f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14be9028a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x20238460881))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e2744d893) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x63e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d62ec568ab) (leaf 0x118e2a26c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(finish h)⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x13065927a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de37c6784f)) (.fork (leaf 0x15626c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1606b9296)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc3582f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17e2844f81f) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x145e84506)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15687c)) (leaf 0x1d236464889)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11361f26a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13b66f4dc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16224446889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14f8ee)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61cc29833) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1c22844e891) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14785e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1422744d895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1da2c45682d) (leaf 0x1398c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 42 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a844)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3785f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1546a128e)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be3746d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13de74282)) (leaf 0x1e62d459893)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12e25449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x172ede2a0)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16629c51883) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13365f4bc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2744688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x161ebc576)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x104147) (leaf 0x1be36c6789f)) (.fork (leaf 0x17e27c4d81f) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x148689288)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1422644b889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18bf102ae)) (leaf 0x19e3346584b)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d22e454889) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 33 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 43 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13c8c8)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x102159) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be3446784f)) (.fork (leaf 0x19224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14a8e4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14267d4f8)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe61ac31823) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e6f52a6)) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10fe18268)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13866927e)) (leaf 0x1822c456831)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c234466851)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x168eca29a)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437831) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b62744d893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1a23346584d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d62bc5588b) (leaf 0x11be3026e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 58 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13b846)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642a819) (leaf 0x114a27))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x12622c41803) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x149862)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b43582d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x142854)) (leaf 0x1e62dc59833)) (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1e636c69893)) (.fork (leaf 0x13a2644a893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1776e75cc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1cc32855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x13f8ce)) (leaf 0x1822c457891)) (.fork (leaf 0xba16c2681d) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x164ec2582)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1025fd3f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1458da)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b22e44c889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bd)) (leaf 0x1d636c678cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x117e2826c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 51 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12f65727a)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be33c6384f)) (.fork (leaf 0x15623c45883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15eeb656a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746689d)) (.fork (leaf 0x14227c4781f) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x145683504)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xea1a432825) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1857032aa)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1622a453889) (leaf 0x111e1c436)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13ae6e4da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10115f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ae35469853)) (.fork (leaf 0x1a224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x16ced229c)) (leaf 0x1a631c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744c821) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15069928c)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d21a432849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23646b859)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622b45282d) (leaf 0x11fe38270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 42 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 60 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 53 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x125643484)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2022043e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422744681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13ee76282)) (leaf 0x1762dc59833)) (.fork (leaf 0xe61ac32863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ae34c61853)) (.fork (leaf 0x16625c49883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1518f2)) (leaf 0x10f1c5)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1346614c0)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2a84d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14c8e8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1a433847) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c63897)) (.fork (leaf 0x1722644a889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2b5)) (leaf 0x1b63346588b)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 33 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(start h 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x12d653278)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x19e32c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15deb4294)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e2844f897) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x144681286)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xca18c22825) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3646a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x181efc2a8)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x110e1a432)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x139e6c280)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4780f) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14e86c)) (leaf 0x19631461883)) (.fork (leaf 0xee1d439853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x1822844f891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b859)) (.fork (leaf 0x17627c4d893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3346584d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b45582d) (leaf 0x11de34270)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 39 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x12964b276)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf21642a819) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de344678c7)) (.fork (leaf 0x18624c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x159eac556)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14167b4f4)) (leaf 0x1722d459835)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x17aeee2a4)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21d432835) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x10e615266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x13766727e)) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c2344668c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x165ec4586)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x10a16f) (leaf 0xda19426845))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14c69128a)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce19c31847) (leaf 0x85))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x17627c4e89b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762bc558a3) (leaf 0x1378be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13165b27a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13a2444688b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x160eba572)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x146685508)) (leaf 0x1ea2d452835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1887092ac)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x113e2043e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13be704de)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6354698c3)) (.fork (leaf 0x16228448889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x16fed829e)) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de39c53867)) (.fork (leaf 0x14e29451883) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x15269d28e)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da374668c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 54 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eac1024481964a1202258c181100112a64a082b4893f1c7c6ce871c892b2ce4592843e890b05d410544839002369c3ff447999de11e2240cb31167233ac1ee843c88ff07c4105447d99d229046e18a3e87eb0fd467544798b321612239c9c317b1119667483b71ac60eca22ac5eb19dd0ede1db8ce8887311b46744147828e33b221ac9310fb610aa218c58119dd10b64c38a0e885719445f5880086cf0d9c1b0820288372b4c0f48ad888331ebc102441585920ae2202c7ad1071100e10887910fae1e2a200c9a315a50ff656d8dc115b10fee5298a4d04150fe62f4819b05650fc657183f087ef0fa41f5820287eb0ea455f83f195ce082a1f2c8431b4620f208ec11d023e081a1f1cc6f0b090eb65388a7504090eae5228ce8875333ac55d81f1157d0e9e1ef83db04050e8e1f283e304050e861de83c3040d0e668e591da855f0abc8024397855e400a1c9c2af20010d761578ffe84a7094c78b435784a63c521a8c2531e250d3e1298f108697094c787426384c63c221a4c2631e0d0d1e1318f04868b098c781434184c63c02133c2671dcd0ce61338ee4866b099c771433384ce3b82191c2671dbd0c760638ed686370a8c742431985463a0a189c2a31d010c3e1518e7e8617099472f426b84d6393a181c26b1c9909b61368e40854b09b471f425b9c620a9412d8e2285ff0a9470f40a199ba028217dc9a517050b86227843c85b7210c6c7884085a71e9c42042d1908e1e5440342c5a02e269c80c42af9ff2084c7fd42ab91ae236446d88dd04160aa65328a6919f509ee4038d85100909a672b8e59013f1aac04f8cea84cf3b6c1088edc84c73bf43d98efe84af3ba469a8eea84ab3c6478d87d284a73c2c10c8f0c845b3b247638d2d1d3d04360868eb2818f031c7618eb30466031c14f82a31d8608b473a8e851d2e031c15182651d8608b47628eab1d5a3a7c7498e83055239c2119ce891a523a2a116ceb31cce347473440c78556031c1518e87053e39e413d8e6504d6395412a825304ae098c1338233045a47648eb8de4845b08b46f9423384663802133c2671c15098e1318e1884af095c714425384a638e212ac2691c8d031e151829f04ca09ac1368e9b1d3a3a2c7428e751cee39a47308e4f1c820abc12d82551c42388c70e8e11018e383a157ce310e7e38b2155c2a3053e09947578eb11d3e0a9c74b8e851cee0aa672f8e571a2e3962153ce9f1d12348c74542a5854a38341068e0e854b095470842a39cf6085c73e429f84ca09ec7314265853e0a8c132825b04aa38cc71a8e2d1c42388c70e8e110182383a151c26d1c850a7e1358e5084f709ec13682691c8909ee1358e5284db38ec10a8e3c84d739241078e4a84d3094c1328e3684a7095c1298e2684af098c12b8e1684c7099c1318e0884cf099c13491d723aa378a134c22d1be1099e1198dfe84cb094c12d8e2484a7095c1298e1484af098c12b8e0684c7098c13291d523a63782132c22d1bdd098e1198dfc84b7094c12a8e1284a7095c1298e0484af095c12d91d323a2377a12dc22d1bd9095e1198dfa84ab094c701825504ae473c8e68dda84af08b46f44255846637da129c25304aa47448e78ddc84ab08b46f542539bf208ce6708df4845b33746f3422b8012360c0054227801236040054225801235fc0054221801235f4005421f801235cc005421d8012356c005421b800a342c0034219800a34240034217800a341c0034215800a341400342138002340c001421180023404001420f800233fc001420d800233f4001420b99c6337c67b420799c2337467a420599be338c679420399ba338467842019842002a0ffcc1f001507f660d800a83f726ec00341f79372001a0fac9b7000d07ce4da800683e326cc00341ef9362001a0f5c9af000d07a64d6800683c326ac00341dd9352001a0ecc97d0005074e4bd8002839f25d400141c992e6000a0e3c971000507164b6800283871f1c00341bd8f8a001a0ddc7c3000d06e63e08006836f1efc00341b58f7a001a0d9c7bb000d06be3dc8006835b1edc00341a98f6a001a0d3c785000506963c1800283171e0400141818efe000a0bac6d5000d05ce369800682d71b4400341698d9e001a0b3c6cd000d058e364800682bf1b1c00341578d8a001a0a9c6910005053e346800282731a2c00141238d12000a090c6870005046e3418006822b1a0400341138cfe001a087c67b000d041633c800681ff19dc00340f38cea001a06bc673000d0356338800681a318e400140cf8c6e000a064c6350005031e3188002818318bc00140bb800e18b400240b9800e18ac00240b7800e18a400240b1800e189c00240ad800e189400240ab800e188c00240a78006188400040a38006187400040938006186c00040898006186400040878006185c00040858c120022040c605001101fe2e7800880fb172c00440798902002203ac47f001101ce1ae800480d70d3c00240618616002202cc1750009014e0b4800480a3035c002404f81a2001201bc0cf000900d606480048067031c0024031810e0002017c07d000900b601a8000805700cc000402580620002011c02f00010086002802d000d007e002802b000d00760028025000d00660028023000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x38ba189c3131d75166e2cd919e8e97166c8ce473386263af2134c2691cb51a2e3458e6a8e5703e43434715847234dc11e470ba2f2300c8bd40598286016411d43c5a0d60f148364687841e0f7c34347099f46237c7d24703a1822ba486147019fbe257c7ee46fd9f623e8c7d28d548df741ac52a906c8deb10ec69084448a9b15346088ce88c3b0fec30e820a8dab03dc2f582be8da711046b2843a8da32b945708cfa8d9f33b4197859709791b360c486c9858e0aea0bfc54b02fe1442363c9d1083b1924507431d8fae1f741024319859a0ad2185c46d08de0a9e35f875285471ec441c429f828e189a133c41d15d233aa132c3b519d1098e3f587ed0409095e106863c84a71f9c3f08204821b41ac1ea906c818f095c363825304c609ac77d826706320c2c0638265053e0a8c76b8ec71db23a24153810d1d163b2437d8e58821b397c73b810d1d163b243958e68821b3a147388e831d323aac0868ebe86170c2c749831d045a3a9a18cc31d045a0c647558ec1018e3b62363c2551e49095e79d8f390d8e3c9c12b46c784d63bdc1a4835706730954791426b86721b1c1898ec104d60c6475646c79daa0c4c75d8eb31da63b246978ec6862709ac7548ea7054e09b612d8e8e84d7096c1858e9484b70c4c36386c904d609b4362825a8d9309a472e46c78d1639b2362ce2d0cde38aa361cfeb043a3fb2355d0250436409a34bd0330d2e40cc1bb90348d2f33a44e390348d2743ec5aa90fc8d2345bc5f691708b3733bc8cd859b23311a368dd822723790c6e8e1822b23890c661858e9906361a2c14f8e7486170c64346826906151a36738868b9cce1b0473446899d8e3b243be877704151a1e04a808a8d07085c10346818c96202233fc7a7107d18764c48a1688b31164227861d0e4519ee8a684f3229d19e636d86dd040919de6748c09080a19dc4d086748cef03a451f4675880a0812339c9d713ba10f2338c83d0c76197608d820a8c7f2ae4675463b907206b441e463980a2013c11b459b8b3633b22c1c58319dd18de4a887528c6b1d5c31686338ec6082a318c0f708da10fa253c9a515b903a64ea89db0409039607280e90405129625384a5040518be5318a6d041518b63ab815f0ea518ae55d8cea8c532c04582820a8c4f08dc68a823a8c4b1a7438f461b90d2219467d41c9839211522e5caf915e6082a2e4c5a9081116fe5c88b9719f5072601e803f007600bc0208215005600b40118025041a07246778beb0bfe14bc2df8cef0b96074a2dfcce9076e11941d98c13134e16fc270855b0b922e146768b650b32189a2dfc49519de17fc297862517d6120c105861b0f6215ec67785bf0c5216fc4c181d983b2283a314cb85040a1a74675859d16ca189e2c28c948c4b1d84352872119d61b842fc462196c62d8410245cb892a184c2e585f90c3b1a946754587876633a22b2cf551ed514ee7d182791f4912063e5840488ff268c1f3cadd1b322b5a0e4c03d007e00ec0208215005600b4012820d17d617fc0e481d38fa206d20e4c3e719de2fac240852f0aae255c5aa85ff09061afc0e986190a761594677852f023211fc0e445658aca234c46484b1192e082c2b78adb19da166424483ed0b0d14ee30c87b1192223240ab81210c42082a1f3cb5507ce33bc29d8cec83a7155c0e989cb141e260c0e2820b02ae2b6a1f3ccef17d612042978557013e17fc241861d07ce2fac2ab861d090615cc3b0820b0c4218921f3c2b307ce155c0e983fd02ae082c312c9831396283a1f3c2050f221e4c30d8ced041616640ab86a5046e0ff4675824507ce160a311cac319d5188630d82048c3b1aec09c83fc8c371eb40d28c010b7d1866091818b0409185e24784788c2b2694607847c8c2727043708a110e421d841fd41d3838e074c5074611908e1f2c3c68804896305cc0b4871c834f069c258460f8f5a2e0a300ca5f0c01182e8c182212309182617582b28c0f268c5c14605a29a453c5ce8b9f041518063b38b5c8bff24c425445fd8416262456145f9887e35b421d45f18fa22f6a2f0d0932151176e884821f221516be8d285ae8ba70fc456b45cb89fa082c1fd8989142233ac4e085ca8b9f123c2bf45cb87ba10ea2e4c55b09c22e222e2cce90a960eca2dfc56f0af62e22278c4f1235d16be27891ac8b2b1b84390453b891214ea2c8c5670eb1159626585650ae915ee0f981f7141915d64098825100515ce49886df0e4115be0ee81e11419159e6c5875a8ac724c42b14331866233b22b2c6fd0e161d622b1c7db036b200c0da88008aaf05ac2ab820a8ac32d6433684ca8abf1b6c34a455b837a06e43ff455999d2152c1da452f8902131c254849e83931f445f584810a5e12a421581c88a5f1f445f58931086a072640181b5087230240e4447f99de179c677848105662fac49887cd0906200c0da843916a213f423f852e8aaf11fc0fa8a0c8a5f33bc4d2852f0aab123c676455397d6331c3ed8bd9138610e20e4c9c309fa28445ed83fb034a07242a4c697040915062ce85828a7733bc2dd84788a5f33bc56d8ad507da325c2be451f992213420b2c55d02c911fe0b5847e8a2b21244268cfa8a1b4534276914e89fb283c6e18a0c89e346a411291aa89c306a40d687fe89b72fac4e187db17b113463d888c889971d4c6ce8754898f24c436f871e896f) (ReplayFast.packedGroup 6 0x237467d49d9a172433a4e9c11b01fe210a4dec195056505f6037817c936b26d44ddc3f115b126e617682b2936f33a41fd820b132e1f024dacd9b0d6e25ba4d9c453087926c65f28be919f526be18e8bd692f325e467449ad84da26ae6cf8802935330041514995a26226468a29158931f099c103498d912e1a4c2788701067216bc1ab411581fe04543aa498191b6082a4bec2f519f125ee2208d67087925e64ba8dbd19d2198c60483aa92ef28446dd8a1292eb33a43318c090f7d25ce34f83128c2b19b430a44858d7e2b6420d84850eb125c646d86b7119d25be1f8820b132e2b724b6c2b31a7e0ae24b4c64f1422046c40146438c86095a4b3c1c3036623424b2cceb07ea0fc435385fc92b719343b18724929f0fc410589890f8d25263b086b50eb1247e677891d8b3a0cd248cc51d02fd244635d8312921f14e4288490d96621944483c6a912761c7a480c7b10d7e324446448ff8b5a33b247dc7610d461c8a22cc4570ec21162075c0e701d6080a47cc20511e2095a47bc7a911a123ce323825691e31f8c3ef8204918f1f243df81e10ce122ee3ec87d5040922de324825691631a943b08722915f24ac456c7db124922ae35988db1153234c6d288ce8d5b03b445442fd8d5a1a62174c2e905fa33e20bec04301d605f43db415982b21eea251c4a30942080a454c2eb059a05ec15f48a78dde0c4a1bec37b06fa080a452d071210d228e822905a868b4114830430386060d12450cfa91f79227e7d48fc2913b3df47c948279efa3e621a5c34b1ed5095612a8f468d873cb47a346ab84aa3d0234bcf2d1e811a3634586c31f551a2e2e186ab1f29170e2e186971efd170e1a5868d1ed90d2e1a0834b1ead0d0612a83411e85095619182551e5d00e6007800d041a01b41b38038860f2cb410f860085270c1c14940c588f603120d1c55d034516f600d85c284b7096c41342a584b63adc152868b1d9d0c8e12d83230b7a3ae22cdc3970b351d2e1cb874a912f1b143a54893a292457a447d14b22b9220e8a4915c90e7449489a4871a1ce0d72437d0bd21a921b685f90d290cf42f48694861a12642aa42fd06720f92176834907c90b341a483f4857858a4142157cfc9055d21567e582ae906b3e847da48319f423eda416cf751f11031e0638f629053031c7b048279d6e0c8a12dc82704b63a42413ce8d1d490c6e8d9831a86af46c418d4349a36646da19cd1b1236d038e0718f4a85ff038c7a440c781c6031c7a6426b85fe3cc2071c82706720d5c1a480e304d63be2413c2ff1e6d209617f8f32863746d418d44f1a34e13c22cdd1970b351d2e8ca859a8e0346443a54397a2da0e5a362d16b072d0e4e8b483928d27459c1c9435da1f20d721a8d0f706a1176e87a85db0d26440a2edc5db22210b1680a82c4869f404c1a74347a0220d1a1a2d00d06890abe7ed82ae86673f64199430f9fae0c3a181cfd306051b0e7c886ab9ef61a5e7b4868d9ea60d2e79f834184aa3caa191cecd05490956345825506960d047768ecb0645095612a8f1c8d173ad42dece8d1d4109a670e82688733386c134431b87320c6c34691c086370c6c8e44399873216f434691be8b7b0c6c8e34397872e46043489176872f182c8c54393872645fc34891748727182c8c4435d86ba1a4c883435d8bb644521a8c3510d2644121a8c5db22250b161a8835d058a408a1aec6ab20610d4634b903e869f0d3c1a882c520410d46355902e869f1a5c81e4347868e0d3c162901e869f1aac81643478d2e40ea1a2c345068e0b1480e43478d5640aa1a2c69720710abe15783450e023fa21a2c6c31fed0cce1cb83330e023f9a199c6c31fe90c3e1c9830f0e023f92187c6c31fe50c0e1ae83030e023f8a181c6c31fe10bfe17f835101c63bcc1a342ff84aa3c82152c2a5069e0d141998eee854b095478f4269861e1a2c1348303054a0bfc3624439939a274c4e184390875129e2de84a6826708440c881590265208e163814504751a6610786990d291a8610786a10d2919fe423867e903f083c048808a88e72fac23948198422123409d81328d03212c340481584260c9c245831e902708440c7815b0265189637286248c2b1854674480f841e157a406cbe517ea2f6a180c95f0601202e3908d930e4d161615a8d410571160667785851ae2160206cc21701b11ff62c28cee8afb15f467747f9881233aa3fbc21313011fbe10d89bc8f9328fc67446d9842e1b623e3cac119d51f1655e8cea82c31ecc6708160816b1b0467080b48f872afc6754685842a1a123e0ca4919d11efe5218ce88f7b12f467647bb842204ca205c40b19d510462088cea8f73083c04547b7841a00e23dac4c519d91e7e2608cec8f3b12fc676479b898633b23ccc2110f150c4610e831087630ec46744797844e3332399c3b919d10ebe1d78ce88aff08ac66843358afe33ba189c20f0d2909b63e88beb1009038e19a80e31da208ce76387691d91038e39983131d6608cc1898eb30e66038c1368ea51d1a0c3c345826906060a9436282ff1c36343470e42339d3e3a8c119826c81c73a240718e8a8f130bb415f4785a182172c861478381ea03c41014781925a1aa4391477f88ba2c8421f477d8ca215ca050c09f01411dde7a7884f1ea10b4e42382d28ee30f9431d884b04151dbe600874d97ba37145ea46c58d8a))) (q (q (ReplayFast.packedGroup 6 0x812697cce900e211b41d74d2d8d3a0c4a694cad31b962b52692cbdf1b562f52691cc990f753236646857e9a43094c41c4d1d8dbe249268dcb4516aa10fa68bc7b118022e0a687c09b046934361f8820b13362b72334c6690cce0eba685c2c901da0ad2684c9570545332e5618cca9a0f1a943b087249a0b2d3c52b4d0381ee2a6264ecfa3050e3e9241ac2b51a4a0aea418c83510623e8c7d28f9b1aaa3e32561c72102ce1c7a4fec2c9057d204e09e881290e7010c10687b7040a195c561435d993a33ba1a3c35d10e50c3e1878346869f038c7af42c5869e27f416290529a030d3c8274cff869e41321a8d0e506a1333e07c8cce978b11945e24b7b815a2dea67ec5eb0d591a7e43f869f114d2e464e88b90958f029c56346f195121bc25d9c4f917652dde5bb8cea8d870e643614cf792be253415e4cf593c2277c1024cf397d62992678c5390a8e334a673ccef094a0cd2672c0fb0879338e871835099bf19b441c4cdb96ca0cd231dcc010c75336653a86bb07f9335e0c98cd580de1eda669c2cb058233e2667c0fb0405332e532820a972319945c84cc98eda082a555cce9155629ea663ccef0bd6160a555c99f15553306425883e997b31b43cb4ca1933627e41054c9d866a1ee464c4c9b958e081264cc4970932080a563c0a3011221dc5634c838ca6283a346c68d10e5108e211870319d531f65918cea98e700cc01a82389747432c2edcba321be176a028c04f00a208e251dc7231b0a1c92188c84b1475078e0f1831098e31f6c498892518df222c44482048847430421190c2989732444664c418df633a261ed06b1ad641b261ac7e118022d8c5ee4c2f97fe0bea616c6e70d3621e460d49c78306061c101437786ee271c6744c2b8ca225044004037846a00dc11d4c279f1a1c247cb8fac964f194459349958d262e844ca4c25a2b21a4a0dfc1db037d308e42387a51081308667785bb0b01307e55f8a09090930765428a890409306e54486bd062528f628c8a3c8dfb3ecc37e8f8d1f2d039610180e50f6d30661528a0b0415305e59286510e412ece27b8207173a2eca608cba12261042608481070469302e352820a980725344644bf3971a368c5c34bcb925a1aa438f4bc58b0e0edc2a689a717052efe09e8234976708541054bb193461fda5d6c2d704692eae09e87bc974f266c56b46f18de224425d2c513121d18ce3b086328b9f33bc2cb85ce95fb166452247d98de61f6433388b6931b16743fc487199d62adc3e248258e162632346cafd10e1176e57e85da87330e64412430393fa0c0a1a3c9fd068d09a61cc82690d1a3f0a1a7c9fd069d215e4fe885684ab09a41cc825481c70e64071468b873209a434546ab84d20e6435549ff84d20e643468fbc86970e64134834a86830e64134834086470e641348322845b0e64134822c8b870e6413485c31f3120b6063882c912f1c2c44b459b8e16166a3a5c70b0e950e4e38583928d271c2c349487393fe21ca1a8cafd06a10d7657e90e906b92e8e4ff9120974327fc891498b8dca1ba4102433193160cc46754b9982ba1eea5cbc18f0326080a5c9c2bb1a560af25c8c6dd0fce23ca5bfc19b033a080a5bdc0b10cbe18d25bcc9510fca24925bbc7c51b761f0a5bacce90cda303c3e44b739f460a2c7d24b6f86d20db41014b5983060c625abce890dc63a2a5a8c19516970bac15d4b2792762002583c26907320d043bb85648c831964320825696070f1482f8b01a082412257fd07520ee0f1482088a295a313c438085af15a126be4658db11191096e4a6888b04b507fe5f589ae83fb07f40ff8b8a9053222467782ff81da0b242f5858484d7270c5ed40c7873220a417f8f3d03be09ac06342ff85fe031a0efc1df1e4d27fe88b8b6522310e6677481471dd509a61348655073127f64fe89ff19d52bf68768b3921d52b468dc831a84d709ac071494f929e33aa363c6490d8e07bc5084acf8a861442564c195032e2f5a3b6c76d171526b642587d113592b1e10286210f5e100a021c0430f6d2b1607981130ea92b0e3c88800957f1d6406b8752957b1d943b38cfa957729845f18a16957333ac4c586a90c552ade6c986229567082c3308634955733a4604866d04a6231a553c7610d661d620e4c1c900c7018c3db4aa58d72203a550c93b1537194424f4a99832a2a5617982b2951f1d9449b8726950719445f5831d036929ee6748c090cda1f22532ca1103de283a531c66114ad29660398423040d295e35f84ca8edb07ac5c1476b8eda1dac67d4a51908e1e9416d49f387f627ca4f5c9eb142d293e1e58206948b16ec2c44a3d8a2633e24dec2eb137928ee423820a946b1afc5694a33a2b2456c286913922810a967d188e91f49096e35c88c8845b096c11682a49463412482f48639e9e218c7a841df9e9e077c7a8497999d2294c4bc4a2f87e20f9c1fe899b0d6a082a514c7a7171606f44204a2595ce1ad456c4a21a25e450250fc8ed041527d615187b113e9286e7bc8f809433051411a4a0b9f4623b47d24629a18218a48614a09919e06bc4644a0797d62f5a502c37506de080a501c6610f7d280684c90a093ff401c198900893fb401c4c5900893f31ec460082a313eb03cc42049e391ae278a4f9c20b0c3a26244f5cd89142923de46c88f693d31e6410249e584160fc44cb8ade93c7) (ReplayFast.packedGroup 6 0x2f166368c6b19f52c46102869f8d761a7a586c3c520812a666748e510cda2d3c6b145d39c4233b22c7c5b30b1e1ff2264c9871761054e3248800829f32446508d16819321dc43c8204810b03a471b407d933639aa03cc5d30dbe174c37185090a0a33bc15a82b3010a140c2838e3300f20fb45378de9066a11a4236858f1afa14dc66940798a0a140c27d84c90a1214142e986e30566257c7198a990fa230044dc8c23056a140c27d8507054632443d889f5019221041f88d6510922d5472980790dce2c445868b43167618845f08b8b1cde26c203cc43f0bf234f447f87fd00f218840a9814f0a3d01e64af8c01054619bc3d88c910a0613ec2838e47178a33a403c807d19e134f65bb8d3d0d3a38d203ec07d1a6d39be5cd8d369c67141467785031c660fb47374e338ba6142428286e30566140c71988ff0ffa325c741854319d23962719c5050a0613ec26485050a06174c48e86dd0db614243718e330bfe13ec3e88621180239dc5988cef19da16643fe87bd192e051c6f98e809d071b7436d895f1802188472787d11be61dc45738a2507ce1d0c4d184810cf13a063408c0a9cff044c38e4e7d99d219b46ce8b4f1cfa1b6c5554e7d8d6a1d5273dc13d0f7539e63258763101539de72e8d369ceb1944739cbeb036934de69b8cec9ccb2d545a286f48ee30b4c105865f0ee1174e598850919de39944988dc31282361468385050576257c6008e4f0fa239cc1f682d319221afc4fc8ca10ba539ce28285031ce333bc737c3351cdb16646764e6b973a2e12734c99b07cd399e319880a9a5b222c69644c999de33b42cc84c90ff9399671987d10a0633bc27d8e6399da1664730c7bd1cbf051c2154e5d8f4e2e7c0cc4945928a25644d84e5b9096192c4014105820a1c8a72cc9571a0b19b46824e5796722c8c21e4e55934a388a696c6bd1a591b5617986d49c6738cc6764e5396722c8c21f4e518c5a33a2727c54b1c9b33a46bf4affa0ae33a4825905f15fd2ace5a9857e954f2a9c55941eb83d63632725cfa31c123e925bdc63316f6197c724cd990eb918b6074862c9c8f3244617491d99de0f7448e462d99d219b45a7862d1555391606b871c972b2e545cd8cfa9c7338e41024d8d99d20eac6c687c09c87199c4794e0f90f22a92264c4c90f6935f66748c01134a2d3c6be4d7f934a383a6becce91afe324468b8bc91afa1882707cb4f1c1b1afc6488d288e031c042d74b5799de162c2d987fc960f3d945ab8b06904b383c41248a59c1a2292134cb571eca09a2430ce0d10c1178670685e084ab2d5c12a468b96ae3d9434546ab96ae1aaa4ffcb571eca27fa1a5cb571eca0d2a1a0cb57068108b65ab822c8acb3d942b245c39eca2d5c2e1482d9eca20b2063cf65018e3dd47c544f19c1e13c22d7ce0f0b5d3906706908a9c7f3d947b84e3d9eca3dba71dce0d211d38e631087af170538de6748b4f0cce1f2271ac6210ed938ce6778e318a0613ec7104e2f8dbe18cc3944e2d92a219946904d27887a349c2224e2b88da03dc21d4e298f4e070c0cc4e2791b22602712c13b0f75388e6488d169c4305142cc87bc94f72d3c53d4e1f8f0610ea70eccc30dda249270dc3f706692b46707874b15a1386629d8f8c9c2f3ebc7bc889c9c2b19b431688c69c2719b4604883c9c231964321489f913e0c3a457c94d10ea22ba61ed055187a415a707d1a11926468a706d0811c1a420453b90829c1b33ac1f090829c171c8c6c387269c130a2c14382069c0f04ec0ac4ddf99d626246ef4e0599de165c1ee83349c0703b422b843c9af333bc2e7c5e707ba173a2beccef1af215f269bc7b51a6e1e7a6e9cb311ba5380660891449bff2fac2f84dfd8fca1dba6fdc939182d228645083029bf307840fb8bf29bef0bb407b896c9beb166411d4df393362fcc6f8c1fb07cd37be0c7819307ed37b623680e1087d37ae23680e1088537a61f6843a826704f40994de799d2152c1b983ae9bcb2d5c759823306810c8e5ab832283e707740f98bf29bc719b45a78a4a9bc333fc8314ddf99d62cc4354863e9bbb272c4e882049bb7027c11a4d799af2160a191c2330645374e3238a149b8f2f746e48bda9b8717ac6854dc18fd61e620cccb891b822e2a0c8c19103320fda6ddc467089a10fa6d8c957120136ae1878fad1f8120662f58834869f1ec45c7415d82ba2062187c34f061d0c0e1a7830286670d3c1994855869e2152157c34f055d368e3708b25163d367e64b8c2e9b2b2cc4328871e9b07051416380950469286e05380a30cda348237ecfb10dfa1c2450d4d818cca3522660c663198135fe64886bd1a5121ae7a7886b1ea135f633587c89aef255c3d888d49a9745348a78b9f1a9535ce835906d021a293a403c8091b12201a6b7c0b10172253a6b6c663109620f2605cc0b19d534f64238ceb109634f41884d6b8436082a6b2c3f11a1a1adc1fe4d638d761d4a605cc0b07e9356e3328d089ab309dc1388cf89aaf065c3044d558d621a626a9d06b0c5e41b26a8c95f129610526a7c7af0f3135366838d8511611dce3b987790c090d3e7e789411f99038e1a780e31a8e3d12071c0e31eb9351e7a78f511a8e3cf26a5d14d1766453a6a4c6e911e535161ee89b29a7b1a941fa4d3b858e03dc0c487889a73044c10543a399de0e8c48e46178c2e33ba69ac6ef0de6)) (q (ReplayFast.packedGroup 6 0x43472588a08b1f0c44422455594723cb2081ccef1986040a17ecae51e3d040e081855485d30fc4734820a82070dcc78681030a9633b428d81950a210b566378c0283231b7c49881b51ccd040e1b98f0d17d61f6c6768919020624c436f8b310ca239e46a681b504162f3c532410386e63c3467689190a962fac79b87db0b323ce41f4819107d62f3c5e3890b0206152c1b981910a220fa45f587db026611e42c785b907ee03ac264820d1b763c8451e82d50089040e3298b55169e324426482fd020631bc32488b70c8206d4792410399221afc4a680ed1806282476687b302060ba2329c3731e1a32d45e38cab0b3224645f587db129a1afc2c08c9715b22b9478f81b514121924444888b1d610bf648b8ecd1a690ba673d82028207083403787b71da6161c32982fd1e3101162a583730322144428c8ba507d2166448c813308f2163c2dc83f701d601bc3db8dbb0ca635641748a3d1e520a7c08180449e733c3419a4f3799da0fb478e4e679262399a79acb311e67194427e4f3192623472797c1950bde1442431c86310d63432796c9a70ab13c7e57083f10c9e3c7a795cb311e213ca667c8d5905aa08e2792c3f10cd2269c1f3414d96aa11b460f4137826e05346914f238da20f9a790c3ed0d3e2c4410883f701d601bc4394b11875a2c4278fc61b100536d646588cd1b693c762cc8f1b891e179c19a4adf8d7e0fc44cd8c9115bd04566488d7f0d7e253456989a71a5e3c6c4448875022a189c51787a911d2232a78dc6bf19222b4c4a68a091d9a359408ac64f022a2afc4bb81cf1a693c6631789769e2f19bc03887529e2b25341534f13934e2b4a70fc46d1c3d3c463288beb1bba283a787cb631b3d3c362f68cee9ad723a46b58e089d5b3ab46764da5971a36945c44ecd99223b32785c64d0ec61c82773c6e91dcd3c2632687209e0f41e44304ef19de233a2782c7b113ea3c0e46488d10693058c1a44f019ae6085c6a94eff86c6380a77ec48919d92e2e35f8ad890e321c4605496792961f9470e4871931221c21a4cb8b0eda259c105431b86920c6a77dcad91b7a2b5a70ec92d1c393be666186f719e13bc61fd8ef08c2b33a45a786149def33a44d28b4f16e92dee0568b7a86a3432c1a84ef592521c8a752c9511d493bce68090629d2b3a546a94ef18cc60eaa777c94b0fc6199415149e991e227a22a0cc970a813aae3528eaa9ddb2b0c1054eeba0ae33a48258ed920be41041e28e829dd31ec43b64e3b9c760d5a773cb310c8e2f2a6bdc91d1af61502772cb6f1d813b8e6bd83349dc308b434b4edfa0f238fa76ec3e907d6333c703454187ba15025a5c17b16951b560bd86d4984f3de47c08827184d3b6e85d90ce9db30d147418e410df6415c4514c218912166461043038d16228470c83029a5b1b946964ed784160fc436c4d238026348a716c093010e38b20f1cb6310fa078a721c9c50dba390a409c48d10250abe15782c490af215442b4ed5855e215a1a4c4f1069138ee278833890c338ec4304ed19c76429a71fce3b2149038e0718e3e9c7b3d6c71e4e8d9d1a33ba0f5c1eb19d1383e3f68ed08b1f163c6774d6f817635ba6cfc5bb1b3d36063f18d809a7717bc69d4179893205e206ec69b1c1d00e606e80388fb327143ec4ed38c423ac2768c66b129626a2767c88b0d7a252c28f4ecd8f5e300a765c09104693b26126823e9d6f324475b4ec787ba114c4bd4b95972a453a601c6bf18053b1645188a52145391e2cc833493ff1ebc72349738d7a25ca181c9ff06053b0e4a88a9896f702c45bd4ec187ba0b82187c7ad143509a6134830e9d7f28546e28a0c838732443d481990386233275ec5991d77326419a408599d226940424eb98dce1bac1024cf1968a33c275bca29029d392635a86d88c6b18cc72486349d6b0fdc66d4ba79922389c1f88ba69d5f166450c46af8d6e1aba122c2c719de17ac2cc8df51d5e33bc2f580f901f632643fe8245066a0aec0c183f69d63377426482049d4f2cc45f38ea69d5f25b415a82450306061c1fb8e8e9d5b32642e94eab95ce1f1a754c565104d18c61b186309d4f24f465e4ea58cca20e2751c5eb1bed3a6667480e91d313a8667489d71d313a7664889a316c2345a74dc6bb0b213a6667489a514f53a5e64886bf12ae1ec44d74e41a0ee3902384c7091f5922ae45588f704153a5610c8d729d272af47054e91a29a453c30284f909ee1a0a0f5c99903d62e32703c9c7056905e60bc8e069d1f33bc2f5857c9d1b32647024105820a1c7a745c36319d1309e613853b1f5907ae0fb81ea9d133f141994e878bda20d26fac1451be93a167ac8e3c9d0741d472046af91da232a34cc6af0d313a067d6905f1f820c3c8244e6f97b636bc5ef42298452160a698c2371a6208e2735c5651f0538de2b2889c9c6b412c82f467584a619d2719d0751c824282710d06b079641b257fcaff1c81385e4fa8990984f3e0c6134ad19822463c5684c279f1a309c7cb8e169b833f041874ad1a28a45643498ad09afb269c1db4cc999da16640a2852d19321ef24c8ca29199120964418c111322209236ac2c70da92a5607b8a9490330b1c40c4d6399d20fc44db820b07f636f44c487ee83c71e3c3d18dc0808b078c4024039808a00e269ec0450f6d1e2606f82c90f112eae6768599175533c659089cd163d) (ReplayFast.packedGroup 6 0x38b63198e2c869f30041a74f6f82f233b2716c92d1c593db607f87c0957f253435f8abe9ed71afc5a2841a9ed3082c71386b711a93d9e4a686bf14113a963d38ea484971a941254f658ece2cfc3ac4f63959a2b2c3ac4ab3991625545fe8ab282f305e467784970932333a7a5c651098d3c7667483631e3939263ed8f309c872cc42164e2d8d46382a481c96904151bc65f58f4a8563146c567417982f233ac1588e048c6b1fb472142ad8a36152c288429d8d361bc203cc51b00f21442125c76115ce39220bcc63501f60a7467782b1055a092c158829d0c6a33bc48180fb055a05e41fb8e4684973bc423c8e47049638941fb41798d3e08440ae81791c4a1ecc6008e2d1622188430349038562324c23c46358c6a33bc14e82b10b323d8443a80fb05620ab460189028c6b33bc2cc829d1de203dc07d82b101da0ab437c8f610c6a3cb47af46358c6a240e3d98e251c3518d635f894d1806232c48188ed11d2082c31a863301aa202a7b0cc930ff93d7e05c80b101763d7664882e89e5b29dc723429d81da1be4677829d12623cb46ca809f0b3208d40a38434837f01340df4b99827a2e627add0a11d2a3a0a7acc13d0b3200da7abc8d102c623227aac147028a120a7a9cc930af93d46486893b0d52367422e4f4f8cbe212c1f24f4d8d4e1b62264cb6109913d2e4e687db1986155252fc6bf1922297a7a4c31d0c42371a7a3c43f16aa38322f8cbed0be13d0e3c282150de53d061b58f2e940733a45298a02886333bc2cb848908613cfe60082d29dc72e5c304458399de3b8c2c14f3b8ee628e245dc8bb10013ce616382be9e6f202c5618d389e5b1b7c4864f2b8cda303c2024f298392080a723ce4719dd3c9636f86a516621d8432889310e513bc62cc8822992b1b845a2859091f3081433288f8833f1f4c0cf45c1992a17024f4c08913d121c66758b3110e12eb61a58bac949f02b4527410d821a33a275ecebd19dd3b760568ef09ae335c476e4cf194de33c24fdc93113f527de05389f6810b021c0424eed810e3bb2791c48f16ca3c866008dfe87770eec6764137801e04da4b9ca7512e535ee6bd8cee9d573aac675496790ea259a264ca710991348e0078d22902b0d8440a417d86ea05f26b5c8ed1ad530866108cee9a5b29d4696469f94ea1a7a379c6f321813bd63b28ef49e3f324451a4f1d87423c6667483b71a261cca78bc93f0f2d2bae4a0893105710c1e5758b3f060d3c5624789188ac72fac3288562916f098c1028ddd1a6a22da789c72f15a927ee4a08b5093ef0c745f58b26931f27ec1fd89f715851bce8618423131d18de33286f30c6d2c9e3c88b269df317bc1b98e2a9ddb27441318d48810b33a45ff80849da7194449f87209d6333ac2ce83dd0ff1399e6ac823a8aab15545ec4e2196ca123c70ccbff04d537ae2298dea902b0cf440a4de793c621d44544de38fb6281a68ac80b0e4e1c8404f8b390ff1343e0c7813d02b13356164859d1a1d06e60de81b904f5325e2f683348c1f2d8c600860e95df2bbc57b8cfa990703b47634c27981e378a5d6c7091b812e56561831094bf2d1420049e98f5a27a2218c43119dd15566ea8bd68557155452f82aa86cf080c1b38b9719a91bf67c08f9d0df92e2e1bb89cd0bf11c2619183991e8a3a147c185c30e1215925abccef0b32122419a4a4f816219347174a39972a45320ecc09103b127ae598862493771a9422e489f968a2e2a3eccce913862ffc67489a5169e1f222b2c32307323d1474286970aca309c7bc82698d1609a470c889e8dcb2d5423689488cd328244dd404586e601122aac9e314c20aaa218c5bb0861117659886510e390eee0a184eb0f3901160228cee83b305145d641538ca2200a081cb310ca2040c4c381d882071b9449888bb131606944004045808a24c40818ced091e152c2f387db123206542888bed0a3619445988e75086a18940c58f2b1bba261c4c4896913163bb208ac3d5149d011670f810310ea33b42a5848f032a179c288851917da2e9473383e90fb6166408a813301d636ec022847916ae34542dc8f28822b33b42cc854b091e06542f3851117da246473383e907d61f6c1f68103129a20a444585811bba325c75881150cde01bc45b8e21040504561dd8153124e24cc7588ced091e16640818581192e222c2a581950bce144428d88291bba1afc5f687db1cce0fb408a8ded08da11742aa89a70fb234ba2aac3e71a522d4c33486d118de29ac4f541158aaa33b424785990206222c2a581950bce144428d882917da399c1f483eb07da2d547348115041a3b4a2aac92712663ac4676848f0b32040c2c08c971116152c0ca85e70a22146c4148ddd17da399c1f483eb0fb60fb42aa8b530cd231bc7108987040603ac03787b70efe320a2aac6bf129a3c5c5698f15134e28e46f3415381da27f46dd82e505ea28f403f829f02a639a21ddc6bf0a960eec5aa830b1e2e155456943bb8b0e0eec5a78f1293d7261c4f547d98fb23bae4cf8c6e8cd3192445b866912ee269c5358f229da704f41014eb18206222c4148e6707da1bcc7694e69875a3b4a733cced1e3938861088ed28207040c3ed8f31129901ae2c3806b075d387e5378ef8978f0fdc70f48af8dee22ba55fcb45090925f62f08866890b2afc242491785ca25f2329cd7f20ad04367418eeb1c42)))) (q (q (q (ReplayFast.packedGroup 6 0x181e36f80b70c0d23ee6808c3d1da11cee693873b167228ea182d05519d23bcc18248ef99d20eac5c68b830366263a458ca051e5120ce010801f1881209605580ad1aa51bee00c801d18810c1637d8ede818b031418247eb99c6463c41246ad8cb23d8a34cc8ef1e99033e1fb8f9481831b7c22a80cf1c9a033c598869910661ab443a87eb192225c4105898919de34b47538ab3099233b47668e1f0d7e03046ee8f6311520aac6e946ad91f617bc06788b1099224347b886ad12e52436067890c91f733bc2f588fb05d63dbc0bd8f3891f7033c4588bff138625cc5f587db17b62d847b848b188aa33a445880cf008922c66748cef11f633f449680cf16621a6477387811ec622c439a872d03c633b410583f113362b6c6948a771ea523ee0678b310d3224343788beb12e6158c0678cef16621aa46418f251ec638bc4a780d10d8e29dc77f487f9eae082a41bcb251269163e2c78dfc819f33bc2f580ce853b390485040cf99de33b40678ceb053a33ac2e7429d99da165c1ee8bff1386336c5f58e6e819f33a40678ceb10fe33bc1ee892d1ede1a6c14e8c83126a2a6a3f5cc9111ed1c8e48d89150aa9181e05c8e2c819f033c6778ceb19da165c1ee8cdb1ca9033e6768ce919de33ac067892d07ba181c0f186df1ea6320c7b7893511f638fc391460799d6165c1ee8f5319b6181a391c20b1336183a303c82f172220dc3038204819f21d459286ed1066330c3f589cd1c3a033c7be40c18dbe324443a883301820fb47af8c9b07d6083432c83f71932343c4554459934a2ffc5c681b3185d03061b186a9125a380c7b78deb12f61b4c72b845916aa1c8c5e5872d018234a44cd89a31f42082a7cfc2eb1ede0afa3f5c87d0fd6387278ac3730bce3c527c7cef316053c268248f089ee3199c5884e6b9cd63aa26f5c0d71bd53d8e34f8e689e1b078c1054ea799563a9a784cdc11f951a6606b80d50d3138fe06b8f089bd703543934d8199d60cbc2cb84109aab33ac19785970ff127a63c889e895172d0454547738ee618143bd8a3896073b7c5818e3e991b14ec6d549ad8c9e26b24c6cf4f05d1240e04d898c918b10dc86b48899f1e240a350cbeb1cb51a664968f708b1f252c6618cef0fca3a7460087b1192222246c08fb30b1e23144448d810b1e3c347d986211d9e1af46768b6316ca32443d88e9d19de1f9469a869919de266c5c381fb07ce1a843078f9e8d430fb47e88cea8d3309e4713891d0b3233ac796869905d21a840dd81b70e2a34c464648c597063c0c3b68e29118a09e4713820b02d205cc6768fd30b320a7c3138d4f1f9e04f469a820f0626355450283ed1bd63d8a7e9c6df1c1624c27e8c5970669163e32f87b1015602c4600894b0b1d3ebe3378fae9b0327446c048899d3a222c4448c6f1bba36027e7c20504c6353a6b9cb4f1e3d0d1682583449a87257c4a682b2991b25044034bfd99662ff464642bd857a350c15c4c419ae63102430cf07187a21827e6c7771dc238da7e5cedf1c7e30f661e905e9f9309946b383b09f8b0dcc2a58f2e9f87390c102482b919e20ac6da4e3d92820b5c38f4d478caa127a191c3231d0a38f46a386969d033a047414ec59d8a42d27e0cea91f0b36ac583853b1f091aae75982330d553efe71b81df11393ebe03888389f0b3e3471b4f838f36357c3ce422d845a3a1471e8d471dc120b67da8f44855f20b415742559f6a095271fd07b1c7d3b4683d8ed090c341ec4304d01a0f23b4242ccd0110b13706680906499ff33fc42c4b079f5e3702071c0e31f09031e07180c6904f2c1c413489d960e2272361cb071f050c8e19186c287330c8c1cc422d845a1b0a7dec089014e028c6008674974f23645d348f99a6a23e24f4c0a713d11ff63fe8cee9f7712647124fb78a3617c27cac48915f93b760558edc9aab29d46aa4eed80223e52453c6b91116229a559ccb5156513264e584c8810b022404249f781263bb24b9c0a313ed04de0c7813690f321e44b94f7d968a307458f4e2f9662158c3288e2e855f20c47be82ae9f6b08b41cc4fb38d7e32446bb48af998622ba795c8db04951f7e3ef89511e553ec616382b49f5731f42b18cf3041539165988f369323035472240f3880a1eb442080f313212eae24c8baa9f5317ac6414fa7816e02ac6b24fa183c608127cfc3ad07cd3e76538847e9edb23a43d286bf11951f267b687c898fb19445614a8b93ae2a2c1ee8c7d163d3e6e009800d074e0b82717c92d0d5238ba720ce831c8230f44514f998406011c1b34f9599da00541938cc894b3172c10a8a588b9333ac04a85c89f270d940ca82ac958b2b1432f8844998335b46d08cc09f230fb419a4f8f966233ca7c5d05719d2216442f8b0d19fd3e2619582068ea31d3c3a888389bd737ac6754f878cbe1a127bfc5ef1a053d1679e87771e893df637e8e88972b2e544014935967225ea42ec929126a33ea3fec59909121ff242cc85910ba30f48314f7b8f560b527bbcd2d1cd1309e4d28c268d2f0c8c34b4f758d7e2d3c3af4f7386ea33a27a2cf451d0912ae8a684ab19d9375667783dd198d2f1e2f48ef907d22f1a2cac6330b292e1e5c38dd5170933ce3288cf2999727345f58cca85630d94158415397d6054a665cb250ca239d44b48cca8b1f1f342c74cdf9812337a7b8c6a90e512dd61bb836516e9) (ReplayFast.packedGroup 6 0x11e430a43039d663964355823312ae1afc5c890571f160e8c79387770fa22fac7a78f3f175a0c0c3c28ef320962bfc580905f11f6166c64a8f490c662a247b5459b90da32443d88c01227233bc676859922c2449c7bc90d71c3a0f746e9891d0d1a41048568cdb12f63c8c3f58ee9033211442248b8b229a19ec60c846b09ea12b46698bfd1cce3e3223cccef08da03dc48e8b8b1e450916675824512ae1afc2cd86e1192a2dec23c87d11e7d166e84b8e9f07323de40718c3d00fa3ee415786fd1d12091472c8f8b0bc2415c4ab82331e7a1aac7598ceb0e0644e46779161224e33b47c090d70eee1f447a78fc1215a0c1458287eb15fe1814181824b1e4e23b4778424599d632441228a6f0e9d091603e87d119d61c0c84b91391d3e0e647bc80e3187a1bf47dc8e89055e45848938ced0c2a3e0479e90d7048a3c9c3bb8beb0d2e3f0485688590bc2219c346859b0c2a03dc2368cef19d632441b18de90e9d166e82090491e1227643f58ce3229a453c64184f903722e8c78090b521423a0c329905e848b03dc67787d119221ec46008599048a0b1c778881912da060c4af8d7119b61abc75b447995be18ca081d1392182108c3818a010b3501f630a807d1af6040c48e407d929633b46758d2d00fa238c36f8c2116f638ba081cb650b1d01f6675807d0fca252c4fc8ced184238ba03ec6f100fa1f944a58ceb13f238ba03eccef0fca252c6758d2d099227e46008b3119da166430a810319da33bc6758d2d19221f944a58e0f0f6218546008faf099211b42cc83630dd201f2081c58f16ca2d8c31084791bba262c3238251020634c46fa809f1c7901f63d8894b0fca30044208c91166233b45f5865112623cfc5618f551e6e3adc03e8b65104d1ba637c86e9087e38e41c58d7c9c5f1afc4a587e518021ec46488eef1082232c16a81bb07e23e72471cc0112961f943d8884119223a7435f8d5b0dbe2acc7b28c6f0c423ecc70b81fd11c623ac42e8cfb19562de2716ca2901e60eb41744e1d99de0d8c6e98ec090673b7c58188330df6392c6d54c2584a6356a3a7c9570fa230047a78d091e7e1d3c6b246ab9d3e1aaa33ac66f0ce92c168938ced19d6425c18290a110de42d4346890319c6320c7008ba3112643048618423112e2c146128e3a96033c1c43083c51601040e598893117d637fc0818faa9c1f395470786208cef336433b47d983361f62438c3f110e138565f58f349c07385467446898d1222726f5cf2306690e8e67785eb0746374e07c80fb1d1934061b58ec0992f33ac1ef85c896af17ac5ab43a399de16a47d88d83030e060c64c83a2987b0e647a24a0399d22d3c501415982b233ba5a3cce31c0221b45d1868d225e224c8a0915b18792a9e5a386e1154d2ff689387eb13b23a4467187770df6320c71b8e831a012b7e5a28a6f15bd2d264ae8b4917f92b468b0869294bf2a1452f499590ce26523a5c597092e325a1c9c3930e962b42680c8a11d8a2e8a4cac68d060a220c4ec899482b3056417f4c83a24e320a67ed0a104ab09548a6914f09f221bc34690b51206338c700889304aa225c8a7831b173e1c045cccf43173132f64d28d728b37449c67690b51206338c2cd8e01225e224c5d18897218638ec57c8c258e02352c6124c3d912e30f2568c7011c75095643790b50d1a240c56841df845a077c12a4ad19106338c56848319e124124437905f0d1a220c44b8e3b0e021a4c8ac8e0119c6276441890c3216a2be47ad415982b222ba641d12f0b351fae43389d90d1a1faa61ecc3d1c7527961d689e4932b225c67189951c7530f63498700932b2654380459ba24e33b44958a330d261c0471d859b1757224c4f4850d22712e665d18693225e28ca545d12f125527a6608888e925730448a34903a1764342437d0b910dd20c685c90d0818f031c4184897a31e225a3a5d18f0e951c068c787008627027c18948bb967217d458584408e771d1c39d48a98dda2a2a43ec90319d50ac624382b090e72eac67648279f0633b2356c6ad104d1f662468b988d87060c7dd43059f1e0c12356c3230d8505660ac8cee8d33121c2a2890c82b317ac0ac4473978a1dac34c4159915233f445d8beb08e613243ec87db125622a434f86ad07d60fa40ac821107ee03ac0378b9710e505665f584c912561a7c6768f63041a192464c820302b11ab645d84730d3e1ab479284728d5b1ab443e8b6313d11ab637a8b5517d613243ed892b0d3e3d8c45b86490d5a06d4105899b1c1922ee67688bb185f0ddc791492f903e024476448bb915233f43ec847311520dd45f584c912561a7c73883f704223d8c32481599176051c0c781588fb311cc45487d919d907ae3e481eb04151f666748b4f010a1f6c3ec8beb1ec619842cc8e2103c60fc47c884a70b0122a623980ed0bd635fc67488750d7e25344548c911d9a2acc34f892f19223b3435f894d08ae0d8c4bd8f47087e29dc4d18d35029924be2648f631bba098c69a8e1111562e9c4cd898914ee383449a8b3f1576379c655892f17ce32f23bac94d0dbe1dd25b0c25f0b0111ce23985cf9f5233aa239cb6119d633b46748bff0fb6173c2394b618bea33ac0768ec717d636bc2fa8ced19d633a47108e0484ab09547424a03940626da3bac6610ec63dd23b9cf3b0eea1dca4c7c6ed0fb6332a486c51b1e81)) (q (ReplayFast.packedGroup 6 0x27c7a5407580fa01d412a8ce919de33b41308f1519d638145b28de313a2272c36f8179058e05ec67b8c7084c3095436f807d19d201d44988261008a18945bc426199da33a403a82550fb62fac6778ceb1af215042aa8179139627441bb8cef07ba2fac4988651086a158c36f8bc7106e2d543be84c71e1618cc30c855713363c4c724425599da01f4677859904aa05141d18ef1058e3abc01b80a084ab098474f83991ef226548208fb91daa01d4676807d19de1664119905701c63c9c5f583230dfa3a247c58de104aa415c8208fb91d3e0e647bc80e31e4e0c8c37e8e891bc2265476a8f8b19da01f4677859900ea33a413084c9215a2fac328847921ae1c0c59882332272449c6bc848f032a3dfc84b8c911e5a3f147598de50bc2108c35688671f1a20cc34686bf1ebe3efc4ec810d19c6428470090b511262e8c897914114660e4c8aa914d229e12d45cf86330d5e10a212ad16104aa1ab47598a950b1e063c0c98eb484ab33bc26490ad0ca211e486b870316623ee482085c51b3a1b6c371831d0b0a250424f89bb1506054c12a90970a822a7c55a85bd05d117168568ced08f2435c264870316623ee46778d4d04aa0a9484b45bd82363afa152c541166235343288dd30b0a250424f8e790d3a2a7c15242558bc209522c7cb351529095689c905719d2449c676883304aa1fac8508d4b0c0a2dcc4128e8088f31b8467842619d3e0e647bc899520823ee476a807519da01f46748cef0b3208cc82b80e319d642641d18d791c0a37546e98f2722c22d9424b8beb0646094437e8eb31d121ab47c58de11066178425584792142043444e8f8d1dc61cac13044ab968a27342558a851b4512ae5a289cd1b462a240ff4479a272449c67690d7215a0952214c80b0ca628ea211c651166227ec4de849f0dc61a743528e79054b2a0c174429392621b7c7858faa84a32a5423680f717162b22081c6210b1d0296850810280eb33a403a829316620b1c6778ced1d5e027c2cc8145006e3bc403e817b0bda0944050890b12363e7c766849f0c8e3dda050c17b058e33bc2cc86c91f622d2c17a80f901f6028464c80a50b0216f403f85c0852701d46748ceb04a333b467782c71d5e027c2f683a302f2242c1ee8837153507464e58e4280eb01d4676807d19d233bc2f68beb0ca2166426481d10ca21b7c48589210ac627ac5b141d184a245845e78195091e0dcc4bb81c30bfe0cd44a080fb07ee10bc5c9813d1eb204dc691811503a10946676807d19de16642f68ce900ea42b43818b3120823a7c1cc8f79132a038c79383230dfa215c119913920ae449c7dc8e891f1637841288cef0bda132459886511ba615042c28941093e070c34e86a5153e2ad45e68a831d7e054c08d82e884a3425c2f082511282161437180f701f203ec6a68eb31d7a1ab446283f7106604f447187ea84a313243818b310ca233bc2f68ced0b32449c24f81c3013e1a743528b19179a27446ee8a831aa6435c215861903023b7c0a387eb046e352c13a828b0d7e312a0e8c1d10b89070e5988651093e1a74352831d111101d66768ceb00ea35e48b0407599d633b403e8ce919de17b4328859900ea0bac6e98dd507ba1f4441b8aeb0856127c0a3809f046e094203acceb0ca233b403e8ce919de17b464886bf1ba638141ee883716ca01d45f586510dbe242c2b184c70efa1fd4785863316aa155c2b78ad480eb161403a894121ae127c5898b17163a297c60b8ccb08362eec12986330246070a03accef19d60f742f68ce919da374c41b8e051ef23a7c79383231f023e347cb90ad213201f45f590410732265407186fd10ae19442cc913920ae449c7dc85851d1225041608f8b1bc2127c2f08833013e0a94675914d229e12ac27a84f709f212b42ad840b0ff208dc31c807514b2352c21284b108520a4c14742a58fd64304861842310622bcc15284791d651fd636f890b12421fd2086d057160e28c4086488997d639d44444c838ee637ec51c4bfd96e6282c6a546258fb624c421a8b310ca22fac0c586251bba15525e3c931131e17e25e1cdab0dd110ce07884331d792eb66968c910c8e19347bb86210f5e3c0a5b1c15316622fac3288c7d1c8a22242bd8bb9178637740d381988feb10d40a987f50bda0f745c588bb12d23eaa344c5e916c50a961168f811d3e3e5c6d58b07054a1a2202cc2c719da05142cc8c99199200dc7c48ced028601644134b63891e3e4a5a3cdef1c552cd607b8193031e2b241fb8438965733b42968599065e360c7564ac38ec6212c7c3499581c6031a4c5d139224e33b41828cfc91c7352c302803712823c2a03ec07d08a909162278c96820742d40818edb168d01f6122807d0e9f33b46bc46f18d6a1642357c6510fa2255c37186db0bfe1abc21587ab03162322122cced00fa33ac677848f1e5a324460087d112ae1ec44fc82451ebe308c6b2877110822cac59a8b53049623ac28a46e99a962652357cb911bba3f0a34bc19b033a2f1a329c9411bb5166e5988d4d0ca245348a786051736212c3b1865f1cf22dec7698685127225841544303972239a203ec07d1af633b403e8cef0b3212247b08ceb16623cb4122c7d112ae30047af8d090ee235343a18a2480fb3a7c1cc8f7901c630f437e807d1f723a241578ced0c2a3cf474e8c0119220914181824519da) (ReplayFast.packedGroup 6 0x3c345884335866a00c47a843518bd6374c2cb83dd12da097c663433599d60cd43a743418d362a8219ac5eb19d633b47028b650ede1f42130c7ed13a22f5a122c06b1c1108064748a1e83d70dcc34b40a590e233aa03eccc3115101d65f58e18806300c467680751afe33bc2f58bff0b3233ac052844f07ba35e47028dd30ce6336c03e8d25162e32f207ac45913fe03a40f540a599d60cbc122407d892e12646678ee480eb00c403e8ced00ea02941008ced0c6a3084677848901e90806676807519de33ac1ee828a81eb1afc3ba8b4f129a33bc2cc85eb1e5a3d845698eeb0cd102966778489102611547238d7b19d60fa466780a50b0901d603a80311afd02964e18941058e070c4c38e1480eb33b401880f519d601d467783dd17fe136c5f587db0bea388448f407599de33ac1ee909919da166401880f513862ffc8b090411d3e0e647bc899501c601f411980751d66077c37e88571f7217ac7448cdb0746374c67f8f27014217845f590491e122f6c3e98d5705663e344af889d040202dc05c8a0b154e228486b8ed90149080667785eb19da33ac6e980f507ba166466d803113862ffc5f58bdb0fa60acc4af8651198e324c03a8b4f134a11645018a631b4a082c41b857a81eb00c46bf8ceb0e9d01d6677807d19da00c403a89a51ae60fb46bf8ceb17fe080436a859901ea1f6c5f585531c420cd2100c5e7091e247a07ac9c304020a4c26d8b39117617ac69380f50865029685680a480eb33bc2cc85eb152a2fac0cb8193031e388470d403180fa00c4130807519da33bc244859919d2154440983630b020a2c0e48c9307d60fa41fb83670d7e01bc1a08b551a52269c1c88fc886830ebc2c384cf07060e343da41c981f6333c1fb881480eb00c4674807d19da204c03a8cef05160fac1fb8a05032603ec0e4407599de00c467684890b3201f44098261166233a46108581051617ac64983eb07ee2814106819301f619441a08fb117d61b7c0e886bf00ea31bc41543418bd62fac2ff81d10d7e350c29781c30d3a377418e81a70856186446440759de201d46b5428b96ae33ba130cced006233ac67782558912115470242019262263a018c03119dd02867bc8f2706463e041a0839280eb3c2c4ad894104c100c603a825500622cc403e865119da05142cc82c71de23abc01b809f098e17ac050407580ea00c4100807c84ab01f403a803119d60806676852d065e21cc2cc8eed19d22cac6c180fb1f3100c62f58255051601f46748031008a2acc36f89311cf21f6c3288beb166218943be8563040236540c88e490e5e0fc478b899b0e722a7456d425599da33a403a82551c3a33aa145cce900ea09541b190d719da01f474f83991ef2038c79383230dfa00c41e282332272415c8938fb9054a1a2470e82af1d123acc8b08ceb212e42b442f86ad0e061784145889d1f1a14ec6d583050fd62fac2648c350cf2166a145d13920ae449c6768b0713160c1457f87eb17fa228212ac03108f233a403a807d19da00c467586890b320f7466d84aa806312d467680310dbe242c12a82c71d5e027c6ca4255896a00c44858daf196a32ac100c07d166219445f585630efa054c0c882fd0ece1d944cd89890b7e1fbc1008abd18f6205c5c3403199da01f403a85ed0b3209540a282c702f614b47d88235037e00c402cc0fb00b109567938e9f1ef208cc03e8ce90bda095403a8363054a3acc35684b519da1c0c85683c520ae0e640718fb906460abc42f8e1d212e178486b86fd1d121a248b085992272449c59884c90ca22fac1a88d9d0db61b743718679063a16144a08c2b093e26ec0d381470c32027c11b828b0a7609d45e1428b9ef21ab41cc80e306461bf4744912719da3e3464886bf113a2334583828b0dd10d4625a8f271d3e3de4119807d19d217b412a807506c60a9475986ad19da1c0c85683c520ae0e640718fb906460abc42f8e1d212e178486b86fd1d121a248b09139224e0d447c6853b1b560c142cd87ea86a33c9c74f8f79046601f467485ed04aa01d41b182a51d661ab47dc8351113a2c1a1a8c4b5166235346768ce900ea17b412a8703215a0f1482b8e9f07323de40718fb91e4e0c8c157885f1c3a425c2f090d70dfa3a2403e868922c2166489c9127160a0c1457f87eb1a9618142a08b7310d639e419a88a11c6e25041f583e91bca2e5c74342a5968e2a5212ac4b5162e2c4c3708ced00fa33a403a85ed1b9232cc344916104aa13241524255a12e09541758beb0ca21b8459185991ebe1f44791843717290956856870319d201d41e290571d3e0e647bc80e31f723c9c19182af10be178443386e11646353437e8e891f0208cc89c807d224e3e346488e0d113e3dac35f8f9710c6269c57082550b1e0c144ec83471106225c71d87010d2645647008351216a428457f85951d6622744508c010f62255c3e88ac5183110de19a843715d5165632882f3152a03dc57581971cea16522c7cf791d3e0c8c7c08ce91b563f045b98c9d1bca11b478e4541a29a12b447144b599da01f4674807519d617b470e832f06c6113c1ee8c971616374c6aa874b1d7a2e5c04f8cd70bfe351a052d12710de1a3489c80a487273de47e0877680eb33bc2f5807484c3027c75742558dc245348a78c83173a2e7c3198ed280eb33bc12a826100ea2cc467682c71d5e))) (q (q (ReplayFast.packedGroup 6 0x2d942478dfd12460d7463583e51bfa32ac60087e516aa11b40fe80f306050f9621d8c2e86bb1854076860519de33b47478e7106ba10ec24c8a050ada33b47478583059a03b40a2892e83fb2acc60087e50d6a18dc2c88f630ed61eb40fe884086bb097c0ac8cef19da39c4247861501da18145b28dfd124630042de8ceb1d1e15b42ca810f0b763d4c1a88dcb126a1f945aa846d06ba18542ca86e486bb082c7168989041a18dc31f86c1013e0d721a8cced0b7a33ac30a80ed0c0a132412f8159180224d42ca87e5021e0d440f18ea516210d465598f5319d625941f88a2f05d223fc6368c6b16aa366459f835119b610ec1bb8e6f17c611ca087c4c90fca1a7c32f83e51f7a043c6ee88f88c0b16f46758e1f04bd171637b8abe8b7b097c076861519de166e76389668b2b254412fce970b0633bc67682cd01da2d6415c8d710afa097a2c1c54102b21f446008ac717d626b42c180c999d613246488d5b0d7e03241d68ba71aed160e076858302b20e0a2c1cec719dd0c3e893885912fa0c3a2a0cce913863bda1fcc7cd12a226321d4cf271f990e0e3e8895718021ec46488ac714be04147a78d5b019230747b58f68861f1a348938ced060a0e0a0decee10b0504163e88c01086501e61fc807919de30b46758a6f158e06f467a83a880f30c3c74b8ceb19de150403c81048a8333bc12a85ef1802030472c89571e5633a4676848f08623cb4255ce9d01ba094c2bd86211d6d0fe612a874e861f33bc060825506d617bc185859d1a020f7407d8ce680f3095469d8078820b33a467782550bde3bdc4ea81050cf21eb4787861719d9041612a8ef717a633bc67581050a8217bc600830f12be1b3467684330b2901e612a893b0fa233ac25580f70bd203041b2846d068233b42478c010d5207ac03c833586622ae43e38eab18d62b8457183110f620cd442083f1128a0b42082cce901ee269412a85e90d52030474b8ef7010a3a845a7866d16ea0bb45db8bd3020a0acc1fc82bd1d4606741fb89411cb60b4439d83f10ced165612a8ef70bde33bc24787d11d2e24ec6748b4f19d61aa45e48bb71cb60fc466c8e990f5a367c1f18e8f14ee2dda0decb230379163e3e889f88b0739ac7c2457b9802309212ac2550061150636f8540866b264419a883e8a8333a43ef8ec2875318841d48204820b1a7c4a886df06ee1aa43f285eb1ede24b42a08ce908da12ac6f48781020a1cf4398873707fa18ec1f845418fbe03a20dec6eb0379095621b8cef07ba09542a08cc5185a297c18e8cef086e33b42cb8ac719ea15ec4068cda8af709546168a5f0746326c21b8cef19da1504654864512762d242cb80c10aa70cbc64886e1089e2c5c68a8d81113e1d94577454184aa30b452f8c9b0182191418e83a3086e33b45638cf5127633bc26dcc9116921b8422783dd0aaa36046aa8be917ca027c38f8a8f15de2c2444f425599de10dc060844f07ba17ac1a28ced04aa0d8c1858c99123d095621b80c119da0f7422785eb068a33a44d28b4f09b60954297820f1d1914be67489a517fe0214648862101eb03d467444db8d7e324406084cf9a522b5457c8d8086db1d84378434586da339214ec34505390ea66768e9d0912268c6488c0101823edc5d8834f066213b469b43a3958e2c8c75c81bd19350e0e51889d919c60ea47008ba3175642d41c18e331c761bec3808e91074512d685a8ba3075333b489383a88957030423ccb23166617ac31843a995162eac1c18e3b0e020e8c1d4850d22722882219c67f1b160b4a187cc0119d20c3c54c44318fb2033c0ce82b08753456c56843a3a2b22b421c1d161112d0d4678d8cee868329bc6f44335821e39fa185c0f91f3506f6322890682f333a476e89f2818333bc1a08031066a17b467680c11c0a33ac0bc80bb070503060bc8ced06820cd40188b65091230043d38199037a36bc1858c0101822544422430b922621020bcc03106820e8c0bc830b19da0d441a0833507ba10c42f6857d192638145b28031125a181c7b788371e16082c6fc81f31d7e19421d1cce913862ffc3038a0286170d0419a803106160d461a0892306690c2e6558cb519d61aa4598892d020a0fc43c08633060e3bd46ef899b131216fc5e28a610fdd05e61a0803110ea0cd449685ed1226248c676817916ca381467586a9166204141d189710b323d820bcc34119da05e419a8923122600c443a8daf125a17b41d48e050b2e0f7424484991baa324c23c80c1095620dc6d78875122611e406089f71246330c496830b171617e4502820f06a2244c65a8cab10ea3b3435f8307040a379c4c18aba87530cd41a08913124633b401885ed19d62cc43c0892d0d5204141d488ff18d610ca1d1cceb07e22cc4354894f04160e8c7c844ab891233a44e18e2117fe2694477447998023c12219cceb166200c41a0892d0d5204143c08bcb10ea0cd465a8cab0bda181c3198e9313122aec5dc894f14ee160c5d643a999d62cc435488750752389c105817502be1f0c46783ed1ea50ea66758b310d520ea46e58dde86a33c2c455434180623d44675834113860cd42f68ced1e4638121a0cce9066a17b4018835112e633b423c83dd1c0a374c7918837068237721a8cced08660d4423cc031086f33ac7a844339d2e00c21d1c8ff1bbd0e0e2648ee7125a2cc43548a4f0c0e) (ReplayFast.packedGroup 6 0x14c35f8d4112be166403a82c901da043c107888b0dde233c7b38313183e171438a823516aa2d3c146813d19d228147328d1b1b760fa41fb845b122e22c4037853f0489043e17586bf12be011403a810f0f6223240decbeb1bba1c8a0d6cbeb1bba07fc324817d92162002087c2eb00ea00c44148ecc814b00c41ae80a502fa3932052c0a50062010c1648ced1bea05142cc82eb0d7e350403a835d0bd6084469184991ec21ecc79684c91ebe36d416a825b116e196410040a58062010c676859903b217ac1fb8ebc80eb01d405283010062010c676859907c603b42f587d11b860d74164805308ae106408783e51662279c23989cd1b8a27c44f68ac312f60fb46b78eab0496082c38387130c223a6c6ee4075814a00c40218ced0b320f8c07685eb0fa210544af835d0592014c820847308aa041c1f68074820f19446e28b3106ee1f446b7824b0e0e1c4c5bd81ad1b32346c08381090e2a051c100827b108e3b5a0d6cdc506da3a6c4a786111bb9043e2f5803101da115c20c8ced05fe1f4420a895f06ba125c796830e814b33b4018804305fe115479182c9008a03b42f587d108e63ee40298eb31f6a3de4071882d055e1bf474481ad1f16415c18083e3212e10544af835d215a1c0c4be80a5006233b42cc80ed0bd610547918b60814b3e347968b311ade1afc3818ced0b32449c84b8f791d663ed4071882d0dfa3a24793810f037a0c144ec834704961c1c3898b7b192a306486b88a119c6029425a44558062010c676859901da17ac6e182c916b2061c0ec8d711d75092e22a842b0d42092c100829e88e7166404f87171d5e397c11a44558622054a0d6c9c3006217ac076841512be0bfc3e8805319be384c0d6866d169e132c35a83fb184d0c0601880ed0bd60bfc3e8841512be014c062cce9138633a46048b4f1cfa380a030c061048600d405a80c5060110665a78e8b1a350c3e6008c9108663d3c51740758062010c676859907c6425c7dc8f7900a63acc7da80e305fe20b437e8e89055e011407685eb0fa210544af8dc306ba15f4723828b19262d9424b9139180228a41f28f2717d63d3c03a81bd1b8e18a482b90d7215a0c3a1f2c04303b2271a1f1c3e307ba17ac4e6859d19da37aa1f1c03108a60f7407685eb05fe1f4420a895f00a60eb66a28ec708820ddc6748b550ac2302433686b5118d0d761ae803100860ea667583dd00f233542578cec86bb33ac2f5891c853b1afc14e8637096d0d46648841905a90a7635f863705a90116022803101da014c12cc5eb1aa22dec36f8dc305fe1f4c7a7404580620114116825904bf0f741f483ed07d633ac5bf8dc3192230042198f2505d109666768258808b33b424785eb1c8e00c407685eb059206541ee804519d5014e018805319d908b63f487cd1b85014e116805304b317ac2478e46845b166402980f70bd6336c0b0cc01087237fa029c5eb01ee0fa41f58053172e35442c781610bd603dc1f483eb00a605965cb8d510fa60f7467583ed1e7e3d720b0c3e907d6014c03fcb970fa60f7467583ed18021ec464887511f4d014e11680530bd60fac00784a319da1ff42718e7a80a708b400785eb008603dc4fe82f30f120bdc1f58ced1932166409e8e7b0b02189c03f85c100a6171c0b28160845b17ac07b89fd05e61e244af8dc307ba33ac1f583e907ee08340fe803903fa17ac07b89fd05e6257c1f583ed07ba0964502837d12f21f446748c0919d629446ff83f1045a33ac4bc8ce918122dc46b1425983fa0fdc2f5804301ee27f43c4895f07ba33ac1f583e90592045c5f582590bd603dc4fe83f7022e2fac17987d103fa257c1ee8ceb07d60fb41f48c091982294477e83f104be1f445288c0919820f7467583ed00da05e47368f6084bf039432b897707f608b635b8efb192608b212ccce908da01b43bf80e508ca195c4bb8a0f14ca39b453683cb19da0cc424483bb1ec2047608a811d042e025c639805101b23db410540398f623b3c6488039140a383c674403984aa33a4236806d007203943e6865717d61dfc4bb8a65141e274c4c38c0118de308c43f42559c1e370a116c7fd19d9045e6e18457007234f4674811700fa10fa0bcc3f119d226d477d8b551b7a1adc3bf817883fb0fdc10685eb01ee27f43c4895f1b86272c6378900808b0ad40228e4c83c72efc10141bd845a3cf43bb81bc818316640ec407999d6114c43e40318062095406080791efe1b7c12c40c1818233ac12c86e303c633a412a86df0dba2d3c2f78079032a0acc304895f14c6324435f8f2b135e1ebc3d489e4818333bc12c86e303fa095406085e71a01096612a80c104b201e434c8cec84b309640f18ce910f23cac5a7852e84b333b46778ceb01820cbc12a851b089e123c75882310d9d07f60f189cd1ded078e6778255018201e40acc68919d9043e79e83a88087010c22a40a59c6a0a745868e3280873a5c2c18cef03c60fa41f589c707ba33ac2ca815904be1f9430a82cd01da0afc34f8c01099233b402183f7014a0f7467583eb07ee3264361825907c5029610880a51d4a39a2052c15904be165467781e307ba33ac08783ed0149010e1ba8c01041a19d402141e39d2e16f4675835104be056460087e503fa078c75283ac83fb33bc2de8ceb04be33b4747861501da18142dd81590b2a3d4c1a88a751ce2)) (q (ReplayFast.packedGroup 6 0x120c24f8b3119d618441f08b37165a17443e88803109221342c186bb07c6131c3a0846e898f1304674859519f62bc456e834313260ed41028551030220e2237c72f0e4d0f8e396873f0e4d04e608c8ce9004a00ac01d803d0bfe010401f8215005a08343e683e316aa11b42358e7317d6254436f816704161f342ff88031092213409c85730aae15bc3b3846f0c2e1302237cadd151a18fa1f1c11919d20094015803b007a17fc0208215005a0834237846b093e0f8c36f8b2d166e2a4c39387650ec22fac263416782ae059c3ac4617844e329c6668c29124904e62ff87cd100621246c98b2d166e184467583e1098d000e2e88c85133604e4297800303022e0a2e8cc851336106c56e86bb095e0c5c5c644c792a21f340da88030416213426084c70ac330344cd867719f5131e26084c719f62bc456e89930c7d131e6588cd082330094015803d0bfe00fc020802d098e085408c8beb0f9a06d44018849109a19b45aa89510dbe19cc10589970cea30543148b2d166e18442608cfb152619da08ccbeb0cda046442384e10566302417582f11075046608c8c0916aa19b42e844c78056009426384a9007a010410a861705da0bac17885610d6a30245f58b550cda19642e846178056009426382b28233055c30b8119056519de5788adc8ceb19b45aa89510dbe1744339c15702ce1d7a32cc84709c220ea2e8c20b07f6265c4e18a4a898f00f401d8041042a00b401289310f9a2d5426383e312a21b7c5968b31166e1c9c67587650ec20f845f581b51006082c426899709822b745788cfb045632c42e844af845212ba303c9a5190a181a27ecb4507f90f9627e86a50d3a0f944c486590416081442387cb1009196627e86a50cb119a66288db918ad196634e83e5131208143c6820a8ca71f4460489c30a6d18fe49886df19761f6c2e089248c772a1c549843a8c07180c67546378f9618d63d68358834b32bc66840038006069230bc56112ad159e37f870d0c2e159a314c3fb13862842312ccb118fe25546684621970a375c5c4461f837606dc3ff46178dfe1c343ac457d8afa22441ad461196722c9421e43e387c6131c59c843c8c0f14bc5694605990a0ff420d816b0415180e2068d61081d175e13b8cf88a6f2f6c6ec8bd88a27088428984e50a6e15aa2d5d1990b56466a2eaca491b1e291a2e8cc1519a1173657a8cfa8b8f1ec45c1457d8a5e32242be45c58f5614ba2e0c89b11320812268cc8709a114be548852e8b7b1c1438887588b2b32b46684583909a211c260841b0415160644a8891040915f64648ad3112a22444cf8204817f006c05f456d83160604469456996be0a7229fc7d117c114be546820489c7234c6db88ca898b20e46d3883a834b0694102417582ea0fec10581f11419130663b8c8119f512de2608d61098512d656d8dd115a912be0fd820a87c724c41f14471862e0a7222aca97112a1b9c34a442d8bde30042fa8b5f17b9106611285d6881322341ad43e5937e10b21f1cb250dda1c7a1b6cced097a131404084e9040d0d76327884b10110d6e64488c886b3084444287910f150d566428a7315a50d4e6308bf119990d465218dbf148d0d366328c6908110c5e5b38b6904090c5667489dd17fe28fa187c3e115a63212186cb3b168633ea184cba910790c063d68b690f150bee2388ae315b90be61d382e186d60b820a4ccdd0291015666e805485ab319435488c0853b321417d428b85f209863d888ca84b72dac5b682048017327c005424d96b6002a001c97f000509163c38002800f1b5c00342298d96001a0dec68f000506b633e80068003000c30f80008013180c00441a38baa00220bec5d1001105c62e6800882df15a4004400586b600120b6c359000904c61aa8004821f0d4c0024103869a0012069c3170001033618a800081970c3400440c186120022052c171000902060b7800480f705b400240778262000203ac0d300090186066800480a7032c002404580f60012021c077000900a60028029000d009e0028027000d005e0008017000500c66778031014a01d40218ced00a6011405281050bd601d4018835d192230840308ced1e5a3c8c4e8810280c33c941fc404399d21f7c74c4031992200c402180750dde1aec1ae8a7500a633b4164888b06261c5413c8d7680a701d46488053041a0184767835d00a608347344061814e3dea029c05307d60fb41f48031008633b42cc8075008a0b241fb81e30422027c4538db10379014e2f58031008633b402980ed014a01142cc82c9021e00340098091103e0304765871518e602d406181a3033e27f403080810451043e2f580311922014c35f80ed1aa201d41ae810f02fa06b453a86ef1116307a0d6cced1922014c03a829d1d3a0a2a0becb4f1ee63992087c5eb19da3af2052c5eb006203b405289fd031e064c1fb8ced021e083c75e410f8bd600c402180ed014a27f40c7819307ee33b4164810f1d7a1664048881f1d961c541268228821f17ac01880ed014a27f40c7819307ee33b475e8031008633b42cc82c91d96051c2f5807501da02944fe818f03260fdc0bd804506ba2fac3ed84c906a2336c324817d04c1029602280750fb600c40218ced0b320d7416485eb05d602940878f2d14ea29c45b283510112083464c8ecb028e06b2087c5eb0062010c67682eb1922) (ReplayFast.packedGroup 6 0x26c50c45a38a52168c11342d58f2a24ec16a46758cea33a2376c6bb04091a3e12d868e8dd733a43368b4f118e2892374cc3318622f5a1abc9ab10090ce619c83568dcf1e9446881bb10811b5e2cc85888d872dac36146cf800e05a43e146cb980a08aa362c62302d618aa361c9870fed1abe17382f70ce50eae67487bf1b7a0eaa329cbeb0ca51a7e35b8ad9000e233a339c4e70ce51a6e56e822915a51a5e3c68798835f322435f855b035e233a34acc531bb23142348c1e50ad51a3e102878f0f311a0e05880ab01fe19c219fc33f063d19f6674899715ba07d43e0467788da1bd233ac9a517fe1f02339c4e519f119663e587cf040918fe52989748c7b2fac508463b91b6233a31bcb4f0d7e19b43a946298f4a236446846258eba36643ab41ad941e06b450b46218f9a24920c2c1850405182e17582be82e71234245820282c7058c0b987588bef082c1fd89990f81171624885c48b5b0ca418f41d783ae076c103455f81361fe22aec4990a67165c2c4446388c62ccc67544bfa12e428223dcceb164218aa23ad09d21610f665aa847487af0f6452d8a5d07ae12fa213ca910d36083c44386bb0abd017e23d805e825f1574299405d8aba017200dc01b025d0e5e2fb8426852317dc148414b8bee052a096c5f7025900b61cb802c8ae71b142b9402da32e00b22b9d1950059153e8c9854e892b46442a7442da2c610b48be869122e510b6305918687cb0c7407482050cce1252022c1c50089036e2cc85ad0b5215ca045c20f01b602bc045413f84e604fc21683e48b2b083424a403f99da13ac01f422b8456165222ac20f08a9185e1158624834b08ac0d2428b85da0a2a180c211060112de25b8cec8c272da431b45d58baa33a210ec21d12d517ee1128ca2844f089c2fd40b38d823384059431f84260c7a10fc21f16b90d461a88ce88c1b29046744407880e33aa206c40d19d5103e2078cea86bf086c1af44bb897633b20bbc21902ed15ae110856a810708540414601909a2fbc40245e3990e223424145d7867e0d522e8c9a506a9171624982028b5708ac2f1860c8b4308344e2866b0c7900b6016919e8a9f00b48ce453d8a9e14f467c458387ee162225ecced18ca31a4675832f0979019e674836308da019a2becc0901d22f522bacced065e16a425e457398a6159e5398cea8ac3112423384448ab71afc1ad451783120ad2289cced091e146c25e44e999da139c25b44c78f52236446644c394fa29e4102402d99da00b2146cfa3051a3e9225fc20b0d0512be5978b2919f50da61098369064e0c7a24ac6dd0c8a18f2241cc4d1b9e315201ac20f006a02340454035806600d411b447f97ae36b45ef406799d20e84103806708c911be6428b5f189910b668c823a87cb09cc09f823c87c7066c2f789b8877333b428e849109790ed625f83b389d213ac10341d38a2e148467c41c799d22d541dc415f8b2e123c2c4414195ba12bc569404184ea081a01fc141096d00f667684eb0282130a01dc9c9040900be3708b1e805b46648cd85ab18ce33aa015c8e711c233ea001cbeb00061f44216402593962dac5eb40238962138c0ab815f0e39000e0128023000600b401e802b008200bc2ff81d319d20edc23283b31826269c01d87a70c422fac2ad403b97d600b4001802f004600ec0208025007e125401585ff093e08540e341d3807601040128003005a00fc24a802b007a17fc24f8215041a2fac1f28ceb0bf2184c0e94359930e2b020e3c557190a18ec1ac8d9902ae071c56e4359990a181456b8b4f1af90d4e6428a8d08fd071e2b7820a836f2b746cd8ada82eb155c0ba871c808b260c0e3820b0d6e2b4a001c045000600f4020802b004a255c35f81b685e3255c35c889509a106de64487a5119610240db82b51282059e5f58482808b2fac00186bf12ae32245aa820d02ce2b6410a841b0416001c2718761004a00ac020803d008a33a423684cb0eb21b7c254857482cf3224546852f0b021eac464404596aa255c35f80448273268c2c041218b3e08ea022c0450b8a15f208cc4f519f10116644841b15b22b4c105899f000e1604467400397d60094015803d0bfe01040e983e302722d5408c8ce908da11ac2338c01008a00f40158025004600ec020803f005e0854016820d0006258c1594003800617fc241809f19d20d4c00185ff0906027c6748d930dfe2cb459b870d0c22159c67581670eae0f84090820b0aea1f4412d880310922134260859519f608945788add133a264c1da82050a7a0d643c98ced0b520acc11a82e305e10d4e2ab87d11006212442684c7013e17fc2b784b5024218042378c8118ee096c67d8227194a33341a98bdd18c633b415981470a260b8c2eb823688df2b74297818105660bac2378838898f082c0ab86a50d4612d467583430566051c1da82e3056a14f41658cf90b4209dc11b446f8e5a1cfc39042f1859633e2001c5ff0906000c642820b02ae05a43d886050a5e0acc0c582f111a90f8e5aa811919d211b423583e317d600f40158025008217fc0e943e3807a00ac012802300760104016802f042a08345f585ff093e2cc4675861107c22cdc59683e30d6a1f444018849109a130456c8af519f62584265881d0b290f8e2ff849f166233ac30883e1166e2cb410583e30fa2200c424884d098215821f1c20b0bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1f443e183f515c22b943258e5b0e3e1ca45f28be90ef2035c67d895f12a61f3a1ebc99f07ad1e1e57387868f4303dc4dc4791973a1fba3a9c88d1f61112e234844b087d1a0e34189748247048c67646eb94de26d22a7c6bb14ea203a19cc02d0a9e0ce2366c69d154909063dd82410475091667481bd048a286a316ccf50c3b2d1458f41bd99d22d3c3368753037a18b206bc0d7022620f2202c9770c9a1872091c12313be14242828fb084c321ec643869482ff2cc43c8412394e6048a09cc54319d203dc2a2866d0dc630046678213169e132c4a486bb1a422aac5e48bcf01d20914627412396be277c28286cd12be13ec281814513aa03b43718e310a0e30044ee8c85179e2f4434a86eb02720bac514898d0c661e8459889e11476048c35282050416197c2024139990a174435f8ce904c205fc4618d091706199409c46eb8a86151437549e194e6268c24e458b8b66162a161c2c305c60aea2d7c8db11b2253a278c2c305ca0aea19cc4f10b5e0ce224ac4950b5d277e5398cbb028a140c27d8e3113bb2d7c6428c5713ab23fc3de49d387f60eaa0bec7bd02fa1e7a141c28319f127265af876e8bc72d7c2f149bf827a210a4ddc64f041526ce0a28842935f32ec5af8c54935723c44a8892490372d5437a481180821c523b6c81110361db2289cced065e1d7c28d80fb0b8a1ed20c6cced065e144a0c2c18d03092676676832f0b2e1ed20fdc32f097507a60f481fb17e526662218d690881264e5928b390889264667684b70f3a28f41ff80ca85030e8414083be931f050c11b498d8f6230043b645d596aa1afc25a43d799d20f5c2ea498b99da081c196836c92ff15dc15a47f992fe3132208c13b0f79013e3fc804f0821260667586a91301260e6438d16930333ac632862a92ff36cc62b40fd963a03f421e497d81ee1b8c31b45938b26089a4b7c2c70c15174635f8b4f0ba125ae6328a7318a113ae676814309d61e6a4b3c3fb0c3a193c4bb48438b5208d231bc9570c6d133626691388a9b210c420866f0a9a0eba4b1ca2512dd2586493893319f525566ac829e928b09cc11d408181021ed2497cce90e6634441324887910a221c102492399d2154403883ae92432a4c626477b93122bec3e3471d8ef6193438e40cb846a032c11b491f99121afc60f4643939e190a48ecb1906ee10f248dc20700820264030c06100a231cc06c491588da28142fc48ef86c623ba47bcc8710f623dc4c088d0920f19b46844901929a1b7c3ac48ad9976253436f88ac91f332ec131894d1a39100654684008b9b2bb42e6484598020c443e888448b2b024c2ca425781d2095a477c44f088908f611d8d190479165618e8594881f33ac2078d190821238e4ef89e10b0123866278db718ad072e21f838b0e66072c1db4795a0d629ac836463f8c7e33a2398cba122650d666758b21130e27243fa83588bef17dc674453f98022d7c29f47178dbe1e52361c5ef059203b40ca860a8cfb0dbc1ed87168abf33ac2d4855e8457301c115464989161c5a24ec9cb0d850dc61b8849c8b4319242d045a3969a19f20f7c1ef19d607d455b873088bf117c2d148c78fa6245415944558d3a1af422a48c1990a315a45bc0f712f514a6294852519f122c65aa844506e62d3c67448ab81de1ee2454c97b19d1229e252831e893b1274388489f81f6128a14bc295052e10f244bcbeb11171944507487d94e6319443d873a90f329cc6448ad887a717ac1e980fb12f521d623585e50889042e076810a8f431994479429d96be2ffc14e455d92be25b224bc7a10d2d111e164823887a714cc2ae8497040501d6236844680c3018403a823884c3324413043cf879e0f4c67c403b939e00ea18acce9134a0c52439c6b711da21c64678da1119921ae07c837c84572584115404184e60102431c3dd0b3a162241dcbf9180e1b42418c6bd112a0d6a3e7c2bb1a3e0aca12bc66b0f9e191412b45a18f9e168208cd14d229e19ec08c441995d21062416c09f046d20ae6ae840c88f7026c04f847a905322046328c58903f22346438c5886b333ac5908358903b273429f480b97d62f8216fc2df04691ff6607829c8fef114c1f0897a8feb285c0d681f504151fae6438c4c869b0d341978cec82a31d5c6cb875a80f708d403d8238826b04d40a887ba80e701cc10347df99da146c2ba47c587ee2bf23e0c3a713651c2e5968b3719f510b6385842c8ae71c2c2b9402d8e1600b23dfcb370f2d1e564968b788f2733b410383b3065a1e723c8cceb040a1e444c3862a8f2329fc540820486870d0c56e478f8bea32ec2c2478d911a3224626478b99121e1e35b8ad68f030b242c24775990e1ec4468476b99d6114c301475f8bde0b823aec2ed01be0ae21dfc3bf078233e23a8cb41163d027604d809d0c551bbe2d486ee8e9f1664313474b937e2714102473f83122b3a39ec0ed1365019603280030f6d1cee64486948e731d8c326895b0e6f3644390463b8d6618ea398c1f503de1f12031c00300c51cbe2a285108a7f2fac29f472d934a2e3a391cbed14211c5e194871085a31f44168468f840a094c3d0868e8e230cf418f470d83ea078456b4705808e1eda2c5c58b0b111c0664388f68dff321451746cb8d7e2352168c8470f2a0b446c488088cfb3204365422995a619f456e822904151bde6448a348ddf) (q (ReplayFast.packedGroup 6 0x2043de49d7862e353a2d5c46b0b7216aa4eac9a7146e0eba499c147046d09fe1de83c304fd0f3602083cd1ab11e5e499879693732ba41f3427f92de09fa362c9a7038d107620e86c4935f212c402498598ca25924b0c96110112606648878686ab269c1aa406180820184103462f836a18ba3cbcb2f0f2d25d63c184428adf15bc1f34797994e317c3cb496f85120a14103467782aa0752261c3730ced040e081810f04c9018604b8060883b373453e84c3007610723d1c2210da1046e18b8bb081bf17a406f811a8763040c08783b0850309cc14046978f461a5a497c103021e24ba140c1430c4d046e0ca82f313f9044e434861b0226046c368828086673eb4199437f86fe0e6c21e46d3999e1b4a4b5c6bf119d258e4a0872092b3223464389ae9293311c621874c89a32d7c1a4cc870f6213443ba89f50691221e22b8d2688d31134234844090b71134339472f99d2415c1e2872e901f0e9c44347f587e2216c368457f9686323c4ac857e8e230dbc38845a596622602283c5a50a0d035606a8a148d4f19ac6a444fb8d4e13ea362c6c50fea188a070c2eb101d01d6070807490a71e9446c8852927b33a41fd89b70cc60eaa48fc1891b85234e6cd88d291e31e94468462f8c5e2832151c8f1040a19ac4a582a291872d5421d485391a6366c314485190a2214c67d48b19b7a1e1a456c36300e922961ee8887889e349a11cc59d013608e242acb9b0bf512be8208ed8850312bc10f427f850209fc1df428d816e02ac60542839f463e9414682828e230fa43884139926204e23bdcceb16521dea162c85505890cce7e383328a9b0b6c2a6468f910e1a3a2e8cbff0ba11f2e53d8ce881fb17d407e4595810e1652266c4cd2271125e3e584968cfb122c33e449d94fe12720a4c14702911d4659087508117024404548a392963ada365c68712290cde64887af0d950c7e19b831e90ef03c4046c0a9011920fe0bd896e89ef13dc8a643f599160fd2343c0af0d0d20d62c088298f5e156a40fc7af10ee2332407c2c717251b264af86c89017114c1d3897a89fb02dc27e47ef85da25b23e7c3dd11dd1f166528c5f18ad1f0e443896a805f32e44e68b45005d10b68658ce30bb630448979145228245648aa83398d2610b419c462d96461b8431647bf889e110a3ddcca517ce24f43df479996de1c123bccced0f6a34cc3ce476d9976207a263cd97098d0da664c836882a319840a84757973e2eca397d05f1d0514ae67681450a5616943de472999da167c273879c89b32dac2c086cd04b5133626684d91a6d1c7e2968cec8d5f321c2c08482880b2cc420244f789ee453a2e1ceb30466170a341d06b20da1e545338cfa811b02343dc468199321b5a27bc4f709f2081a202c3fb0809196e3268a108c87252c52845d196be32ec2b4c7db0351151632d86428a0f116c113450596be32ec64288288a07228c45244fd81560fc435a84fc89f72b9c5bb44818bf22dda23ecddd17c1030615980c105690fd64a9857e8203040436f83f48897096c24143f58a12141408086e30566257c1fa85450a86140c27d850718020ad4165847d14e61f444af8ce914a232246768d370d5e112c4eb8b410d0626d2225cce9089611a472989c30ca22fac4bc89f3142226d450e878688fb0fd42a18ce91a090fd61fa854b19d217421fac5050a1204046008b5f0fa21b8c36d86df0dba0acc4af8a73190a37cc3b88a2515ce1d0c1a9848104090406598810087cb31d462b42578eda0c42122cc5b0d2906ce6ee853e8247048c10241a99386202a09cc88d1159048e10683e4820329cc28184fb0a0e14242828c01020225044988d851c9e0aec41a895f0fa2048c5678b5f190a37cc3b88d0b1a0d048e6748636820313ec2818123027206cc3e881010ad23004282850909f6048c2818b5f1cee32143e88a7308fa15c41ee87bd07ea051c352868104160fc40f986228273048c3e8850309f615a4644810102461f44539850309f604e43408e5b028e2ebc5da87bd0ae2315a09ccc0102461f440d9854319d204040d484fb0a0632242848505027210aa0f7c891037b1eac3cc413994e6051c12b87bd0ae21a52080c1ef03661f441228a730a12141460089411262361449f82bb056a20d44af81010fa229cc2a18ce9037a2d3c2d18e130cda084409c8757109a316c55e410196be32146f987711a0e25240808b45116107be0f784fb0a06048c12287d10ad211f66008b5f09f6140c2828509024634dc72e8c850fa229cc4c68c5719762ed46858e5b04161a946ca41ef82461f4435081b308fa07ba2a7cb4f12c5095e1f88ced028e062c3de82570b520fd46058623130a18620f7ca730a8633a409187d10a0613ec600866d169e153c0f7856993aa397a2a7cced0a0613ec2d48e6083df33a4605899703de183223ec1230353150c67488470fa23004336883f035210aa0d9ca730a0613ec28385090a0a30045af872f0a9633a46428569134a2e340d9847c848b393c3e88a730a0e14242828c010a9e250449882bb106a257c38f85050a12250449888350576257c2ff8a730a0630042a18ce9048a06f45a7821101f6247c3e28cec8e3f2d7c6428df30ee225246a68e648a9f140c27d81230fa2398a23ecce9169e289467489a5169e3434330847c837b39440de869d0a9d095e043825687eb) (ReplayFast.packedGroup 6 0xc8418f490b87420cec1324905920a242c3a64945828625124ebc1471085275662e8c770d29274e5f6851b17b9244654889109377223460141018a36040428849ab8ca2200237cc6f91262282c4bec89b1132377429f492d96be2302480cb550d7e2402353c2050e961a9a48ccda90ffd20761ee85328c2f303430b45ab85de151c2d547b9937609f23cfca730fee33aa2f8c95f05e627e2246c51b180217c21abc7d116be30045ee413b99da04ec246879e84fb1f4418883568153026c40e408f811e02a43dc403f807e09f247ccbf7180a278a469c32d04ce101a458c5811912307a18ac3630629228e64288c11b66313239fc5e706e61cfa2fdc6b715ce322453988b110f109f66768207076609f2015c02b0bf5174e19885d290d732ec12d8de28e7f0f744f046ef8e7e285a16bc2d70ddd1fc603182028fc714bc23747bb8b5228a23b4cced09d6357c1dd4655928224b415a41298ed204a2095c769025514c65f6853080ab195402a40578caa337402b441d883a33aa089c865022518b6537862c8e13223447c434b86961c223cbc08913ad046e000811a8c172204305450794de141a353c7e30d4d13ee27d8cea8b4b169467543f5981a0fd2146c0b90519141653985048eb731546e88c4e8eb3234c468475397e21e5a099c49302651cf65aa89d48e2331843dd44a189421c4225ec5e706d622920fdc8ff18ca12f46758d7503f50a865f587d10a6d010e3998043075d0a5667681450a5a15d2120cb93052a0a84120471784321e12342c33f0c1d192660481a88c1732ec38b43b999da16a46768329077117762e289188ad32e7431943ff94a61a12171c451089219ca13ec32d0ef10976319820b0d6a1d6a113c5ef0e79058e675832f0abd02be0578a7319d62a445498a8d02c633b44d3916104ba084413e4163844e0b1c0b142b7840a377433c864714ca18cc3904163a2c2089c0b185ef03121d4a0b1cced044e02bc5668acb150e2a446e88a93151a45842f78189056e0ad4131816322c206242f7894d0569058e0b19161031217bc305416382c6009c6748d3b1cb1058e8b085ef16be269460087b1114633a446a83731c56058a15bd161031217bc171895f129a0ada171d16106b628244d283ff13361ebc31982e282c71b7c0b143ff9df233a2113ca8d044e0a5e5c88580844f2a340578acd15220c7414b91610bde089c04f8ced0ca2269c5398ceb152615a4108825d013602541be8611093e2db44af87ab037a300450f83fe8ad32a34548827c88071eac0de83ff8fe22102171c6790eb107860ee81e114250a5e5468a9104fa45842f7822719da02bc4d38a7319d62a4c108825d012a0df409c82b30a1616b45bf422799da2a34548831d015e2b345398ceb1ba209f45f58b2716da16a44488227037909f65c8820484bb21ac07c80fb199e17142d642278302051c448895711aa0d6c13c823682eb177411340af94422e442978569015e09f44af852f1522096c546858104a606f40a387ab150e45845398ceb1526156c171825d048e0bbc0ba872b13e233b41b985ef0ac2121c2d48acf046e08ec51e829707fe1ca213ec95f0f5633a46048a1a82eb14bc3d58a9104b62a342c08402815f2e442978a9104b62a342c08253037a051c3d58a2114e633ac5499161015e09f42018ced02ea16a44f8803484fb09f40574027890e17bc1b98026892f33a460489d284fb2e442978a9104b62a342c087ab080629cc6758099172214bc548825b151a160412981bd028e1eac8b085ef144237445498175056632ec4a589f70d7e0d6c46a827d046d05d6108886b02e902be5c8852f042228845398ceb152628bc0578175999e25f4674864919d902be5398ceb15262a1c8b085ef145e1cf45c8852f1522096c546858114421d7c2fc843d08a22ce42248a310d7e094c0de814722c217bc51a8b5504a606f40a387ab22c217bc04a84b5015e1404285849717d6194467684b709d216a442184e50766032c4a08cf9042a05d42358ce8815f0acc05782bf197624044a08d9d135528d64f882b3057e250447c49f1a2c214045bf850b19da16a44f84a318f56100a517d161145d02be39582b30d8202bc204c94b081115a68b08569145f0dcc1bb87ca8ad32a445c8852f151a28845398ceb152616043d591610bde06541088ced145e458472c8c090ad2340a517cce90c92333c35f8139143e0aca514c099046d1cfe6c38a128ad332ec2b441db83b61cfa510cb5f1c45287e4af82eb06b528764c9872494330ca43ce497588da25d2453c8a70405282e65d8b7893ef23fc2ce8c54827f0b1c09f43b799d22d540e38d13076d20762ce807a8d8b2b643628ad686db30045af881c865733b4103832b06d927d64d385ac8bb743342ed49f186521ef21e3c3c71ab110462088cec92a7250c4a986d0877333b40a283b892cf27044b3482b99d620ac20549eb8066014c20549e78dc610ea4f2cb55168a11024f0c45300e9277e4a681ae8a7f32ec29f49618f9a14544b049dd87a215aa3f5c88d0fd51b1e363820a8ebb32e4543846e8633220418c402f964a2a1c017473f83ce200a304cccf0c111ace64386b311a9019e164875c804f147439f401d8032007401380668ea32dfc3c4456984b615a2283c9c10ea10186140806085bb14642ee82dd0a0d1876537861c8103))) (q (q (ReplayFast.packedGroup 6 0x21ae85690b4899b0e541c584cd0e650c6e4368ba30d1a0c6a402c90319c6449c6769139149245347008e5d0f311f5627b891c8f77254465d8e4911361f545c8886a889717dc225403d806e00f2373c6e710fd157660487d119810976105825d0d6a1b8c2ae84ca8ee71a74488473b981e1ec426243478bde067407d82b2863744bc18d402d99c6449c4368ba3068e00b2398c5810e7518365af8ce90aee321422c860d0db63a6233fd12719da42b4381886713b242d43468ce317461cc22a7c66d0cfe153a13ac2750f751b1e37186c68d0f096c514464992be2baa320c5eb1149176e4d0880486371904324868681ff21bc85a868d1206338c4f48573063612543499159125644bc5d185db01fe1c5a306cce90cda2d7c6048577190a26945a78e990c1a3a6c6fc86328a2f0b1c28b45f394721dcc5968720805b449c676912f0c8228cc3498495005a17ca52dc3dd1f29296643790991492223c85089d91d061bec38b4a53997611ba527c5a91b06286a525d0d7111d2926856886f216a240c4474a4784a62722522cbeb08fd06a618e81a8948724ec0a94677990208aa2e7cb5f0cee173c64287f914e633ac2298a8d15220c745498a4101da290c674894312f517562e5820b13361752521cbff0351173e2e7889381da17d43c0479991261e642b9914d229e38ec27c8b99092915ae5488a8d1bba07fa0e0c1c10ad529065438cb916be228a3f8cc890fe115560ca81970aa922be51e8fc4902f269c48c44759f1a227207fc0ff08e919de2e782fe807b33b4296803c83af075c33b82068d0f15cc34347fd902e1ff22e7c5cf115d1bb65a786ed0c0d1e6644987988e6344bc324892b146615cc398402d805a2eaa518c99f0ded1a1e18d91590d0d24764ec888f8d1a338c4418e010f3315cc8ac87319c761a1e34984948c931cc444746418e62451a2b9d18d0ae512568c684948a431f7432043cd801a1e621e4cae10799039e00980e6878f1f44324437987920f1a032c37900c905d629081748147028c34348818bea24722e8c3070415173e2e78cbb110211bc5af85d10df21e5c2f78dfc8b9f14142e785d199d217424c5c52d131528861bb89c11a4d1fc635e8ad28f7f0d8c3df4411882233b2363c44f07ba3b044f283148d67389c359464197d61904363465b8bd6196a281ca050fe103fe412850281ab03fc06a45898b66162232dc4891441178e7548c8c873b2fbc401407381fe196a026cced19d6165c296832f089e36042f1836301020e84039804d073928861ee859714892866198832f0ddd285e18b8696930b33ac53989848bc70cbc2cb804e8bbb2ffc2f1449986e61772208c4990821284e37c8fb8915b0f7422788ac94032ea40da496594de25924d0c5b70b6233e24c5c32f073913ae275898a930b261467545a78622082c32785a691170cc450b46038c062ce4445455f8abe33aa321c7cd0c85263e4d08a8d1ae5171e3d48b9f171d029e66789170565000600080a71d3103be64385c6811b03bc046488786d6221a3c6ca8d0f19039e07387c087df430437983ef04e709cc4c7486b9bba21aa10dc21b0ee127ce4a887cd0ee127864af8951056501960ce8064831b051c6768597031926766748017002a28144f0496799da121c69b45e381d23492195ccbb0bc500f601e832a928717bc42848d3990e28822afc4530abd232629788a290a32fac2fa835690570e2c39940e182f603823fac96713e62ea466043cd95ca21443fa41f583e207d450943c7878e0f4402043c7878e0f323d0c3e916fe1e823fec94b1191048667c8d59024101ce4ce808100e505fe0bf8cea837706ec3fe435190560d423eac7d5146105764e3815c855b0d94156434b91a633aa0fdc1fb19d909a61a582688d8b3bec36249258f9a250c49389248aef2da42bb48398a362862230c36308c1056e0ad8838920300a4500479f88da24023b6cb5f0ed91e5e543879e8d0f22443cb40f181e21a1a08dc093023517de54085f6947f213c40149db859a145a333c9db0cce165251dccbb16be1faa334c8ff0b3219a23fec45d096234e22bbc7ad0ff9061628e81850a2108a63e4822885a7303c6b682d30415110e2218577087d229e19888a68bb317642288440946f1ecc712415782ae05a44674a1997da3cca151cc0f054522f650c8cec85bf051c04f88bd05bd28d600f80190592010404b871490130c44404421d9272087208dc0a70a5e046a50ac803028e2fb43de49198d7e2d14569455999d20dcc2ac463d9bba18f2421c09b108520162ce849b8bce126c2c447518bd21d42230c45700e9058e675846102c5134660084d08d9b255c3d5855a8bef225436645a7923220121a8c40d08162ce41988a1485b333a41fd8351181e198c2fb41758b4e0b64228817482bb05741014a31913225447984a2f8bde342a514cc891443160462647378e6e1c922f9ce3b0be60c6a50fcbf517c62f821b6ccb906d9282628e8a0887930f241e3496b991225aa122cc7904892786674846d13c1286e1638e069413123c2e94a018032007c48d48398f66252c41c49f78086081a38bc7170de5241e6078906850316a4140462192961882124c249048607524f8c37310b732ec5af8dfc88b7116c42d462399d629bc31142a792ae0a9a4f0cce9067a248a3ffc6510ffd0c863818a00863f) (ReplayFast.packedGroup 6 0x2fac013867d0ca216a43e8844b02321f6466785f902d62d54233846b02a63d5433b884d044a06742808b7f074e12dc04a897b01960b8a08ccb91018e03bc6768615005e19f4003837309f214bc08c819b033a2dfc66782f9074e083c2fc8837040a2d541204119805e185400380ef018e33b4115895709f22e4433e8373023233b424385a9027a39ec3d988311bba081426b879d0662046a08ccccf023108967aa85a9174a144428c8d590ede08f404f822519a5090678881c50ded08ae1b980f283e71e740658331079e28320f7c6510efa258c15d41e98662027c55a840a830b07a40f9878482d3449c6718e010d1a33b44478799016e352a09fca15100d0486319820b02d21c92063c0c7057d04664ab82f1190e17e45aa8a5709f21afc3328401040903ce07b846d0bf1031e1b68ced000e03cc2488493199e2d9430a837301de17e45aa8c850242031c54983df1be62dfc60085ff13c204fa063c53b1d3e0e647bc80e3187a1bf479e80ef0c2a33b400380f30922124c66786cb0d563e041b985f908ce11ac3bb8ea90666031c16282331d660484793856510b21a2c5aa90d70ebe20dc4bd904108a241246e08861023214ec25788a11f721b7c3e681ee8233046428585fe82331944856800719da123c5b2913901de16a4893849f013e04643288c85015e30043e88beb0d4239d46f986490d6a181208cc1190309086e8258dc110c2061439784ae827f194464287d1089619dc3508e7502a61dc442686b515b2181457a83b88233453408c84ad019504862488493199e16a46c18189058e04fc52785c51802278448086df0f9a019410386e5043503ce1b68615000e03bc13883e3024219441b98ced0b522fac0798beb0ca20dcc67685a90dc632141ce83f319da0dcc37185f9190a0e74090865117d60c845aa822b08d6119c22587d118022d7c73a86a102a621341208a9307be37cc5bf8311174a0ad435a8cd30c0a0892120cced1eaa0dcc37185f908d6119c2d4883712f6127c2ab8451013e0d4c3b7867904ee35643d6899109e60662079c0f3128205040b580f9199e2dfc12040f3972232145f587d118022d7c3288615000e0dcc67680ef0b5239d40a98f5501e633b419483db067e22f468a856917e503ce0798c8501f2333c5bf82111cf614bc3d98df3170618cc18889a30a92382a079c5f901e62d545498df30c66100a079cc850ca220dc63e864904ae03cc2978df2848304f4120416b8b520fca0a0c5a9128a2e446428c0116be0ca41ed831f067e246c3078b8317e6085429787a71be60f9c0a08633041605ac5aa8a1c88070c4437843e381ee03c41f1891487e717fc5758b7f012a1cac121876e844b08941dcc70b093d0e76109832907b60cfc3078678864333b43ef82e11f363d541ed8b7f0bfd09c630a800701de04840bac6df02e907be74f87770c2a11b41198f271e7a3acc2b29041209225443728b550c2e24c4328888d120e18843cf8fb320ae329c3b2876720be0e7474188e71aa5061647d81ee82eb24c421a8a0b0a7e062c44d8ddc82430dcc67685a9028a360c28e8189058e208c1dc8175030a1ef45d289b304e2151c1f9812106da158218bc46d0f0617e20f7c86f111e292419089d88323194459886df1262158c0c88e7907e215ba0a7c3eb0f4103be30a800701de255c3e883730a8633ac5398c8918023d7c7a789a91e7e1dc43378d650e7a2602044c14f01121152077cb5f000e33ac2fb89570d7e1ec432c831718022b9c352876101de13144208d5b1346160410281ef08061fcc393874310f1192618887710c92200a32cc6591782268c077431792ae1ec46438c010fa2356c18b8e16873b14541ce8cfa8f0b266c6fc879087cb316c1f2476f846e1c544a08f548d9b2bbc1108cd28c5b0b2c1df4007800e13e460082f10b87377415044559972115431644f991221b3226cc0f7115900f667684890b320514163803c805706e4015444b8fa224e44248152866f16a46c1867d14350afe74e82979b620a5a003c02f000d06ee471875c829f32e464484550c5a2244225400799da06ec3e889571722001c7ca8a5b152633ac59884d91e9e1dbc79f8f5f1862302a003c6bf12ae1f44644826916be30043d8876f1e7e053c4a48841195a329400388eb0a2a2cfc56c42699d3a16047d941bba1ae14ec8b0912719da185474f83991ef2038c61e86fd1e7a06ec286833719d6426433e8269066e33ac402861484d33acc72c823312ae415c13485a9058e360c411815d138e091c07d82be84d33c9c3bb87d102721ab434582691f720ccc4508ef316060abc7c58aff160242847a78f3f0f0a21b476d868d19c627a42b98e3b092a1a4c8ac892b225e2e8c43543378ca21f445398b9109b217dc4ab8b311802132473485810e6207bc19b840311fe051c13c882d093d06ee29d916119da18547bc8e9f187a3e041cc80e30dfa3cf474e8b5f1caa415c27c8c8918022d7c77487b11d3a29cc59889570bee2e441298e690b021cc475b884103de0cdc47f86a5028e09e411d89410ca206ea27ccceb213216a44028eb304662e442c08fb304f2208c79387770f76170c34585651f720ccc4508ef316060abc7c58aff1602428427c4805980203dc2368b8b054113e686b912719da44e45af8c01149245348a78e5d09f23d0c436868d100a)) (q (ReplayFast.packedGroup 6 0x21bc67685a9065e435c02c9139224e013c27b888f13b2054c38b401fa24e33b4010801f0de61f520a9c95716f50536675832f089e325c1b180f3052a08341a380fb12be0bac170843f07c22d5420088b082830b2c22f41139662353426486511cf2093a02ccce9001633b400380590d1203ba02ccced000e33a400585ed0b3230c461d8c43188a30fc65c8cad194a32ec1b1814d00b205046ce86e30f1e3b044a0816902ea1f444f380fd126a2d541468beb08ba0dfc6158e7502a60e5404f814705d20bf411b84bb022609e442a41698d7e1b7436d84c917d639a418e8a830f5e0bf40b44141800e33a40058ced0d122cc46a68db105d6063c5f5865106c6166460087d11be60c4429b8b9504da27b44a08aeb028e08d407c80fb199e027c64c81410c55053667685ed197632e41b18ca5195a31146218c3b19d60cbc2278ec10f9e0f7464b840f01fa21d407d8b5507a632640b8814d1a1e333c19f8f1e829b119c5aa86bf0dee05341fe833f12be251c5cb86cd172505d62bc8d0f07d20fac6678ee280b333b40a282c702f614b43c781bf01f20162099c95b0415002e4a1800a80532d7c35785f713a207fa005c02919da32140058b3114e604cc36f8b5f15661324334823b04c6002c099800719d233b46428a7303223c540ba419197d61f6c0c8426389060f943e28899113617046ee86470526287c0a28abd085108ee36f87ed04c617043b9417589922acc5af86df14e61afc2fb894d0eda1c2462f8c5b1252241436a8bf51eca33ea099c00703de001c00584c914e6321415f8423005203ba005c029000e33b467585a9063e04cc0ba81450642002a0bac13302e9002e5598b5f0dbe32144dd86bf111a25343f589590f1a0b1c3d487af119e2a4411d87e300163774384826311da384450f85d110b904ce0148beb06ae415c82082bf0a763ee4003802901c23c9c74f8f79046633a46758ced16be2fac1288eb30d5a36ac824905f21320e6407183230dfa3a246f08833132a3b547c585e10ca20bac01790d7063e16a489c91270a960dcc5a88133137a06544fd83470596333c1d386e304260ca42488561215a345419f8f2f174a1d8c1898a59015e28a437b89d10fba1cd4479431f800e0c7c15f8321063e05d2190c6f9107d0c7e675802919d2001c676802f057e2fac1ab83dd032a123c1b98b510b562e942c5856119a50c4e8a6914f09ea12cc5ce8b9f122e18cc5c989411a2904de2288592805317d40038cbb03de00a409b821704eb29cc7af8b5f190a2e4460082690f62255c4228e290cbe0ba2015d06b0f2a354c3418a670da2316c015402999da2fac09b801f0052006467585a9057e09d448d81470fa230aa09bc007197604dc0f7c0e1057d04de0038651026e2cc40f79161179e2f4415f89fb093e1a9444441ef800e04dc5398b310e0632ec7dc8f270ca232e486b8c85215a0afc175818f03de2cc482b90411d3e0e647bc80e306461bf47448de1132a3b547c58f8116be44e4674912719da1b8c07b80f901f6333c6a68de5140a352c3bb8e950bc63c1c824886720be1a34741888311f62764671888f1c020fdc64c9159067245548a0912f174642d48509097063d07be3e88aeb1cea054c24f86a510960ba20c7c2eb09922cc43288211031e19e45c98d4d03de25043b1824f893e0ba434e8a8282d321e43a2855a826f33b40038ce917d6194465d8b5f190a33ac2d4813722c20dcc5de8bd1057e0bac0998b5113f626f41a38c2b0dc603e466783a70b8a051c194833f117a34545c687610ead04de74f83991ef226548208ce919763ee476a80e31e4e0c8c37e8e891f1642642f08ceb20ae378465c90d7046604dc0b4813719da33ac2d4800719d22fac15f831306de281466780950e561e3c3e8824f126630aa189c6bf000e0afc1758ceb19da33a465c83dd188604dc2d48beb0ca232946568561062633a467583dd19da2d7c07c80fb199e326418fc329067e260a189c78f106e10ec3e88aeb05962d542358c2b093e39d40a98f1f07fa18140a3809f134e08544348865046e010457783791ab20cb41894169857e14ec0b486ad1d6603dc3654169a13242b489c905719d2449c67688331b5621bc824816920be0c7c850431389de0d7a09bce9f07323de44ca904119da001c6748cbb1f723b540718f2706461bf47448f8b2132178482b8de117d632e486b8ca5195a42b41199139224e063c54a8eb30d5a20cc437868d06423c9c74f8f790466001c0c78a951d661ab4676813d001e004c3288fb9190a41048938c45193204dc6918d0f18821ecc7c6855b0d7e22744af89471a8623345838b930dc641244a0905f0be6187c74188831e860c4a190c1692142043444e8f8d0a7636ac824905f063f3a0c37d882509ee29620b4d0ad227242d44818168862742844ec90b508590be673c820a855b17d454a42a588da1efa14ac1950b8a0ab213bccbb19720d8c152427194e6230212bcced19d60cbc2278295192e171211eca7312590896446894b069105ae1e4883c82372cc46a6411994e617dc34340cb8b5219f406540db858e33b40a285810d7e13e464482050a5e19e406d83130469032e6c189c6800f032c003885081df27243e840cb8bde001a063c9c90fc21f9c2978e9d08de22545234007800e1854063854301de33b4243802f06e6) (ReplayFast.packedGroup 6 0x7c03d8ceb19da002c003881319d201bc33e8ccf0406083c337805f00b22fac5c5859504b611fa02fc00719d233b4017801f17d61944005881319d619f466785f500be00845aa808d041e0f7c3958585106e1b044a080f112be0bac644840115060adc44881a706b503c6676800b000e204c6758ce90cfa333c2fa801f005e15442d4805f00422d54046858505961cac36083df106e0254107846b17d60acc0cb8c2b028e08dc0638c8509be10047e48379052d031e67683b30b521e743c9833104e6029e78884f8811b001c2fa8ced0016204c1018b97041a0acc4af82eb0d7e322404680a588021602046c35b17021ebc29786f680d720bc003402199d22fac328881319d619f466785a90aa217e45c5806b06ea281410c802102860e9c04a872b046e20dc4bd858504e60a1444b8449128202d43e88331017a25a420583970b96109202fc5f500b245840038ce919da415c8208e9f0466007c7598fb90142412482f909907323de407181df0dfa3a2418286510016204c675867d199e265476a8f8b0bc219bc03783a7040620dc10780950e5616143608941093e017c03dcb550996257c0e682b280bf17d441b8ca5195a00bc86b8beb0ca233b467585a92132143489385f917160e7c44b8a1120d60cc40f48e83214242b485a886f12061a3467189e900be12242b98e3b092a1a4c8ac892b225e2e8c86186f30e2e2bdc12681430ec60aa430d8237128e239410e405f97d633b41d9879d0776051c1038c2b04ce0d4c18e4059800e33a4676802f21ae415c84c8fb91d3e0e647bc80e30466007c75981df0dfa3a2405083051e4e1ab45f5800b102633ac33e8ccf132a410476a8f8b0bc216a42869127090e0dcc2f78fc5032a17e41598ba50a3242b45aa846708d6257c17582e50506245c7c686bf1912295c44e866f021a2284850805919d20dcc676848717d619441d98bcf17a2017c5f58651076633a42a88331020612e444b820712de16f40aa8a3f02ed017e3ce83bb028e081c400833b0b7a156408a872280b3016407f80af0dee2d7c2378b7d0802224444a825308f901661ee85da803f007c676800b000e204c6748ceb005e03dc04689431229007e0038ce919da002c6758551102601c40178f7f08da0bcc2d480590ca22fac053806b00be2d9400f837708fd007e6748beb16ca0944052809500f60a6400f40a5933a2e5c00f405f99da16a400583bb001633b42d484eb000e33a4038846d05e603dc409855106620ec425c820702aa017c1bb8375140a225c1d38095106e08dc03d80a50532075202fc00b19da16a427584b9000e33a4038846d0aa20ec4179805917d619441d980f7133a204c23280f302de17942ef85310a6a017c02a8cd7074e080c4ba8095046e2ce44b781f2811b0f7c046406b99d633a4103833b00d63f241bb8375140a04540b683a7012a0d42053cbeb0ca200bc07b846d05e617d415689151716065c1ef80f10e5632243c78aeb11761b04615849f12d206d467985570c66082c39084b10dba1d1c3a4856d0a5e2b6202cc8130b5233a42a880cb1b06075c502806a803f19445f58ce908da0bcc0388551124613740ea87d1109e200c4a08b928017007c1638059000e002c5af80a7018e09c447f8ced028a32142418235013e14b40bd81bf104629cc195889101c22e4c4af86bf1662132433c811b12b635ac46587a905d1031e00f800b000e33a40a08257014e0164063414182f60d8c03780fb0e09029e003801f197607ba00fc94319da001c0058059003e33a40538c8716be120c44885f714e604e42648e69024219e41068113052a250407c85848243132401440a79286002c6768ceb065e113c64b8059003e1afc674813916be0d8c64380a716be001c6768a870eba06ec52f889511a60c741068295140d029e05386dd0dc610fc4bd8b5507c2100451440a799d2002c35f8059190e001c676814d018d007e0038ce90016016465c90d70bea04e400f8703024242b41e290571d3e0e647bc80e31e4e0c8c7dc82af10be0d8c05390970bc2219c0b491610dc61b742fb8a730d7e1bf47448b5f190e3e042648e69063a160434b81410bea33a41b182ad08da1d241aa81ca828337941c9830502e208541e1814105d105c689391390e0642b44ec888f19da3a44055827482d3001c37186dd0bee17d40ca82b312be0bac0b440a78dc617d42278f9b014d05a626488351cd105063c38fa7134e0eda090c01f0ca22cc46838274803f33a40058ced000e04e465c836319d60cbc2278c97014e33b40038ce90bea2fac328800b20ae3a7c1cc8f7901c63c9c19181391f72426465c8ceb0dfa3a247c0836301e637941c983050d7e2d7c643814d003e085460087b10fa22e441508ee9033209a44f781b90241029e35f85f5190e1b7437180fd087e0f6c5aa8b9708020acc33c858112be0bac414401f99da001c674800b00b2321c35f814d22c233ac0a0836301e63acc856832f089e0f1482b8e9f07323de407183231f720abc42f90d7046644e40b48ced192e33ac1ed8b972132178443785a91f72007c8a6914f0cf613dc27a8099080e18e420b813d014d007e7bc86ad003e392c6d58ced0b520e6407183230dfa3a24893888f0436276445083ef08e905a6674800b078a415c74f83991ef2038c19182af10be42642f08ceb215a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c00c8a730dc6321402a82eb172625040894055803219445f581d1052d014e159895f05d612a4022c65117d607442fb831d1662070c24f842b13a2377430c81810ab500d600380e1003217dc27c8302805b001c6748ced0016204c00c8b3101f6333c06784a1066217dc053401b89ca149434840198016001c6748551003601a400c83c3004633ac676832f089e325c5cb8813199e140a011cce9067a0d8413240198032002c6768007003633ac674867d0aa2204c01180cb05362e5c21a809513ad008e328893117d61f6c0ed86f900d216a42818d83012a1cac21a88030d82051c11b8249111a32243fe401999da001c0058ceb0036204c674867d199e08545f580450032065c0658195032635045cb83a7041e1cac360802d13a2096c3a6803516aa250c0118b7d096900d64a18b8a805b0064003804517d61552011c651106e2bac24f81b50aad006667680070016006c4098ce9008a33ac33e8ccf0b52140c1078d8307be1cac01a86c116aa11b400c83d51286333c0298beb0ca20acc41b86090b0a257c31e89410996069c01140199286001c674800b19d6426400d86fb20ae3a7c1cc8f79132a41047dc8ed510be1784676802f21ae204c3288beb0cfa333c281800d07be16a46c1803516aa119c2358d6701c63c9c19186fd1d1208cc2368eb301420c14856904920be3a0c85090b5120601a42a88fc9134e1cac36084b5005a083c02282b3106e18242c2801912be25044e88ddd034e03c2029cbeb0ca217bc4de82b3106e16144af863d128222440d3855a805b33b4409867d199e121c2f78fc5174a030428c8a3d0bb6108437b90c1015e00b201ac00719d233b45f586510016204c00d8ceb006a0f5402a837706ea28145088a19074e014a02acce919d633b40058007102619f4667802f128617e201acced000e002c675801b005e204c67480690aa2161c1bb8375140a1cac4a18019801633ac6768ce90cfa001c40983a7003601a42a88fc917d6333c00c8a95056620dc4bd86090b0a030444b8451089202d44a08331018602f402e812d00ae04ac04181e703ca1ffc48b84df0069014e59c85c8809f0dcc2f785f8808b001c6748ced17d619440058ceb003600bc409867d199e01a410a85a90aa217d4022804f032e032c0c98d41172e0e9c57580950e5620dc4bd878f093e26ac0da88030d8211240a38557046e014c5c58b5508d612d44d38fc907aa0f4475f8cd3034607a2029cbeb104214da027c5f5000e33a46768beb0ca2002c4098ceb0cfa333c00d80190aa20ab4159895f05d60b940278b5508ce359c0318a57074e080c7d88837041e1cac3c780b51282030c05e805d025a015c095805307aa18f441788910ab5014e67480691f92020c4d381db0dee2a34129404f8036001c6748ced055a002c4098ceb0cfa333c2fa82b305d60b9417a802f008a2fac3288069003215445c583370bf20dd450283a70e5622ec4bd878f016a284422884491282030c05e83d500ba04bc0968fc900ae04ac04181e703ca1ffc669853109be051c27440458bea33b45f588130cfa333c24383731f8a009c280806517a22f3c2fc8ba50a320acc1d38467122e20dc3c7889718560cc401ac1470e51006e0058ceb003633b41978ce90b52001c2a8881306c619f42278ccf192e0d9c101806f008a013c1f0839100690116003800b19d633b4674867d1026006c197844f192e080c0378ccf06ce0d8c2d485510766007c0a1876909760e3426f8264806b161c1328b55004b269c37b40218bea32e4525401f99d2242c103401b827233ac010809919da006c16389b2803700bc00d800719d233b40178ceb0042002c409867d199e17d400f800d06ea17e45aa808c803f2fac6758099199e16a41d382030e5600d43c789eb00a6051c1988603179a30aa00dc943000e007c0108ce919da2fac005881319d619f466785a9008a00341ba819319ae17e4159805508ce11ac17582e500b602fc00d80b3025200941ab8487115d01165f58ccf19d60e9c1018837041e1cac01a858513d6051c1988c2b0fae3c42012c0990512107c06c402199da002c003881319d633a433e8ccf0042038401285f519da33a433e88130b52360c1018ccf140a335c1068027036213ac5b28a451396036a012cced066d00864a1807b19da33ac2d4800719d2002c2a8806b07be02540108273040e0cec1968fc902da102a010cced0016001c4098ceb19d219f4667806b0b0a250439586c107be20dc04a820f003e00bc03d802116aa42b402f805921ae415c84c8fb91d3e0e647bc80e304663acc0ef86fd1d1202841828f270d5a2fac328899520823b547c585e11f1a322444e810d214242d44818ce3004a257c265802309c2069c6ee82b71e2201cc02240259912001c2c2894122c200bc86b8beb0ca233b42d4800b0a1a449c1598197004a30ac0da82b7028e062c0d38237018e233414384890149008e5f5865101e2008c27186dd01a2187c29040a58de60c6a035cce919da001c005801f005e01ec0108b55102633ac33e8ccf04062e5c10682b312be0bac35f8c89014a33b4005800719d200bc00f807b102633ac33e8ccf172e0acc4af802116aa01ac52b40a58ab60292078c8310ab6096c44885810ad6090203dc94319da001c674800b19d6204c33e8ccf00de080c39586c10cde) (ReplayFast.packedGroup 6 0x1e7445e84ff0662333c308883880331d8c00c40218ec6054200fc00b0cce006e5af898f13fe1bb200cc66107fd002e003800b005233b4674801b003e009c0058029000e0064676814502f614b416381bf007a048200fcced19d232ec2fa814106c605ec16388130a5a05143c782bb09e203e4667805705ea05cc19e832702fa3c6429583be8037002c676801f0036121c428401b803200a4676800b19d2006c0038021003e122c4098ccf16ca29cc1b180230272022435f88e10b0a25040208b5510f22ab45518a9a8047007c00584df0016001c6748551003200a41b1801b19da008400f848b090e204c6678b651a5e071c7e4866f00de05cc1078a7302721afc64486f711c221e452b85850906316c5708aad1546257c4a3895d1282231c24f89b117ae19140e78686803f0064539801f16aa00944a18ce900520f1474f83991ef2038c79383230dfa265400f846d04663acc356803307860ef47258333058a3e2c82b8ced001600b47798f07005e435c0038551190a11ac2338b55004624348b0801900360084539850d02721afc7dc858515b20b0416580350ce609fc2cf84190b6a3e3444e88a115fe412c47d823d0cfe2abc25f403399da33a40058029000e008c2a88fc9003e11b45aa890d0032006c1b1866f190a29cc35f86f714ae1b144a3895d1a862b9457089b1032e2d7c5be8bdc803f001c674800b0aa200a4676890d10a2001c0058019005233a4010802300660d8c044843f0052002c1ca839b003d00ce003800b005233a42a88ced121a21446748029000e002c2a883630e66008c02080290032001c0058021011100b67938e9f04661ab46d58fb90271008e0038ce9001615440148ced121a458400c802114e6204c1b18e9f07323de40718f2706461bf41e2850d20ae284c07b8d2b199e015c1578e891d660cf440a867d10be08cc35680a1190a010c46290971de620cc2f0867f214200cc57f402194e633b440980210bd612242cc8a7319d2204c2a8866f00e201bc1fb8583102a324c2db85b1199e04e42c282c1059600d40118b5508ce295c66985290ce607046a1402399d20d8c01b88171e3100860108b55004a33a4676881314e612242cc876903920084235846716aa17ac2a88c851f920f041d0802d02721afc2c28ad905820b2c01a8223134219cc20c402199d207242f583630aa20ebc23289a7067a322448c803708860fac1c48366803700a40058ce9000e1544011801b16aa0114010805319d200a40058ced008a122c00388130036015c5aa801906c619441c88cd7190a2fac5398a25197617d4101820f0b0a2504264825310063d7c188405389be3f22022cced19d2002c01480071026006c02b846b16aa00645398551008a001c005802900362d5401180218cde0082022c04519d233b41c783851a6e139c01a878e808b3f24012402192ae295a00dcce9005233b40058007197217d440983630aa2006c2458ccf087e137c415401b99d200a4676800b000e32e42fa881306c61544022800719d2002c2a8802919da24348b088130bea32e401b83c520ae3a7c1cc8f7901c63c9c1918cbb1f720abc42f86fd1d120064381801b004608cc75980a11de63c1c35690d714e60d8c286912700de01a41d390ad212e219c41989d90cfe00848508aff190a00cc21f83950736007c2664045875e119419e8ccf00830e2c21f4033846600a4676800b19d2001c40983631e4e00642a88f791d3e1b8c6678113067a0c9c4a08733077a0e3c7258d3711420ecc26984d7113a3e341758041102200cc137402399d232e42fa836300e211b4491863108ca0e1c1c084df003f135469b401b805233b40058ce91976329465685f5003229cc003881306c615442cc848904ee30ec3b4804516aa119c235805300ae161416082cb0ce6006c0058ce919da001c0148813008a11ac2338019005a051c6768ce914e617d46568ca5197609dc409804516aa119c2358053187615445f5801f19da12244098385071e128469b8ccf09ce015200fc0231f92333c4d38585093a2b4c61586bb0639006e41383a1003e088c00d8fc919a6268420c834280af333c217881480ab00d42c2405389121664409866f00de0fdc2c188150b62333c35f8a570b0a0ff44a387a319a501166748cb90bea0d8c01b83f700de03ec66b84650712110a01bc8150da500d6160862c805b33b42448599104e00dc27284e719a500ae1028c6f0f561d62014c139000e00d40bd8197032635040ca8fb900522144016865100322fac0e88053000e002c00c8ced102632242fb802d14e619445f581d11662033c2c28aeb008a30ac73a81c3093e257415b89d10c3200ac5b68c5f18b1014e08c89d103862baa016c5f5195a3294015c00719d233b4017801914e6002c40985510bee1afc015865117d607441fb8aeb1506070c17e837711860ff2015caeb0d7e32242fb8a730ca22fac0e88b311506070c24f82fd06ee274435286c50e622ac43174029800e00d40bd80190ca22fac0e8819522c2065c6958c85005a00a40038ce919da3294656905720823a7c11980f71d660284824905f07323de40718f2706461bf4744800b1026333c33e9097060a34ac01790d7005a265442b8f8b1bc22c0400c8b310dc635345f5850d0cfe4284741906d089600aa01ac139006a250c003801900a6)) (q (ReplayFast.packedGroup 6 0x17d4016c9c90fc21f9c4644029805200dc0148ce9138600b46fb805b00b100b60148ce9138625e4604871110f632244ab885300ae168c49e820b167a36f4016403799d2270c21387cb133e0102016c87b0eea0d3c46b85be805300b4328893b00161c4422589730fa22fac1688a43109a109c5c88ddd0a5e00a459684c100e21fe43dc8633195a1a8c35a85cd0e1623d436c402d99da00b42138b910a2e009c6428189180203ec07c85c5007e08141298634805b109c60086130b85008e33e815c803302e443d80368017002c0168cba8017001c0168c3f001600646768c3b008a196c5c88c010f4e008c5c140458032001c0168c4319d616944c38b91084e1a3a011c42713461a3a00ccced0046001c00c800b005a30ec62180450046001c0168f5119d60f74621801906e62fac328893b18762f445e7802900e22ce431980fd00ab0154705404599d2194449d84271ea22d3c675865b134a1a6c1fd8045138a1d2c5db8bff034e11c202ac6a304f9008e00c800b005a001c6768c4300aa18541ee85ed00460dcc65c856080ab28242d2402997d624ec4b480288033001c0168c3f003225cc21380259bba3c8200cc02d001617b46fb805f19da001c005802d0bda109c6568c3b188630c402e8d3f030e060c6b88b91004a196c00c80f9199e3264502821306521a141024019800e00b42f6842700ba05ec5c88c010fd225b44af8055040a1eb4420806300ba002c01685ed19da001c6188c43195a009432d8b91084e30ec2cb896d030634fc6b88055040a183c4d3818706ee006464c85ad138d018e29b87fa80bf33a44e1805880ab30044e582a0804b05ec3f4871119d6015401286a91662193432f86e316ee127c4b6893712be20ec0b5405d99da001c005802d084e30ec61f8c4318622e4402e86e301f603e464c80250cb60f74600803f040a08443078ccf140a27d202ec02d0bda3ec201fc2131346333c51b8b82804b13ec03d40199a7e1cac04a8243047e06aa005c02d000e00940058c3b188a00fc62285ed003100fe49d865111b21afc4668beb09c100660c48068801700940168bcf0016001c0168c3b188a015c02e400b805a32e4012800b005a17b4115803f19d5002e003802d188603740128c3b188a17b43888bb517a22f3c65c8cad00161afc0168025177a2f3c61d8c3f188a310c2f68007031201bc0318a0307ba0dcc00c864d0ec6017c012818900d5017e39b899316aa164200ccced0416009c4c6400b92e633b4521893b0ca23d440388ceb0c660f742cb8019128e017c59c800b1a2a382c50c86a30cb90096003802512760b440038025005a32e46768beb12e632b43888c3b188a310c2f680dd1ea2377467583dd0b2e255c00c400b8dc619e44bd800b19d101c60fa81e107cd017e7a88ceb1bba2fac328893b112e284402f8029056e29a457781c507cd00667a88ceb0d7e194449d88cf12e2237446b82ab0dde284450c807116721c2c319820b10d2345400c86e3115100960168cb9187631142f6800719da01cc07b896d12be0bcc17382f70c5202243f48d3f030613446b884890872023429985b1011e00944bc408f800e00b462285ed197201cc07b896d12be30ec179862900ae02243f484d119da060c69f8d71011a0bdc1738cad0e2230fc24485330b6203dc21c802519d2302413589b717c62cf44f18774804b03dc0798a05011e0092046c5f100a9022640c8073800e00b4622807312ae33b45c88d3f1886037461884f912d6081446f82130b32271c0a288b9047e02540bf4073800e00b462180dd187601cc5e68ddd01461afc45a881e80e733b403982be80f733ac2d286a9166226240994073800e00b42f68c45187601bc6568711188601cc244802d0bda001c6218c451876018c40e85b707ba165c35f806f195a1c443718d9d1a86195406081af12d6237446b82ab00f62cb441b8ce911f2280a03dc07b17c633ec59f8307043e1d541058aef01aa07a438e407b943228443bc864d05c6082c4f2841a80e701cc0448b2d0d7e1c3403886ef17c601ea044c0690416054a039c007005a310c6228c3b0d7e32b439c80730d7e1c441838071157601ee4f1887080e7389c438407183e207741f3406399d61aa4598806312b616bc4b586c880df18ec364406b805a17b403140698d9206ba031c6e31f6100a6328893b19e600a202fc89703d22a8202ecce9169e0b6202dc42719d2270c5c887cb133e1a3a02ccce9169e19b424b89790172097202bc6b711b621c202acceb16622612029cb5f08b1011667489a517fe3632021c87b190e131c380404192e6048a016c615005a00fe0038f50807b060c6b840378f62255c35940358bce33e40e98034805b00b4077837319d60f742f380070c1633b4213802f0ac2008c4b981b28047179c0c482c3004500d622882cf0b25008e0c485ab06e60f742f3815f091e2e942d98cf9059e008a019c58d0b1100b674b80068053082c351849e804b03dc2368ced091217ac1ee8597116e176422482e30a7a33e4293803f03da2772011c519026d007e5aa846d0451002e5a78a8d1461001e005800717fe32f44c78b5f152206a2003c00b1afe002c6ec8beb000e1f4470c40078016001c00f866719d6322435f8bbd17a233b42438dd9169e16a42fa8813134a0c3c30387af01461cb40a384ed0f36) (ReplayFast.packedGroup 6 0x29b41e58ced066212241dd8c890239007e1098b15161e2c6c58c8c8509fa0fe405d89cf003e1f942e0875313e624945fd86d119b2285c01d402b8b82081c03081430c4e32244a58287119e1af4015402d8cbe295a00dcceb0652157a003c00700170054005801b19da1a64016401b806633a4042801a806700cc00a800b005a0562019cced190a002c00a83650a362d7c520802d1f8a17bc2498491199e00d449d865100823e6c3fc8033176a2f4440088bf04c1008e64985bb00a5007e65b801e803300642f585ef004500a667583f10e322dda00cc029003233ac2824029803203b430a804f0b35006601f805901da18540278019059a00a42e787ef0fa20ae44af805719d6319401b865f180213247de80d70cf2189202cc87b1b61015e07687d113b63b1c02accb91391013e0278ceb1722023a027c61500320b3407684530f2e29044bd83db07be271c15a831914a5006600c85cf020900866008fae803315042e787d118022b1c5f589ad0192173c07680190b9e0e0a00cc7f710f62d7c64887b10fa2255c00c8ca1004237c47b4403f991221ec35f803e809b28b46604047964227043fa4037806e24d44c2404596821baa021c6b7119500de01b8cea800b00144fb403f817602dc056895700e500f632789ae806f2c844b2402d805e00dc0168e96806f3a5c675887d0f62005401b803d19d20a742828062806f21f400a85ef1802002c72c89571e5633a4676843114e612aa016c02d16be002c00a836b0bde0c2c2138089006e1b8c36e85f90ebe2d541ed8b7f007e0ac46764037801602245af8c85002a0dac2f7830b180233b419785a9006e011400580150bde0224676851b06d60c2c02181450b8a15d2022c93b0fa210cc32880451526345428981850c65011649d8b5f190a00546f988a30c662ed402a402d801600541b585ef061612f4680807b0df203ec252860d0b5600b449d818d008900f600a8d3b007900de005801506ca0c2c01b805a808700540c4800b089e0d9402140458ca2059a016c00b0f9e119c1ee800b002a0dac2918189121e00b2021c04701f6262c3db83a5009d00f600a893b0fa233ac04680f70bd2002c1b2846d068233b42478c010d5207ac0808334806b33ac43e4033802a002c0a085ef093100b62f382c3006600d2014c03d12fd00866488f3f19420d3a00ac015000d007e5a183f4802b182c00a843714820f7400a8c2d14be0c745638cf5003e20345af401f802a30b452f83a3193610dc5208ced003e32a4322893b1692165c0058552803f00546168a5f1936002c322831d074610dc6768ac719ea24ec52084da802b10dc0058c91002a03dc00f8b5f10f62b1c01085f51146248454882a50bba33a2010c015086e007c014800b089e18c46748b5f19da03dc0108b4f19d22b1c6768c91134a2ffc49d802d07c21fc407482d1045100b65af8ce91caa002c227843d11020c54246866b0a5e09841a6823103f500a600f887b16be005407b8c91086e002c67680290bea2484152802119d100a60058437002a113c3188ce9169e10dc005844f002a18c467489a517fe33b4296832f16be324402287b11caa0d3c276813b00ba0ddc33a87c903ee255c47b402180ae395200fc01501ee10dc005844f07ba17ac320806908820ddc6748ced0b2e2d7c04c8ced19d22ffc5aa89a51922002c6218095003e122402f85c7104e08c46aa4015802a0084011c5f50059008621b800b00420d8c00a887b16be1afc648844f00862d5459f8b53088a0f84490826113aa32940118d770a2a1f4446b88b3136209ea011c437001600841b1804316aa17e43718ced004600a2021c4270d7e32442008c9b158e19e402c402996be30044ab8b7b0051008e00580231d2d008667486bf169e02142138c910802326a00ac43719da008400583dd089e17ac1a28363061625ec37188ef16aa165c19786bf1922109c200801500160f7422785eb12f61b8c4778b550ec6164200ac043193214b4208804d0406175c00a404392762b1c64d831d0c8a01c468a8d8117d61d840da85d4804310dc67685eb19d22d3c010800b089e0f7467489a5169e02845ff86bf19222d7c21380f50cb6010c6bf8ad504162bcc6c040a18d7e3244267800a8043002c33086c7004102665ff8b5f1a4902263098088812b116411440459d462d7c0058ce91bee17d44518a8d1522094c2be871f0aee22143ad80450601023e6428b5f09921f0a044c4271d3101c602f8c8514e624ec3548f5f1e5601c417486e30cf2192c4d18089093d0236005847881132ccc7a340719e5601c203dc5bb10c63b04185889e80e7389c10587a511a901c649d805f05f10066055801880df02c405d8ade802b004400a836880d7003407340698bd61362031c5e905da16ec07b814f057208bc24d405f90f6236416a405d99d23024227880f0cda011c4e183ab14aa262a02dcb7f0561008e1b1830b089e008c007818701f6011c1e685f9074a262a02cc665054d015e64487f90082302443d8c890ff21d6c5468a9104a615f44e981bd008b051c0fd4037864a00da020ca93150e1d7a016cb5f005900fe6008c850c261f4429782051be6268c200869b0e821dc2014c9570051002e003860b001500de1ed83708017002c0034029990a21ec3d886bf1aee3ba446c8f6880172d7c01485ef0016))) (q (q (ReplayFast.packedGroup 6 0x3c2f58019000221dc1648f59140a1bd41b64001801e008400083730bd61cfc6758a7308da130c07b801d1b861f4c64480df1aa2007c42387a50a9a205a00fc00f0bd60004010837300ea118c00c873f19d629cc07b801d082a370c0ce819b003e32246a882c900522b9c35b878b134e00ac61c86cf051500ae6758ae710e6055c38a87c70122229a014c5eb0042123c00780f7003a0004261846106e601d42268463082a0bdc17386d7005216c422d8a3d139a259c19888968053003c00f802101be17ac07b8d51003a370c3e9841505ce0bdc00084c308c21cfc1b9807509a217ac2478c890dae30e444a8c49112200ec01487b11802385a014c44d08c6123c2d8845b147a2fac20e83311a6d000601085eb01ee037c6a88ce9000200a42c0866b0e7500a600f8021003a33a4607801901be370c3e985eb01ee35446748a511912003c1648cc1005233ac2298239169e288443989b6805332245398b4f1369009e0b1888718123304022401d801e17ac00c8021091e007c4468c8901ee037c6a88599059200a461b8c33003a21cc3e680350986118439f837319d600cc0238037042a00e4013854307662fac01e8e5b028e0b7c484879d06b21514497802a80733004112403799d601bc105403599d200a46198c31078d00ce3d288e911a1007600785eb003200840148c37003e03dc06f8d510b320b2411c8ef10e2a0a7c67587cd003a027c2618033006a212c327826c806b33ac5908d6f111a082c35b851e803b33a45a78039003a06dc026863e806722344ef4029801e17ac00c8021003e223464480f701be35442cc82c9006a1f3401f800f0bd6008400f888d1912037c439802908a61cfc6748643169e288416c4029803e003c2f580190042322406f888d10e600d43e680f71aa216641648ceb14e61d4c01484c3197e00cc05680b10c9e00dc020864f109632244468a73197e31643e6848f0b320cc4554813f1212306c2a2825a808311ec11a81470b4e0d743008ba9124e15fc36840378c9e212c5bb809f046a051c136403399d62c8443980330c46262410088f1041500a66758a73191222344398d5119d2190c0148ce919d63224446855d006500a601b80290bf900fe11c8715053e33ac04f8a730ea62ddc5738ae515c22b8c1888807124e00e467484c3007e277c1f8403f8f9a193c01e860112c22ea418681a480732b9c57183110f9a190c1f885a70cc60c2201bcce90ab900d600c8021091e0b2416b851d1d5e33ac2e98a7316620272019cae3040223c41f84021801e03dc2f58020803f003c07b85eb0042003c2f58f950116019c3c4859903121d4406f819d05ba1f4c36f82130d02006c00f80190bd6019c3a985b90dbe003c07b85a1169e15dc30382050a5e1ac42538ae306220b4c48988fd12a6141c403822108d2255200fcce90986007c65f8b210c3900865af8160801f17ac07b83e907d6003c5cb8d510b1e00842f580f707d20fac007816480430fa41f5800f00fd00764a58a51006d003e1f58033001e00e4251801d1cf633b200ec5eb01ee00641648dc313fa257c179803300720fac00784a3026a00fc01a801d0f661f9422b804f00822d5421f8b41004101062f580f700320b246e189fd12be0bcc019803907d6003c2518135007e00d400e87e50082010a027cdc30fca0b6c021cce908da0082020c3ed07ba33ac4258847006f26d4644401d8f661f9422b821107ba33ac08f804b003a302452882db1a5a01f40ad884f01d237b421f866f0cd62d5404183d7040900d65f5801905920f74675803300720fac00784a3006a0104598803680830cc467685991eb204f41da40378bd603dc4fe82f3007e0104604804312be370c4e187e5035a0f7467583ed14a200da021c041006a00fc1f58033001e00e425185eb003203dc4fe82f312be0f7467583ed059211b43e88c0913861dfc0218ced0b323d6409e83b30f3a2fac4454043949a289c5118a2b036e2b9c3384041806a00fc1f58033001e00e425185eb003203dc4fe895f059233a423687d1004333a409a8ced0b323d6409e8e7b0766081c3d9879d021e00842324035842a370c644888d008200d46764041803217ac3c48dc3111a15c46448215007e00cc00780f713fa257c1ee8ceb07d60fb41f482c919d211b43bf8ced027a078c3a7809f10e63db44a74035807e0fac019800f0072128c00c85eb0f1203dc4fe895f07ba33ac1f683e9027a39ec3a787b30eb223a41008045006a265c17d8b33087d00fe01985eb01ee27f417987891b86084476789f119d2000415140398bd603dc4fe82f30f12370c76780391c1e33a44f840398bd61e2407b89fd05e6370c767803908da17ac3c480f713fa0bcc6e1803312be0f7467583eb07da0fa43bf858f007e30043f28c22807f32443d8803519d900e612a8ce8806b003c00c82c90b3204f40f18627013e35bc4a78201008500ce2f580f713fa0bcc3c4895f1b860f7467583eb07d20fdc10681fd00720fac0198a0506fa33a4329403383fa0fdc2f5801901ee27f43c4895f07ba33ac1f583e90592045c5f580330bd603dc4fe83f7022e2fac17987d103fa257c1ee8ceb07d60fa452880350fa229446048cc107ba33ac1f6806d006f05e4644403581ca195c4bb83fb0bf500ce674846d00da1dfc07284650cae25dc5078a651cda) (ReplayFast.packedGroup 5 0x1f0200ec01d0c6d00060008a52804b000451d4005800a1cca00aca731e9e10cc37f4003802a008c000832b01da0b240058c890f62300401585f5194a32b401a87d10572257c42089f900062244051814714e6091434a88ff19da0a7c11a8843048e027c28a877b0dcd000e0118001065600ac01a801501da17d43e882c90572257c60087b1108232b4652802d004a2a0412285150d72000a012cb5f004900b60118001065600ac01a8895006639a2015c023000232245af8c0109061d3444888950fce39a2011c02301dd00a6164802a803733ac1ed801a8047005465d82c919da33ac2fa809b005616a465c80ed08a6008c00a8cbb1125008e3298ce90fee25ec40583db041a0dd418b8023020a3004150802d082a00a41234035802a224a016cc8912ae1afc37b841b039e00b410585810d3d00ce04980870af500ae00589be8053002c2234027801628d2011cb55162610fa00ccb7f145d002e00c800a804300045398a5312f9007e35a8ae70d89007627c8d34801f356438a40098fa61f3415a4001801e000442d400395c22cfc1fe4001803e001c00c8ced0b32002407685eb0fa210544af800305920004239801d14e6041a00fcced000e006400e82c9001e1f442398009000629cc5988d6f19da1664225824b127e007a00ec01d000e00646768599001e03b42f587d105922d640ec81451ae2281408480550879007e5f582a10dd220ec5bb401d800e03b42f582ff0fa210544af800101890026004800f139a30041504009800e114c1ee80ed0bd60bfc3e8841512be00041d64003801e001c00c82c90bd633ac1ee859d19aa114c04d80a900f2051c206833100a204c410380090216012c0248003086a370c17f8077033e1f4c0d0842b02961c6c0a488970036078c1bb89cd00d50026004800700320ea2004c00700320b2467580a90b3a0f74229809b081a014403c8131040e049409382150472068c07680010bd6218c0178ec7088233a400483d908ee0a441cb84250b9623a4011828e801f003c00380ed00020962007c007001e08b412f8615000e007409c891e803b17ac0008007001e0dcc35f801d19da123c07687970dae324c1168d51003e1b845a28c95090a1c3c5008c22803f17ac000800706e60074676848f003203b43cb86d7192608b42cc8ec712f61bd4675810916aa19440a38a250836202200ec7070e26164464a881a801f001c17f81388003001c676800f01ee17ac00e8ce90042037c6a88c89003e00043e880268003006400082c9012e0074674802101be17ac07b8d51001e1664028876b042e270c3e88beb14a2101200fca510c861fa46e1401d88da)) (q (ReplayFast.packedGroup 4 0x8240fc8db080031854676800d005e001c00c800306e6000400982c901da009c2f78a2f057a00240ce895f101633ac539850b0016027c0488011005e001c6428f4f0006300408285010a1200542a783f116aa399424080cd01a623fc04080050f69002e0178007001a006400183730002002c51782c901da0af417785ef05ba36ec009819d101633ac6428a7312be00247a78715001e0de429c801f020a0ba2000c001004233aa000c00700060dcc229800109220f6c194833f190a026c2d48017082629cc4dc40018042001c017800d0006006c075800106e6002c164800719d616a4140809b004626fc48d8065074e089a000c0010037001c04d80288003001c1968453013616a42af834b15260e9c1a9820d0b82000200cc007001a1b0c00140178036001a008c0070031003e007800d800600744ab800d0022005c3d8855a803b00bc00385ef01da007465e8ce9004a004c4058ceb0056001c00e802501da17bc3c0402b806613e41788e68802f001c44680188027001c0098017003100762b3802d000e17bc01a8ce90136114c0768a93150e089c4cc802b15222a3400e8037082a006408888aa803b001c67485ef003a143c68540378d4e08443d5837d08121b044554035950e001c07687f70bde00b653980228057001c008801706f6) (ReplayFast.packedGroup 0 0x7))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 24, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x40890008020000080a000a000000000000000084000000824000000000000, 0x80890008020000080a000a000000000000000084000000824000000000000, 0x8000800000008080008000000000000000000000000828000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40890008020000080a000a000000000000000084000000824000000000000, 0x80890008020000080a000a000000000000000084000000824000000000000, 0x8000800000008080008000000000000000000000000828000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 24
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40890008020000080a000a000000000000000084000000824000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40890008020000080a000a000000000000000084000000824000000000000 (by simp)
  refine peel_all [50, 53, 59, 86, 91, 157, 159, 173, 175, 183, 205, 215, 228, 231, 235, 242] 0x40890008020000080a000a000000000000000084000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80890008020000080a000a000000000000000084000000824000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80890008020000080a000a000000000000000084000000824000000000000 (by simp)
  refine peel_all [50, 53, 59, 86, 91, 157, 159, 173, 175, 183, 205, 215, 228, 231, 235, 243] 0x80890008020000080a000a000000000000000084000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800000008080008000000000000000000000000828000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000800000008080008000000000000000000000000828000000000000 (by simp)
  refine peel_all [51, 53, 59, 159, 175, 183, 215, 231] 0x8000800000008080008000000000000000000000000828000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
