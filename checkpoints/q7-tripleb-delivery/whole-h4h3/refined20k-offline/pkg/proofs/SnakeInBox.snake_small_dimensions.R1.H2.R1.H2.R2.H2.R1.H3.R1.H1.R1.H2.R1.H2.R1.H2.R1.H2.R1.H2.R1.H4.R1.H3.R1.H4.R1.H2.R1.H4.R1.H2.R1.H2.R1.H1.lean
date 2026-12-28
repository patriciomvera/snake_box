import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe61ac31823) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8d9)) (.fork (leaf 0x13225c4a889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d88d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a22c448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c457831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b5)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b452825) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xda1a432845) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf21a432829) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021c437831) (leaf 0x11b806))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63857)) (.fork (leaf 0x15226444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x202384688a1)) (.fork (leaf 0x1422644a889) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10e1e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xf61dc39863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a625c49883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12222408809)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1776e75cc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5602c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45582b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e470881)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744681d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043f841) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x112a23)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19231c62889)) (.fork (leaf 0xee1d439833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc51833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x120890))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644b889) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16625449883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x87)) (.fork (leaf 0x10e1b1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b9)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x14624c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee15c1b817)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc70881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432849) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b63346588b)) (.fork (leaf 0xf61cc31833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1131c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21b435865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc568ab) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0xda1942682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1cc31833) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a62cc49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d81b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x11318f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15224444809) (leaf 0x12789e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2bc5582f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1d432825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x20238460881)) (.fork (leaf 0x1e22c457891) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1548f8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b232463889)) (.fork (leaf 0xf61d439863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16228448889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141df)) (.fork (leaf 0x114197) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422644b889) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b232462889)) (.fork (leaf 0xea1cc31833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434859) (leaf 0x123816))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62ec578ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11a804))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b7)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0xda19426845))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc2b837) (leaf 0x122814))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21e434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5588f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x153876)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1a433827) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x124818))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1c7)) (.fork (leaf 0x1021c434831) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x118a2f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e29c4782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a432829) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629451883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16626c49883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x152874)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d81b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4e891) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11218f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x13224444809) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea19422825) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457831) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x10c169) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc5388f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe618c29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623445883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d432855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x111197) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xda19431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33857) (leaf 0x121892))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d22e454889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c631461883)) (.fork (leaf 0xe21b42682d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e26c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439833) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10e1c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x4f01e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x18624c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5588f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432845) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0x129822))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f861) (leaf 0x12681c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5582f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3986b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1181c7)) (.fork (leaf 0xf61dc3a873) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x120810))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2b45588b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744888d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c6989b)) (.fork (leaf 0x12223c46889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6704e)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d439865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc48831) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b3)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b857)) (.fork (leaf 0x12622c41803) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c45788f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xf61d439853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f81f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1181df)) (.fork (leaf 0x117197) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ad217fc2ff175d0f6e1308524846708cc5d643d9912e23e21ebc2c3057a084a1cdc2cb07350f36376877a8797089c36b87150da50f1e11381f90dde1b4a1e2c233181208b21e0c37f06f6086a1dfc3bf177a07840e8877c877f07540f3877c877b0fa427643b38a2213821d0c97d07410cce198833304250eb65a088ad14f6297a1d1c19f12a20e864c0821c87370b1c10943998f0a31843bf4397967613a21cac51309c10e4e2708369865a0cac109419f976225340cf895086470c8c190821286cf0c0c184821a86cb417483642af855e3aea1b1c2af1d710d861578eb686bf0abc75a435b855e3aca137c26f1b9d0d5e1378dcc86ab09bc6e5434784de37221a2c26f1b8d09d613a8dc0867b09d46df433b84ea36f219bc2751b750ca613a8db884f309e46d142f584f23682179c2791b3d0bc613c8d9c85df09e46cd42ed8016364a175c2991a790ba614c8d3a85cf0a6469c42e5853234da16cc2771a3509fe13f8d0a85af09fc6844287850e33f2150c28719f509ce67682a104e6337a15cc2a119b50ade3738782856b1e2436d87488567088c2ec89210b9d0ac67668ecf054f0a9c5d742af9d5e000475842ad9b4a1b846d342ab9026205440b8819043a242c4878bbe8527344c68a827b8bc62eaa13ccd97044e366213acdb50de636da138cda517f2369a0c3cdd11ba6061c3898ba884df370c1248dc484cb360c6c08bf31aad03f66b580fc8017002c6be8d6b04ce002c14a82991afa09946968d3d1a9e002c14c82771afa09946bf8d631aca355c6a58d3b055634aa133cd4117de350a132cd6b1a462f8c692400b855a09bc14c8d3f052a34c41498d2104fe344413d826704e209d413c8265001641ac8348ca08017002c657426584ca32f213cc279198d09d613a8cd484e309c4672426784ce33d213dc27b1a0509be14c829504ee09fc1438d531aaa350c69e8d2d1a5e349468e8d0b19fa0abc139826f19ba337c66c8ccd01ce332a157cced19d21a02156c299052a09dc6b38d691aae0aa46a78d3d1a5e0aae68d8d1317ba3452154cd571a822fac6a142a1854233241108cca854309bc66642999a66090469a429584ee0a4c68f4277852a0a6413b827304de33bc6788ce919ba337c66c8ccd01c6332a14cc28719fd0a5613f8d0c85270a4c143827b1a010a4e13f8d0e850f33dc0018cf884ff34141118d0684f7099c13b8cf284cf09c41338ce284e309d41388cd284eb09e413a8cc484f309e413d906920ce327a13dc00b195909e61328cba84ef099c1398ce084cf09c41338cd084e309d41388cc284eb09d413b906720ca327213bc00b195509d61328cb884e7099c1378cce84cf09c41338cc084e309c4139906520c6326a139c00b195109c61328cb684df099c65f826f04e2418482f8c9684e3002c652426f84ca32ca133c26704de418c8308c9884df002c6534267996a09965d18cb080172e7c6514009801230ec0054263801230e40054261801230dc0054253801230d4005424b801230a400540078012303c0054005800a2f3c0034249800a2f340034241800a2f2c0034003800a2f24003400180022f1c001422780022f14001422380022f0c001422180022f04001421d974a2e845dd421b97462e7c5dc421997422e945db4213973e2e8c5da4211971e002a107cb890015082e5c3800a84032e1400541ff96ca002a0fecb63001507ce5af800a83df2d7400541cd95e2002a0e3caed00150716502800a8383280c00541bd9196001a0ddc8c9000d068e463800683432314003419f9186001a0cec8c1000d066e45f8006833322f400341979176001a0b9c8b9000d05c6447800282df222c001416d9112000a0b5c881000505a643d800a82bb21e4005415990ee002a0abc707000d05263828006828f1c0c00341458e02001a0a1c6ff000d050637e8006827f1bec003413d8df2001a09dc6f7000d04e637a8006826f1b3400141318d92000a097c613000d04b630880068253183c00341278c1a001a092c60b000d048e30380068243181400341198c06001a08bc601000d04562e680028227172400141118b82001a087c5bf000d04262de8006820316ec00340ff8b72001a07dc5b7000d03de2da800681e716cc00340f18b62001a077c5af000d03b62bf800281d315ec00140e78af2000a071c57700050386003857500090336003857300090326003857100090316003856f00090306003856d000902be003856b000902ae0018569000102a600185650001029e00185630001029600185610001028e001855f0001028600485590015027e00485570015027600485550015026e00485530015024e2a78008811b1534004408989620022043c4ab001102161ef800881070ae4002407d856a001203bc2b1000901ce155800480e30aa4002406f84f20002036c273001101ae138800880d309bc004406782e20012032c16f0009018e0a4800080c305140004055827e0002028c0a7000900ce0518004806301dc000402f80e60012016c06f000900ae0198000805300c40004027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd261a48bb08c8f0004448425384a62be22a3c2630a8d191641b8bac8c8720cc5d6461584821852320c953176118fe4a78bb084fb000413e462b92a22ec230bc24b1415184e113814a86970d2c5d8434d869a2ec21a8c35117610f9612583e48c230924384460f844601e2306c22100690aee00282ba896b094c25a41af835e2ea20d4c1a9175101d60018074834b06945d441ab83562ea20d6c1ad1751182e11386d285f30be45d746098e8e2ea2303c743175118161318b8a86030c045d742f785ee2eba004c0091725180e41c8bac8c031f745d544e389c62eca2ffc22f175908c61188bac878b0f145d645cf8446173a2e3c83b1759166e41a8bac8aa320c45d642f380121542173cba90e222b343a34287844e1ee437586d2809b01342cd8ba8816f0bcc05b8d8b1b02360c35842679a8218e46a140b78b8e0b9c6b5826705ce35ac2e380b7050e35746a282e50ae20a4c16b82a10afe0ae466b8bd319b1099e6ab8d5b04ce0a1a05bcd41016e350a2fecbad106631a441b41a7834e2ea2167c2cf05aa084a2fdc8410bc219a22fcc9bb18fe27022f8ce050f22381a1f9c3f3042517963c482b68bc70e6409d878d0439174e4c68995177d173656f85cb95723204558457f8afe33aa173c2e71ae913e627c90308b9313e481745c785ce35da149c2931a2d15c62b88d268b8b2eac2ef85c28b072ac455a851f11ce160a2e1cbab102e1f822e0c49f09262ef22dfd00b15c24032185cf1f06163c822dece57103639622ddcbab102a1b6c3f245b99ee2260c7b945b791ba0b444de45b58f3e079410e8005043516ce74a886f1d2516c67328e57181639622d7c98f177d16b61b484b706d516ae431883087670ecc5d9417b893605ec23945a991ae169e2c688f88b0b1c5438d82188b032eb411d850684572eb411d822b062707dc0fa821285fb1bc43bd42ed807e069a174c2fd175d0b66395872d04310aa61f7847b08410a661108582852b1c9c38f821884f32eac3f28c5d0fc109de3748815101109d6490891d043109c61be8379177909be78f83131e4103f64df8c851375002e138858104de09d413f8db304f20ba416c800b04ee0a5414c8d931b0236546a082a901fa350c6c1863f1a2903f668d8d2f01fa350c6c18d250ce103f669e8d2b1a7635446b180fd1af10b6616c8d4b05da09946af42e985da09941748d631af6002c6ca4581830e3772138cdf11bde16046ef82711bc1160613f8daf067a0d5c17ac1871bb509fe17a858105ce35ec13f82e91ac916066c882e71aea35ac6c78d8317ea3602173c27f1ac2357c154828784e6351a13fc27305b23532139c2e70b02161413f82870afe09ca2c2c2931a3116062b88d288aff33a42d28ce68afb3a840038ea28af73b6c0028edc8af33ba446e8eea8aef3e841ea8fa28aeb4004567900289f32ecc81684f9205515ce8268263209d0bae82a800920ad0ba616c8d5105d615c414a8d2c85b30ba42b9829305b115ce2b88d2a830f37440c38bad0e5e374a2b8cd230bee34922b7c8d513ae162c47c456d8482086a2b5c29d059e09f22b4c6e70f01159e27c84ea889b3f942268fe68acb18642c485828ac7152430b861904310f361e682188ac3252c5d8455f8fb62eaa09dc77b02761dfa2aec8670dd61dea2adcf711ee6134c4cb8bb0841f213c107842c8ab32acc6358aba89cf139c5d9407386d601cc1b84557942e286410c45558e8a2ea22a9c05b05ed04e609c81410ef9152634f85490a9f1aac10e454d817202ec109440188020ffc109454b9212244c10e45498d3e046434d4545929a2ec22a1c6bd0d7e2efa29bca7114da29ac537821d0d6e1ae45df45319fca29cc7f3452987420db4293c99313320872292ca211561148e2238153084914865d6825b08d305dc1e2445b863211a2219c6c30d8a2efa1f1c8cf043100f653e8a77177d00ee3c18c430f0100e653a8a7b177d00de01c8ba9007600dc01e800304422b34219845b07c62eaa28fca1f143a086217dc2fb175d14767058e208a3719d4341866a8a33225c4a94515975a1c3441d450d92aa2ec2284c3e908fd141e1158bac88a7114c5de44df8ce61a0433344cf920a133a26ed01504a6405a26ccc07045510e65d682550871135e1f784ea89a73dc41c08f7289a33f947f38a8115060872267c6af1415132e10e889d12a9131e18c84e687c7275c2ed83e289831c4455b44bb9e863d62259cfad04963eba255d037095512c61fc84e0895f308c27444ad87de138a130c261208112ae130903e869f0d3c5d8449d94da29ac5df43d587aa2eba244c61d0ccd120e46988f888ff13dc275413782e204da23bc4770d410f8e2ea83e288ef310c35141f983f22eac238c815101d11be3748815100d11ae30b85ce88d313dc272445f8a7214f4222445b93ae10cc216434f869a30541a744598f161e0a228c78b0f1e2efa224cfe508923f9a225cba90ebe1d9c3a24261a076098481e444593ae18744fb88d3137d110e34d8c510d391106311866488732eb40f68228886f1c4455e443390962eaa094c12902860872218c77b18ca1df2216c66518a2198a215c84b1755109e096821c87c72ea41f086d70db6086410e88cf112623e21f0cba90e8631943a04137826e08621efc1bd043908b61168bac87470e8c5d8422984522eb21eecb7d11a6) (ReplayFast.packedGroup 6 0x1c3c10c47e59c6e392a3f1c593159a23ec63b88fc8fc317642e747a38db61802087c59111f61e8c08787df988a19aa3eecbad04522ff42ff45878b0e0a620abc6e5102a203209fc157027e20323edc6a5189a1a7a265cac51142040647c810112010e8e5d883a30742177c26547d98b221aac33547d58742087444e86408fa31aa42f586a08f9711f40bd47c59762228459c85448f87124423947c193ca16543dc47bb8d5604a23dcc5e1109619923dbc7110e5216045d44239975a08e412783c48f6b24145df47ad8dca07e23d2c6f10bea2d4c402470d90861c3227fcb3b09fe2ec23d1c10f0202199a3c8c6a90bb619a228ac83f0a291dfe4e689db09391de6374880c8eef2afc55d470d8e1a20f20f7c1ef177d06be5d481a917ee06ba3bacbb1051a0dec1a847218b160a6238ec7210e3a08620c0c18104251dce2f4881d100d1dc62c682988edf2ec42ec8b391762228439e47698bba1aa433444718dd211c23b3cbb10bbe1934097862a8ecb17a440b8763901e318c405475f94de29c410e43f387e20fca3aecbb10e921d0c040834e82f30a0413e40bd807e02f40bc860c8ea30a8c13e45098a122eca3a7c15303591d2e142827c8e93073c0e983c082fb05dc0be8550848f08ec123864482c7058c309474787fa0fec1094745834a2fec0d34743839e074c10d44ed87ee13dc27647418c5e173a0b8c17102da297239fcf7d1efe134c7b28f471ea11cf65d889cf0a891b465d6870d107e180a363cfc71fad0d7e7de8f9906bd1b167ba8f868d873d347b046c19e4a3cea35dc2b11e1d1a7677d8f0e8afb3bec78a45798afa15e2348ce5d1ce51a3e72e8e788d13133c72345b59c66391a2d9ce331c990d161a28e20830f061c6fe45af9bca37f22bdc1871bed15d66f28df68ae70d6c3638f7686b70cdc3628f62866f0cdc3618f4e866f0b5c3608f3c85af0b5c2d98f2685af0ac42bd8f1085630ac416b833706b63b12158c2b11df90b5e2b982d70d763a2a2b9c5730d3a39d22b9c4f90d22397a27cc4cf0d1e3922267c4cf0d1238d2267c3450b5e388a1a2c329068a3832194c187065237e20c3c2ef030e379a01ac00f001a088402d83d70069092e4f0824b099d01e611180b900fe07ac03c426d8f2e07742da426b84da09aa139c2730da10a861398d71054215d46c442ef84e60bbc2b98d7289bb137427c46cd89ba1b32364c6c90d991cee7f18ff28e733f847f947379fc63fc2399cfe11fe11cbe7e18fd28e5b3f0c7e8471b9f220d8a38ccf6f1f051c567b68f828e273dbc7c047099eda3e02383cf431eb51c167a28f588e073c6c79847019e3a3cc237fcf1d1e651bf61aa8f06855f39fc15746fb9d020aba37cce551cd11bde7298e688deb395473546ed9c5238fa371ce2b1c81002e0058e188da7002c70b46d19ae20bba139c6d104e63522368cd451ab90bae82282ea86af410c175433da08a412217ad043209102de05b8e00857302dc6ff400b816e002c701427f857237a205bc6d105ea0d5c19e80b704fe36c2368c2b91bd91b3e15c8dea85d7411c1754261a072098227cd02909f11b3681384f88b9340942e446cba046172226ecfff09b91b267fe84dc8aff3fec2bf45779ff215fa2b8cff70ae10d8e7cf836286c33e741b044b39f3612cc2bb8fa6896712cc7d946c79ebe1b167a586c39e721b0679185b39e1a15ee1588ef886ab3b2c1aa43479d920d1a19dcec7067515e6761833685630d6c2bc857b1d820ac4768457b8af63b7a2bcc5791dd90abe74882ae85e33a3c17842e59d1a0b922bece8905ad0d6e35d835b0afa3a1c2d98e968afb15f475246bb9ce21a7672d86919c8a1a3e71886899c3e16be70483459bea0ca60c38de285df361c15041878aea061c1a283291b5236141774187830e37522bacd6f0ae735146ac429399b20a4a1b2ccd705250bae1b282eb0ae6414a175c2eb20b50d961b285750ae641422bac2eb20b1137626e90130aea402226ec4dd203915fe2bf90110aea401a2bfc4dd203515c62b8900f0aea40122b8c4dd20310d8e1b185771f550d8e2598fb686c30d842bb8fa886c312cc7da435f86be15dc7d2435f89663ec21aac35506be0ac476c435f8af63b9a1aac5791de90d1e1a3835505623b5a1aac57b1dc90d1e2bc8ef286770cec1a382b11da90d1e2bd8ee2867715e47784337866e0cec1588ed2867715ec77043378af23bba157c2af066e16cc74f43378afa3ab2178c36305e216cc74e42f18afa3aaa172c36105ca16cc74d42e58afa3aa216bc35f05ae16cc74c42d78afa3a9a15cc2b906aa02dc6d6833a8573061c6ec42a185420d1c19b82f11b550a860c38dd685270b942b8829305ae0a8415c857e87272ecc28783928ad73dc47b9855b0b5d15a65d681850b0113ae3c4856887db00042b5414b844e0fb40a8814a89af2ecc27b84d688b72ecc18c84f708b63024275456588b62eca2a1c2210ac914de5358a6d0a8614da235c22308d507e60f681f88d072b0456b8ab6856b0ad45d4426990de09a2197cbb3065e0e52338cd830d62360232fc37517c20dba32bc667188e19b2329c9bd18ae2712117cbad0a0e2ffc117465197561f9462487e289cb2ecc2758c0909c902b612080ac89d313a45d944e189c22eca327c4eb176519363f08baa8c971f7c5d546498fca2eaa003c00710fd))) (q (ReplayFast.packedGroup 6 0xd324fdc63d0c7608624fccbb1051a27da1b7c371182e0dba4fbcbb106a22f6c1a54879915e21e24f7ca6718c229824f3c09906e1278e001838b043514665d889cf0a312786001821c93bb22bc32349db89362eba4eac9d71379272656f88d311951b465d6885d0da126ee5d48155035526de48081010346087223ac4750f850e565d981ed0729246618a80bf079224624d4ce051c0e07740f2821a8d4702641b5454f8d52153a032c1a700ca06a234fc69f18961a8a4d2c9d7137d12b65d984f70959267e30f8668933b010c4adc183034d22de124821c8b7f16fc45b48bb8c36171a1b2c5bf12b60d947978f411e5222ea415c5bf12b60d9441548238b7e208a38dc95b0e350d7e1b2895b06bd15c62df85708967256c25946cf855a1b3a2bcc8490af10ac6156884905260ac478a433b90920cea1a3c849068d1bf642486fc85730ab415c427f855a09fa0c3c293055a061a05bc2ad016d0cde1498849055a0cdc7b046bb85260ab442486ba8d130ab4149868889f30ab414984f886b70a4c42482ad06b50b5e14982ad10920b5c79d457b85260ab42bd4345855a0a4c1a24329855a0a4c19442ef855a0a4c1774265855a0a4c13244cf855a0a4c2678e4c8ddb002c37646e380161b8a364c5bf0d9113762df84dc8d9b16fc366457f8b7e15fa2bbc5bf0aed1cbe1b2872e8e5b0d94396436192b60d821b1c95b1f260d8a4cdc3651f7d265e1b28fc09147188431282188523228c1488bb085470a8c1b549958316063410945ab8b562eb2119cbad04622fc411946198c321c9c3904825832606541094549818a16842a44821904a208410e498d902e09e24c4c96d07ca2ef24c3cba9047606140d349858c7e31dc31548df93a6237a164c385071a2ef2162c2c50592084a4c1cbad02fe16024c0cd830d6236024bfcbb11e92134c454497d975a063c4bdc255046125e65d485890c0f212c3034975975a095c05985fe92e70a4c15683290be214724b7c9d30c4e26f24b6c305060e2ef24b4cf0b175e3cb4797896786163c4c4b1cef71dfd25867948f2b06163bdc34e495984c21b2c255895892bf201c63788048f5f1ebc5d5495d902e17a4404453b8a762eca4aac3c9062a0daa369cac51575002e15686d312ba37cc42989550015257615c800a90a7222c6ef43659f7228847dd42ad9b4a369c1b282ad17550d960aa8ba885270a4c2cc8364909321244298bb092b73e5c4f48f9492b3412c175495584fe02da3eac7d51761254e31885ef0b9d25465d680b304b6216a4a7c0b30306240a0cec58d0b52067447d494d830a1dc624b84728c6b18d42d18770929717c46f049498dca1e5c3c1494783061a6a029cbb10bbe26642b0403780a600dc306493b9766143c2844937876a0eec5de4935831e0644559474f839e1d3a40ecbad016620723bac88d0eea086a499c5f70bea0dba498c219052a249a495c3d513e60dd2493c6350b460a6214dc29b06f6197a449c893124b22ac32346b58d6a299248fc05d175d246e10c86d9052a2eac10c8557050d24661d5839e921f0a941e48374921718c431a82189087210c5d84835908a1bc441a8294903f2dc440f42e797521e3438882e68797086428f86ef0795240e02d869b807e1832073c0e701c61a6a479c6ab0b221f64475cc450ccd239e35686af177d23964838abf1201238e35485e90d4923865d888a311bf17842a246a18d5217a4350446b8bde11aa466c84b0b2a10b2465cacd086d232635688470cd9231e14288be8fbf23ec0ce88f889bf19cc34087df09bd23162cc85950c1a230e0c18ba891832eb4428884b045a05dc5d441438c02050c32647a39756212c3d148bf853e09f209ec0430c19022e09e877c80f7022c03d46b583362972359c6b50d662efa45ecbad0476061411648bb9e7e20ae7ab8f69105520fe41f890091730c3410d47898f12087245bcfdf0e76208c45acfed1fde11247ea8fd8912b225432348b39fb23fa227dc1b7035d0f6e27d83da91632eac40b85df054122b627e854691533d44453cf651ef10a865d5864b18b61932139c5ef10090996139826505412296040874291233bfc789488f975205dc443488d976202041bf834e911738140eb8e0691133dc41c88f72910f2ea410d8743110b01140d748838dce29940a4878290673f247ec460990661822440c2f506ad03ce17e86f101e521fe702879f1c0d21f67178e3690f71b943c18147101d21e6153837490ef1b9440681470f0521d601f81ae90e7045c40745279ee2149c7b941178246045c3154125825e049431541278a1a049c2a2487185a60b3410941eb83d207ac109486b84a208b2432c6d70431216e5d6823b02ee08b242ace050f2e381a429cebd05223afa424cebd11463afa422c6f115be0bf4079c0f30f0520ae38c873f0e363e343968361105520ee409883a9087227448081a30a1920fe62088fe8ef320543bc420b8bb208620aec15d04162efa41dc819177d20e67b48f7c8f0b044407b878480f701ec307483780ba02f241ac5f310090b9e173883398b61552418cadf05f920ae3998fc1104620a67e688279fba3fb2411c6c90aee098436582f509560d5a40ec81d1759207e5718008903b08ec290480383da055c62787ac9003205c10e47ff902e18523f7c2d3059a0c4a3f4cacd0e222b7c55a470b8e16) (q (ReplayFast.packedGroup 6 0xd42156c7970ef9059e0b3814a8527265c25982ad10920a4c2b98f8a85cb265c17242af932e1bd472882af1cca1bf473d870305e212ec4cd87091e2e29ec79687331e822c444114579932e15e25acc99705e11bee4cb86fa96af265c15746bb932e1aea16bc99705ad2d3630e89d7138d22de45b821a914b1934300866301e204a239dcfd515f63f742df873b1f92208c7e285311fd90d361a8834d05122292022c04503ca1b825a5c4f50a8d2d2643386f10bd2257a18ec31d12462ec2019c37500660daa5a3c3a7062a0e7a414c05d11891c1677f8f19168a1bfc7a087051eaa1c247b48a7b1efa1ccc570882910452d1678c896896831b5c4dd4b3f9752012c4c34b3d94322a8243ece650b6216f443e4b3b8dd6203a368ca5d191a297a28ac7a7175a21743688c590a292cd62178fd496633fa47f585311f8a1b1a58ecfe51fce2a0c58e48b99e3e3c8413788b8965f05542104b2d90a219920aac15517552cae06280cd0fa9019e154847b00ce10a2594c5a315f92c9e5d6819108712b6600b801106d12af655f8ad9157922ce7e488b28a973c7c2a58f20964b2ebc250805f05ed2c8e377860a9033177461e87688d7b2ecc31e8bab09fe13dc46f46b78d6e1af426848099686206440449979d0a214474140b7932e02dc5908dfa816f02dc7094b219c0a381c6028df2963f3cdc79a831d12462ec258ecfe513c23f9a301c7230c050e961cf83b1074a2ef24e0cc8313812c6e0c488c68c6717dc153897707a60daa317c62f0c66086258cc1d503a22ef22e7c5d70b9d2c5e5df88191666193258acabb18ce2ac2589c313151a184a588cf551fda3da47ee8f7d15c2280a587cde10b5e2ea47078e11111637cc2ba44d9975a13641164a0b84ea282a586c319148a282c5d84b0b969e00222e2c5c50287050c10e4b0996aa143c52e4b07912e09d43234b05852a1dea405c86f04aa202a581cf791ef616e47ae86c28ff32b7c3c487110f0d1fce3fc87f295ff1bc456f8a5c8fe71ba43f98afe9603216435686a48a87029c2a14aff8a9e1a9257ec86705f917762ee86a90cd5150e2c285428df32eb42838bed04611bd637c86f51cae39647278c0b1c85100629a840109c125d654684f709c908460f6897483df08440f74a5187aa0dac14e8bae8ee735ac13382648e5f3c7c4888f208e5b294424e875f14a61dca307c60f17651c6e38d872e86c70d8c397433b86c61cb2172c2e506750ae615c8e12932f02dc70a472f932e1cba57dc9971f9d0d562598f751f150d1e1a3884906aa3c22561c3471e09266e1a38f02896712cc4cd43619f1e0d82555c0cf15551e762698bb10a4e1e743cc856a8947128c5d7485190a22eaa560cbb1139e225c46789b70a31155e2ab8ac2942b005456047bd99061ef24abc0a70146236c51443f3859e084c1f98a1490071ebc40147678ece2eaa481c9e512ad19263248baa91770344316470f975a218c45d46358e1e18d23a7c74f175115260608548918f02c448143eb87d6231a460c8411181230e4208bad10a2212c461822c8f6f1c8c3db47418f6617643a0447f9766288423f461991ae1862544c0ab15110c861fd83209413168c50449e188ae27821f8c3f1062e0a141f64a1b94362eb24c2c9851761251e05d89468ba31eac2e885e70b9d16be36785ae95f321bc42f83c495ef274c30e89c095eb007c00c83c095e7127429b88470cd12bc6437825712bd2bbe46d88d904312bb656687de95d7228456288f89237246c5d54ae9976614d427149578bc2255a572c40104f9255e4508b3912ad2b867c6836095ab2884271413b95be04ea0c6c18d15a301743064ac384320a5437587a915412b063a388be955703441094aa18db2182a30cc5a30c31277e35a821c8c2f277c30b4605966e1812307c4e30c1e2a32324c6d5102a192254fca8904312a361fa83f70425289e5d58a270c012a2e1e7839e951302a405287a907952a1e06180c704252a162ab855894f71c6c39647bd975a217446d87230f7929d65248a4b177929be19483450a3a222c6f94a619ef2295e4cd8f8909651ef63de85508b6f273c2db47bf8cd230f433547898f1a1e223dec7bf0f7a0862526c1490439290e52289bd13a6290a525cf1f0d8a3c82524cf211e3e0c3c5d74311861e0c445de46c586222eba1afc6c506bd291649183191761290e18c8bb087c723541f1463d9766138c61284e88c7718f431d851e8a7b14f45c08bac8e571cac50f8ab08c072eb42a88c530c0528e64058c5f101113fe27f8baa945b1c7c56f8a1f157117ce31185d50f5617ca515c17f0306084a514cadf052a2ac2513cc6f0abd289603e821a9447390c2de8e4b1cc1181e5d485950c0d28462bb8829932e20a24eacfed0aed18b631689d491bf237c5d845bb9756212c2dd492d925224b410c45f3925a17cc2e7432186420a0415e88be91f7065400682cb008228422d8ce670b62390c725478591f61f7c3c2821c943708c45f4822885f71d7c53242e9975e0ba460b82fa942b0a7418b874a9423084c2a6860c941f1c3c2c482989417274c4de4a098e1e150a503c0c31409114e7f28fe7089a114a410ce5710423962370cba9047606a20efc1df03c62ef20aac1550dc22ea2502c0950c1d278622a821b15022782501c9971f992806152865e93ff17dc1b749fd9822) (ReplayFast.packedGroup 6 0x83430f8bab0bc21ebc46989e508c21174232846708c62b7c0bd877107da0c4c2a686f1044200943e08bed034e06a45b388f310ce1d943c1815512922d545a78567043a1e84513864b09ae2dac427898b10752fa65e987d513ca2ecc230845d08ce118c56f84e309c213fc5d585e117d22ebc231846109c22ecc5e980850faa2eac5aa850f0c3e2eb422e846515be05ec44d8b6697d316043ee850710de214451388cd0a1e2d54378895f17dd2f06313858b0cc92d9e37888d310ce1864406895f17da17bc079851f0d6a200244dc46108c61ea43d586190fdb2d9c10c88970d791f565d6846108c60e52042cbb3064e02145d743b1902e20543ea408597662f4c5d687ed03da226c232846108ba118c0bd86f109322fc45d587af13ca119c56f83ed10ce18643d283130eca2f341e4839f0c3a021430e88d30c322ecc5e98bad0fda226c5f8846310ce1bc45d585e10f5e2794230845d08ca2b7c5aa8b4f1686135c2b382b3109e2d0448e892113622c1414a851f157a16944738947118a19aa042c15712be17dc2f7851f15fe1ad4153821d06e623cc2d0808504760ec401f8431077e06a25a0c1ed0f5e2eac3b286190de217844f28bc108d6151428f8897160a0a5410c85a117d10ace30e8bab0bc2279413c87f10566147c5a08bf316d52d0651381430f762d025f9c1bd0332298a5f8c1f508c22aac1f68bae9137125c5d747ed97660c9c3f68bd311362ebc23384630a0e21443ee886f0b0211842718bab0bc2138427f89e508ba119456f817b17222d5451386f112be2fba466c50710a206dc466842d0b3226ea5f7c6f10c3a10b43c885ef0cda2f3c33981388c2708dc1278230838705440e18612917b1eac235489b97a62eb4230846309c62eac2f084ff09c21fb45c989e515be2ebc30c8b9107da2aac4338b550de2089c4af85ef0432225c0b885448fdb11842318bb3064e2ecc28784e08b771bc45d585e1102a16ec54182790c2221443cb81a88fd7226c46f475995020872306c6f113a62eac2f0846108ba1194233846315be0884021860d0b4a2fb43bd878110de22f446182790cd2205c40a87ed0fd60424159821d0a3e1d625f6caad0e3e282a5f5c155084921ae5d6823710d52fa610e8be78daa0a1a280cbb309de14043274be589a63d1a440c3c7043112ae13084ab11012cc67ea8fd916611b2e36584aa932f265c6418b9f93a624545374505976613bc28284e8972b13bc2798bbc963f13fc59c842094df18744f989c2932f24544f98af68e0b2c7c5cf87048e772e7c39d4267972a099c5374293963e2e541338292855f2c7c5cf82ae8b7f2e7c2df4365963e2e7c1b24973972a099c4b9482b973e20aa411cb9f10451b0658f86c085632e54133899705611c1e58f870689772c7c25d418784ce061a19bcb1f04ce2e544cb83368d77099c5ca86ba8d13099c5ca868889f3099c5ca84f886b72c7c5ca8267132e0d6a2bdc2670af50d161338b950689099613382648a3b2e5428e44cf972a099c26746ed972a1bb2005cb95001638a47204261973e0982255cb9f09552f8e58f8f3e97c32e547134bdf972a38925eecb1f1e812f6e4f285990cc92f564f287c496831644337406d8dae05545a0806d034d2f4e5d587a710822dec314872310ba20f25e7c5910b16087428f86b484f309e45974bcd976613bc281864e8253067c0944bcb90c62f262d18b04900320544004bc7808600d25e2c1510c252f0e5a98afe965f193432884ff165d2f064e9819e97772dec314883c85af2e5458f82671e160b5a4accb9f0d9a25625dcce631c5e16d25dbc59d0b0d1a3e34782e4974f2ea40258ba6976b0f544f9836c974f2ea40a88ba5891a069a1e8c151034d0bce1e882f29747164c10e415f91a615620a6c15f029a184a5d0cba904762b3c3a7888e973f40cc5aa90348dc72e5471386e28b6339442d84b9d825219b63348c3f0cd92e6e3b08b998a1e2d5457f4b978b122192094c601025219320b1c15102c52dae5d8889d16d52e5670d87af1c392e4e5d984f7063e138a5c8cbb3064e144c3b04b8f976614cc18f84ac8f673c7c4848f208ec32ecc3d984e08eb31d643b086b4971b280c7ee4b8b97660fbc5c4cbb30a261592260cacd09812e165bd85978e461732023c3b9008d0aa614782a8830306240c0431b8d2215e204bc28f1709013e2cb804f175101e604b831b00f12e1e5d68257150e1f725c2c4f708512e0e31389d711aa26fa023c04705c12e061b98be506e92dfe1e0831906a52de65d6825701961f724f7c199037a27ba496c1530355191e10c892d0c8d2dde5778ab08653099c6b5898106510bbe1778266898f144c2634b75939e2dce13a865296df266c78b4b6b976227942f08560925f24bc25648d791a2235c10c47b3985a139a3d8c7b10f66086231fcbb10ac2321431f42ef85de26025b4cbb1139e14325b3cbb30a6a1ebc52284ad17622eac3d4827496cb2eb45b1c7af15d118d646a863495732ae46418ab696c32b7c5068ab696bf298c63e8a648f4b219c3d2495b975200fc4ad48b78716264c45b46a3809a012c47f45178a2e1a8a5aec6270e4117f65d688410bf92d6e1728e611ced2c461b58c2106d929a60a4877c909325fc52b457387820a6c1b8808f043512ce3788a688287170c0a142f182a21082028c34900a2)))) (q (q (ReplayFast.packedGroup 6 0x184a44ac88313bd209e55c81cd10ce18741938ab1134e2db45b886a1104e052410e819b1735209e3788a6514c62d545a182a706d6239c2fb847690471ccc50188271045207e5a7881e90e7115422b821a8ff73f945398fe68fef3d4c7b28b0317ca3de23fac6ef15411fc6326864b10a22fc2398c8a1158a1cc20f8c1f102c5194636d8650806b010401a43af864e0ebc05f839e8fc31c5c36147b189fe2c7c271815106651aee4e788d3138d16ae59b8b33177d166e31788630b5631c42cd42d78d760b5c36087a386163bda3b3c81710e51cc636e8a468e2f1a74360470d912e277232bc8670ec9182e0cc81730a1917f62d1851f0bb2254a092cbab0bbe049415041a1834205cc53145e3912e17463d487ab0431082e449820b033d171644f8a4688cf395c40d8e5880d308a40348506806300c430e41098212198a232cbab10961e8c3b3821c88c3163c355865688bb22ac44a442b8dd6182a1e5c5e5043a16842f1412d8f6217f208bc8a10ac100c60188ba9022e212c5d54117822e1ebc5d98031175211840968bab0856248c490891d0796088418983ed175d10ae0188ba91766045c3d7812d175617842e8845d08c209e44e98adf0e2210ac24b8bae88571bc42158a95154a230c40086b516aa1fc422d85cf033e13fc3e9842912f22a041e588ab14c510ae56f80310f5e2eac22e84610bc209e421586f117522a243888aa7152e2bbc46187e10fee2002215cbaf13a600c45d487af025a2eac23089bd064e2b7c1f68313044210ac2f088bc8857147c46542b596f6217441e412d975a2dec38b8642822f00c45d4811710962eaa08bc0311752118423182b51756178408b89231242247427184ff144e2a245cb8930822f2eac0188ba90bc2118c230863d09fe289c36d89d3176613dc315819f08ca1c4415a870d0856119c56f86f1025a1bc431e84ff17660c9c2708b55022e2114433412d937a2a5446185c5043a045c09687f50e61045e2f0862b033e08744008117025a201c336886f143517464be8baa88cb126c5d742b580622ea4230845d08ca119c2318adf154e2abc54b88db175e1dc446186f1056a00c42318461175218f427f8960856b2eac2f08a89056a2bbc13a87ab0ba22cbc2e7821d0fef1fc435a470d80622ea45bd885d0e1a1e9c5d547bd864e2c32215cbb300622ea421581ed17562eb44258b7b0e2e2292215c031175210ac4258baa8857261c0188ba90856118c230832f0f7a1c445d689d317662b7c31e839517222e2427f8b0d17562a542f088c3056a18ac513819f043a171409687f70ff61cc633787310f05261e24d8bae92fb2ce446647bd80622ea45bd885d0e1a1e9c5d5442b80622ea42158031175223643de846308c22a5c557832f13a62ecc461863d072a13fc6118bab0bc22a240cf898715dd25865d585e1119b1b7c51348c397521e342c78554914b1ebc0f686428fa337cc3e840fb81f619a244dc71f0dd62cf23a8cbb30a1e1d44440c31309c11fb64e986648fa315ec3e845c98bc22f52255c4dd0b9212aa3eac88904363dc41c58f728fa314744a582668f8b3c2c5d78f011e262582316c7d10439187e7b88f731112278c293446b8bae11aa309c391043518363cb879f0439051e09c855f0117051c04545bb909e10864238bbe87a31efc3358599034d07e63098bac810b2eb411b824d046100c65e98bad08c211742318bb313ca02140fc8923006207d42628bab0bc20f44195831906d21f14210842902aa18341108bab0bc207b40fa87af1246234c4f2846108ba119c30f862d0a9a00945568aa5078e22f44798219112616ec43387d48c1b1fb4461886f175a07b45d587af11a6279456f861d17f2194c5b3860d13862ab4631880f0d160bf23f6c155175617843d7846108ba09e4306cbad1756205440b82210bc21ebc46989e50c3a2fe432988bd0c1a2ab454a8aa5158222023eac76504390f4624b8bae840f1aec3604031976607e449189e517a62eb4230845d08ce118c56f80310b021f74283886f175621442f08bc10c7a0c6435e820709fe067c44b85c50c0216444668665114a188c3788b04840f1ea43d587ec80632ecc0fc8923010a234c4f28bd3175a118422e846508ce118c56f861f0c5a270c5568be9176607e4491808511a618b4556803113ca2f4c5d6846108ba119c2318adf175617841e88851109608c44be886f040e22f407984e9072e186427b832b0d7a226c0cf889710020864325822702aa276a1e8c46317a62eac2f0846708c2021446981f91766248c3168aad13ca187c4e18bad08ba18f4195831909fe0f440cf87d497d32eac2f0863d06560c6427f819f17da2144118886f175e05ec57e80f30de2226c3458be897db117423383d10fa92fa6400880e93b7084c01281a6930f1eac2e247d593b604ea3c2c151130d0f4630f866d0cde08ec06d854d0b2a0f4209dc6790a9e19f409d41f9975e07e2159cf71070e3dca0fccbb317a62eb45f4846107da0c4c11080850faa2fec233846308ca11743b886f117de2eac2f087af11a6279456f861d16ce219c3068bed16aa2d3c5a185670eca0bf426b85a50566251c462884f09be19ac0fc88e7157e1e125fdc49b175d03c6078866297f3126c5d74bef97de2eba5faca7914fe2efa5f8c15503592fbe5e98bad010a1f545d98be903ea) (q (ReplayFast.packedGroup 6 0x7b42f08bb30a261d8418c88d3139e187430c89c313da15b455c89530a3d184e77b82ae840b2afc102456d8bc22afc134813b11ce2ccc0cf42698bc219b43358847040b23b45df8b330a8900be4888252804b2eb45d981ed17521ca42898adf004a160450d80bb01721d84195836902a2080c589402597561bc45d98513175a07b43b0832d06321784393871f0e52234c4e78bed10ce187414a89c311e6225c4498b070a321af42a282a703fa2a3401288510cda19e4473854f0f2a1df2012c3d509b208c40148025004e081417f81af176a14a4017807d0c25071e6268bb30a7a2eac13481c70ada2fb45d48bad02ee08ec4698adf039206fc50d872d0f5e00040d7804d124e24c428f8b2314a22ae25b0cac5141a2ae2528c155159e06b22b6cadf175631345d9853d04d2071c5288ba9175a08ec5b88b6d139e178446986f117662ea430e8afd0c32219c4e1868b0cf2147c3c1895f13da2ae45aa8b43157e20ec5df880f108e1e6c3d7866f0ec21664196832b145606ba22acfe51fce134422b84550ad929463d5846a8e7720ec59987f0838f18745d58e2d189a2ecc810853d14a209a45b085e116e22db44e78adf11a6270c4ee8fc51bc209fc05b86e317c238ec37a8e6f16ae390c72785bd1cca39ec5ac83471aae0bbc5878bdf1c6e288c73b82e515863c2c78b86ff12d22f743838ba9175a05dc7c28fd51eba3fd4479861913da147c55c873b188216d434885790f8a2f8c41584d1038e211c3c84b618bc2254a528cbab04d2313456f85e1139e238c2f0895293bb2b145b048e38de22dc45b688d30c3a2bf430c886713861a2c33c851f13da257c3368ab91686211c55f8bbe85af2ea45dc81ae84d318745d48bad05ae08ec626872917562ecc29e826917da238a134cbab139e234c4e18baf17522eb416b823b189a2a8c5498729176614f45b88b6d0de209a42f088bc84d30a54000889711262ee40d7872d10de09a405986f904561ebc01a89010556203c34948e383920a54000872d975a286c1e280bb06250b5e30e8f5d175638b47378c4d16da2dc48108bb30a7a2a8c16b8bab0e521cb239dcbad04b6270c4ee867f0d321a4c4798851118219ac37c873b0206162c3d78001065629443b2847104322d5410e86ef0d691dae06180c7150e0544589473b975a148437c81f5150d1cb637889cf11a6270c2f08bed13ba1a6434988f3052a214444986f910021ebc40742d79bc209fc05b86e317c238ec37a8b571c86393c2de8e651cf62d641a38d5705de2c3c5ef8e37144639dc1728ac31e163c5c37f896917ba1c1c46989cf1f0a3f547fa8c4117da18742da88f313861a444f685790f8a2f8c7ab8f690e321cfc57083630e76295c3fb82d70e3e0a5439388670ed6224c58388e309a208744158fc516721cb439842d7930235ac7858baf1aae37cc14a886705ae224c7038855043a1d4c4714c4d91a6273c329499f90a2267a623c8510a0d31066ab8de1175235ac4c0826683e305d40f84c3d976607b429c8760984705fc0c18c23145522a639d8be31152295a1d7cafb1fb908ce1e482bf075d071e7f28fe714fe071c5df41c38466070c5554c3b951a2e4a61cc5790e022c343484c3783da131a61ac83b0c9530ce31186270a3d30be0fb81f506262a346114c2b90a2289a614cb5512bd309e4e98ab1137a25bc311851e8feb1ea43fa441f884a30b420f4c2386d2227a610c0010455307e53b88e693bb18744ee89c2983b2eac3d58623028603ee07d8664983706dc13449e19506278260bc5e10d5a211c3364c158ee60bbc40e8d5698272eb42a6858098232eb405f85808c6f18dc42f426b84de09aa31bc637017e1542607c9cf11a626f25d2cf711ee60e3e1c3838f17791c165d4804b174909ae7ae8f1f1e421ecc18689130e0214741358e7705ca2b043824c0d8ee60bbc4638d56929f0b4c4a74c0b852a172a603cba9091a2672602ce7b16b130063d388410c8922de1c888b68547143c109836905452ffe0198a25805e28925fece0f17bd2fee55a8c8f15612fe60bf8166942b0f5c50a4b3d865a2cf25f8c08f07220db25f7c26d1c0d2fb62ec8952942b0da450a821297d33ca45f14be580961b825eac5750a392f4e4cd82e50e092ee6026804b11f12e6e3118a0a92a71eac4a94b679ee23dcc3ea838f070e077a181c30305752cf604a836a965f2adc6368aba90e721cc7f346dd8dd229c436e8b1f902a1842520c51d1c7128fe5208a3f0a892c3628e85b496070f245d7490d9e3e3c84397890d177d2b067b88f73111222da557cf011e252a9e473866a916f266445b43cd852a0f32550c5b5063502267948be31ea1021e043808903590c3678f830d1e412a5e3e28be294e716843be49e381e62252134c09315be09a24eec67f0cd1276e5d7829706060bfa380ce051c0e26a4120860c89533d74727887d1cf62d644cd8e4b1cc21c0478b8e771e5a0b945ee8eff0e0e3c4c1b244a79ad61a5c57e426b9c72276a134c08900d6129c134826b0951180e5d6885d0c05230e5019021118526764ce8ba893b7390c5118e4b1771261e7ae8f57119525f67a88fc91eca29824bcce7705c9258614e836a92b3355c6b589810d11232e7b487190e7e29ec57087331406230e7ee8fed0aee2562452cacf1571227e14e827c8da7283436946138492) (ReplayFast.packedGroup 6 0x2ea41e484a5092a2f6405e80ed046a06dc12786e1035a0e940268151059a0a64109859d00f6071c0028ba088df04b456f87230b9510b65d58adf025a165c50e86f104d22f2c28f416382ea058a1cec025073a2ecc29c853b025a2eac3d38a1f143a1c8c42e89fb0aa10e76012853b0b2e04b2134c5ef0e8107ee0de8a5e83831bc450e886717da17f458240bd8fde02f4617412d825a2eac2f08159917a186428f412d97562ea40438bad0476009405f8adf025a05643d78c110fba08bc394886f073a2e420acc025175a04b40ac8269176505664338bab17662b7c5d48025010e2eb409681fb0de22ebc0e08158873b1ebc3788c6f01da211440388950bd109a65d681ed172107ee5d58025010e2eb456f8ba9025a2ecc193823b017e1bc45d7815907921fbc1cf8c2f01ea060c0d78c1b045905660fd80ed101a205c0ac41fb975a08ec05f8c11045e1ca407941c18fde253c61741598ef2277a096c5391765021e5d589e50bc2021c42081fb02b2287450f88a30cca162c5bd812c82b3021c31481fb1756021c3d38bab13ca17ec56f8bab108217840ff815910c2234c5978ac9157e09a40e08b7b0d7509de35c8268840b13fc27b812883fb07f432241ff908230040fecc6d0b8d07ee0438adf03fa20bc312882d0c4207ea0fecbab010e21042f089e50cca162c0fe851f117907f65c2808683f7147c2e541c78eca1de410e415d989609da098c6b501db2d542b640879756021c5f686190a3d021e0fd8bb3004a26e45b88b6d0a762ea45d6808702ee2eac2f089e515be07f45d9853b175a071c5d58b6d16e226e45498bb30a76234c5d685e113ca2ea456f80ed02620e740688c2f175d04c621687af064e2ea40bb885111822be40db81af0b3219ac09886e90ef211c45aa8b430bee239c53b8a63054e0dac1e48bae826316642a78baf0fbe1fbc0218c2e81db2eac5b68b7113722fb45d98327134e14ec5d6817711a617844f2876116aa08145d983270ec22d545d58bed1372279447989a7175a178406580cf01a22a3435e863d1726227444b84ff130a04c43d482191782162c07685dd0cd61fcc10e86af14ca29dc0ff815c82632eac40081430c9621440988231043221bc07687790ac508163ee850710de096c42886a1178219b433282050dd2299453e8c1e83fb2ae45678abf03fa1ebc237839d01a230bc5d7446f885a23040db82090b3219ac357873b11cd07f65d48bad02ee2eac2f081fd17660c9c3b08b5513ca23cc2f080cf01a2305c54687b10d7a2e4c4c2889d11da174c10e866b0dd2239c0ff8a64885b2eac4f285e10cca2ebc3f78829185d09a658b8baa84132ea40bb820909f508162a78bcf11261bbc10c41fb91a62b7c31d8bab03f628745f6829483f718744698adf1576021c01286bb157e2b245d68bab0bc227944fa89ed175e07ec10287af17661fbc60b8c2f10762efc0688829168610b428d8612840b2eb40fd856d175a07ec35d89f5157e2b245678ba9175a05dc5d585e116aa07f45c88bb30d7627b44fa89e511e62afc5648acf11a6178445d80cf151a1ec460b86bd172626142e98205113a09a410e851b0cfa11ba31dcab118662eac35d88d30bc227945f6851f0e42162c33c866a8c27202c460456d97660c9c3b041fd8fba141c0db885117b619b44dd88e71666289a0fdc5391765021e0128adf010d072e2fb83708127092445c4087975a2eac0498bab175a1ca40e5853b16da2dc45518bb3064e021c2898c3c810f2ecc193871f0c3218744f288f311a617843788bed10ce0a545d78001112e224c58383c910020a9c0fd87af010d07ee3788bb3064e18745d687610d7a2d541fb8b4914ca2aac10e8a770a0e29f4428802e83972eb45d58bb3064e072c2898c3c8397234c5a689ed13ea186430e89e511e62fb414a851f11262aec5648abf03962d0c60b8bbe8397219c3788b4912be299410e868b14d1024e049853b1766071c0498bb316e22db429d86190c3a279447988d30bc21bc45f6886715fa2c0c3c1851f0b4a2ebc55c8abf03961ebc3f78c2f0eca034444a88c516862a9a0e5c8670de22ecc19388270ec21a3461441c783da2e42049c6190bc217344a9851e810f203c40685f716aa0daa017c8e70cd900960128b7b181e18ec2cb40259f0a3f546f0827f016e2f847168e3b1eba1b8c5d48adf1fea2eb47378c4d16da2dc45d990210a7a071c28981ed010e2eac6268bb30a7a2eb40e381ed0e522db45b88a931546009412a8a1b0a262c9c31c85e10462214433689cf0ec20c641968bc111a6270c1ea8adf03961c7c3ab80931766273c44b8893160e146435e85450a9e0a9c0fe8a8d11ce00a453b802f05fd024e4a98294810f2d847e2876106320cb41958f47145602142b6823b0422160450d80bb18261dcc437809304aa2a345d3815116262c3c28284e91dee021c37981fb1e162f7c2798b950f061dec72b8e3714ea0acc2d082af1fca115420780448adb2eb45d981ed1752144c56f8b610ec20cb41958a2b010a0c647a38fc5204239bc46989cf1f0a3f546f0827f016e2f847168e3b17561b8c7fa8d570bc20bbc5878bdf1c6e15b421c82550c7208c44e18851047a27b4479866d0cca1e445d78f0b0d5a13442528495040a2ae45108505072e1af45de8a75033e23c415988210c2515b65d58bb3175a))) (q (q (ReplayFast.packedGroup 6 0x1bc407988f716862252488c369140904be627880e824704bc0918807101e2d5447dc7af09cd23de37880f30f06229c10e44339b0610cc6c048ed8bee0dca471c1110f0123565d6822117820c4c62348cb8a26279a45fcb4913de087245ec06504350cd619a833906e10d5e37886b485eb0bd41ab48bb8dce297a0abc80f189e055a454ca2312f1229e3c98795177d226e77b871690e730c4271486194422e4a41ec2bf151520be096832106251c3e420870e905b09942ba482b9e5a1caa413c327104d20a65d6817712f5209e28784e090432eac71685bd1541207e77b87f488c70c641388370870f118c1c3480b8e76232a3fbcf6b1ef9078670281e11c0d1fd62be84250fe73c2c34e47f1912e08d23e2c9cf16d212fe6248640870f12fc1c38baa8f672fbc70244bf804a2eb429c853d15be12fa343ca2b078918c643386870c62242c3758b048c1b38143068e0686630cc445f47b1843a0e8430a434d97620ee41a64773802e004c5894757919e02ac583420b8146082a37dc011001e23ea1a3c6fb068d1d065ab83468dfb1bec37e433d96ae1bf2130c26106790bd613082f48e0f2f74383473b97ba3d5a395cbdd1ea90ae615c8be0816f02dc5f047199cfa2d62379ce1117bd11960cf84648dd330ec5d94125824a2ec2150c2a10fe11b8e4ba8bb2880310045d946bb95de24c2123c24717611a466008bac85330a645d8468190d2207a0ffc1ff1759131e2638bb2808b01145d4465f81c22caa108c2111759150e05185428847108c5d6464592422fb20f8c3f703e118ee50987f483fb07f45d646378f52226a058c5d5117900d605880348b9317245d8462f91aa2d7228ac515175918963fb897e8c27147c309412d830604b2309c2190aae107c3d481551645167e73d8e7716b22f4a2c3c59f0b0d131626286290c2518865fa8fe68c2713145bd86128c3f1a743608f528c2713143918bab1082171a2fecfed0bf721cc7f245dd94f23f9a2e3c85d0f4e20f20ffc7a703fd16fe4e7859d93e6110a2cdc8ff190223da2bcca8d09c515c631186270431158e27b863c8aa313dc1918ad48a0b279456485048a3b14742d9453b8b6a1c0428e4517975a095c0f687dc8a0b213c30244fb939e234c4e244c5804a13140128996898b2eb42628bb30a7207b45c844c5887a2eaa25fc8d3181e25bc6138623052a147c38644ab8aee15c4255446f96a622bc50e8afe888727044e1443d96a617d443386f112bd10ee4538360886b296452a895e881f2ea42078413035706b45e881aa885f21440d7442d961e2f7a212cf2b17c5108e30d885f180108ce29c8232804b00941c38baa873b2ea411d817f174d0e1e3d388410c520ad639182b4868316f4730430d97fe0dd2172ce051c0e26a40f0838307121702162c2c5027900960128bb285b31dcc17789511aad0b5e32f837512660f5422142bb92d22f745d78f5d05760d945f187b3061a30e43e242bb9eba261c29e882a85670f4c59e408791b623642ab4025804a10d404382bb175a021c0f68025087610f4217843517522b7c4e782b304ae0b5c469853d0da627140ac83d5097e145a16bc7dd018e0e4c0bf814a8567234c4e78bad010e07b4012843b087a10bc21a850f1cde38b45d58ba90ca614f41ca8319065a0cac51580850296304c5d784a10926127c6f982b285772eb429c832707290ace6f0827f016e1b8c5f08e3b0dea2d5c3b98b0f17be38dc2d88e7b16b20d1c7a389cf11a6194c29e84e9072e40846b58f851eba2ea47fa8d57188217844c0861d0b9216cc4c2819f1e161f644e18fc510420f5428284f3172a398453a82b3070e39dc381836d05ca12ec0488ac30e123c5c53d8f2d17ba3d547b48f7d15c2280c2df8fc914ae3de47b28f5117c61f1479485791e261a4477f84f91dee26a44b682ba853322744c98b68810f2ebc5d680870a720c9c01284350a1e2b7c250890f10ce159c27284e106822d02105c0a9173507060d489bb185505662148bf7084504b60638bc6810f2ebc012812d02b2021c5d58bed085e10d45d68ba915be1284378886703820cb41958a2b04d2320c5d48bad0476082c4e788670de2320c5f68a930e4e1c7c14a889711262c1c16b8a5b1692257c306877d0d161a044e1420b96c22adc5678425085205442628c128383273c4338c8317da143c5d684e509c213fc3d781c108b6082c5f68295112e237a105cb6115fa211455b85a3159e10940aa83c70432082c0be8b0684d328745e4851e82fb296c0e340879756021c01241599756009429e808797da10bc21a89cf010d04b65d58bed004a10bc21a8adf0bc2274c30e8baf09421bc443380870a7a320c47188f30c32056438f8295112e224c58386bd1002296c3d7880c810f194c46d8aef0a3e1ea444d8a2d0e3e2c8c5678bea804b2ecc0968b7b010e04b41ce802517560c9c4698adf0e5605f2123c5df1332261211ac4ff09ee15120bec7230b2e288450e83950b35021e0968b7b010d02f638184bb1c86393c2de8e651f8a3f547ae8e37144639f45ac899b1e2e3cb45ee8f551ed21c6453d84a91cee3f947f382e51506115c77f861f1e263df47948ae11151021e2168bab073a021c012832711a62b7c096872b0f4e2ea442f826908de288450e851f179a18bc16c817d0aa2091c55a8637175e2b3c110832711a6) (ReplayFast.packedGroup 6 0x72677b85cb1dfe147c0f282af1cde2ea44458de1182a16bc5fe8e4304fe02dc71e8e4f10fa30145d58e2d1c6e288c4bc8ac3168a002c37a83471e321bfc38385cb0a3e088450f88d303923f147c28ff5175a05dc318890b176e11544058f0b1e262fa479085a30b050abe2f08b830c5e162c313866b0cf1013e0278b2c839318ec5778bfa838739bc5d58ba9017a222c6f08bb3182a16bc5fe8f0b175e1a242628c85124200c47fa892304de2eb40bb88d316c23f1430e88f303861a2405e826f176613140188baf1e1639bc5d58ba91116378460a85af17fa38b471b8a2312f2390c13f80b71c7a393c43e8c0515863c5c4b4861d16c23f14469800b0dea0d1c37f8707122a3d748108c8512423fd47ea8bad02ee0c2c25182bb17522eb40bb8c4103920aba15dc8211e023c4c1b28f8513622ac430c851e83873bdc15d8f851362149455882cd0a3e08840f284130626070a15dcbab1c5a38dc7218de104fe02dc71e8e4f10fa301400586f5068e245481089210b7a3f5430c886704ea147c3d48b230eca1b5426882e4855f17845d682af025a21440f282bb0a3e1f7455c863911ea1992344cba9017a2eb40bb823b039206fc42d80db035d18c600d8019003a221a309cf2d0e0d128e4f284a28a472564280c31b0b7a2eaa262c031098912a65d586890951128e47984a2895316f418d426f84de248448e829489472ea422a84d103a601242178768855f2eb409682bb0df109be01884c4822b355c177410397ca2ea205ecbab15ce25bc05e8115123a0a543d48275165102f605e885d12de248448e871d130e2eaa05ec86715ce25bc5d98bad017a248429e82af0a6a247417e85a30a3e302a05ec86702062b9c15782fd0b4a03cc5d5803112de248405e8bb312462eb43788ba9175e168c3b2851f04de225455c815516aa2b3c251876103060b0c4ce820d02790aee0fa82ba8947248449182750a3e089c0b48b550ec20aee0fb83d7185d09be49082750a3e10aa05ecbb3055e2eb4573896f017a14f429a85cb143e09d443382fd0b450796428823b0bc22f020b4c6f101e604fe402813f101902f6018896f123a248446980bd136228a428f8618817b0abc0818ae700622d847e2896f124224548108ff51dee39bc7218de104fe02dc0058bab0b7a1bdc19e8e2d1c763f546f98dfb1f0a128c4338f850062234c4b78921123a2ebc77b8e6f1c86378413f80b700162eac2de86f7067a38b471d8bb3055e2eb40818ae70de237cc6fd8ba905fa03cc3c180bd0aea099425387650c62168c346868101fa147c43d880f10122db455c821d02d22afc5df898b049502f65738b611f8a24548108ff51dee2eac2de8e431c9e3994602899b1c5a248c3788fd50de638dc51189791dfe2d1478c86ff0e0e07940c18f0b1e260aec22a84d104de205c05e880d1e8e2d5437181f70ec1079677b8bab0b7a390c7278e65180a266c7168e37144625e477f8b451e321bfc3838ae716c23f1448a90211fea1bc47ea8f0b1e260aec7f2845509a209bc0f288170bbe02f44068f4716aa251422d84030541128e6b5886715fa1d942d1826501e63c2c13a851f0aea134421586f30daa38dc17242cd859a227a209c22112f6178446a42e58a9612a2171c5a304e90abe4b787270e3e09d2061cbad03ee030c3ee426b978209d209fc121027d040e081826b0f4e2eaa135cbab10d2040a120c8b90482152a081c96f0206045448e829517561ea413a88670b4620c2081cbb3175a040c29c896f07d2128c018850f0ada2ebc19883130442234c48e892113620a5428f8ab0826f2b3c291410392de2ecc4918bad09462474490850f020614f429a829511a60f7429285cb157e2b2427284ff1756178446989210c3a186407e813713da27d461a410392de248448e82951766143c4918bad09462ea41f4876109ca2eac0fb81f5175e040c77b848d142a0f5c110818304ea15742d2813d041a301c209861282072ecc4b78923122a247449083e90a1e1d845d684e512363f14737845b1e8e13fc5d78f0b18321124251826b07a60abc1b58102855f2ecc4b78923122a247449083e90a02143c3b08bad175638b427284f3123639bc5d78f0b1bc209fc24f8c1903ee11246f98dfb17520f4c500803305ca2ff41578f1f14ea0b8c611886a855f3e147e2896f122a16f47218de104fe02dc71d8e4f1cca301400586f7068e38dc0188ff51242247481084a30952229430c426b975616f47218de104fe02dc7168e3b1c9e3994602899b00161bdc1a385e100623fd44b78921123a0a5481089151eba3e146f98dfb175235ac30c826504ea22942ba855d05321bcc2d085271c6e09ac15749c593262daa452c295166a147c4528612923707d40fb891b11422b14110856f142a2eba4e0ce3714451ec61d887b090d321743918986801327c45a8886900110cc61668330827f299435a813f04392086721882085d717a4407426184c20baa4c3c84117751c3e3878bac85332eac40a87a90daa192a123c299048e0872442cba90faa2d9c442497f81de23fa4bdcbad06263042069c0d307c91a3e2de868e92cb0a9c4b283748a1b049c4db850c86c33de41b04439975a2aac21c49758c4a0d824b7c031098902d605a8a8a92a7294c3be495195863c5a498cf7b06c1024e049854a82af1b9440a8156924f)) (q (ReplayFast.packedGroup 6 0x151c216826505de35ac6ab810d1015169e5d8827113ed0b1e4e986230b4d09f6163827c92d32ebc010802312d12d4649183270ca52d360f688288913153c2444aed8b2a2bb25a2cbad10be07f23b8cbb30a1e0fa422d40e785821dc2053c0a710ce1aec4f980e69683219c2fa895e966b393c7324555959a1552597c8d311f124ee5d9831912752cb65d888e10061009e01382f695b73814703879b0f422efa4b7ca0d15be29923cac6e715b61e543c34315862a25ba4b4c3c912d12cae47383d0964f2dec38e4b2593a61784337431d9766209c257850f176213844e9831d08852c7e13a844289672b7c2594b1b83fe2ec258bc75f055d1b4e46986d2962702041b349cd939a110a587c22707250b2e1658bb2895f2ecc28784ae82f30a740bc446b924211aa583c04903a606a2581cbaf053e2c92573c9bf191226f2572c6df0e992b5e4698ac50c5d2b4637387f892d32ebc15f89688e9f2ea4246874f17512ace5d883c106952a9e3918adf15611d3e3a78749078201240d743d993ca0f622b1c563176524be5cf89d7176224bc53743bd89ee0ef23b8c47b0ee12a8623d849b08e52a2e14282cc94f3073c0d74a6988f600c42394a6796aa13a252cc58b15d51dd65d884f70ee90d361a681a88e171c2c2154a538b7a0c6a1bbc31907820dda44fca8d04260da4382c283113d0ef628783bc8963055436b87048597143c258418983120b2c09e4121901a04844024a51901e23544034a2d843a1e2407b87808bbb1f0442585e118a217721ccc5a10f1a0e62511cba91746182245dca83117528563d781ed0f491dce36d8b1e8e1b28743864041817601043b949c1943a236455d40a18a5e128a04fc0a1013e1704251454783da2eac71689c0847f08fc2a3460997521c443c486088c2f262c30b44fb922a13ea509c86f10ba08b24fecb550de2257a4fdc1f5178927c64e5883a8537143c18c829a93df2ecc18984ac93cf13fc32741b1839e054c0d849df975a28ac2c040e78bea039a439cbb310e6139a06ec0dd1aad26ee15283d306ed26ae388882081ab035406c834885bf166416f88fe93531adc31046d196aa143c3684973863e02d24a2c945120114962818524922f2ea40a981cf03551f4617787d084cf25cc1338ba8914b2ea402180648d1f2144420850685730ae470280b704fe37846ef8c031c0d167e2cf8bb0868b1a3c5d54341868a0d023b9c0110ee51cc61a288a483cb273c0f2458596721cc2055c0ab0b0921a61f78a2115be130242dc18510b51e9e3d38b64829f003c0a742e585ca2eb20bdc2c102f5209e4138bb28f0b1e9c434470d922e1c32257cbb3095e1382056c081015901ee19681f7017201ea122c2450f0904be097880c87db0cac1f6483785a620da027cadf009d269616a8b1a86630fec1984995814e1d5a4c8c01d00321a2200fc023003e1a223bbcad70eed0f46334885107a125ee3a181aa92df0f045c047c58f8a2ec23a2c7451751138e3d784ff09c5159e5aa856691ab1ebc5aa84e08fa31f4446a496986ce25665d782ff17b20c02303c3ef0f9516165d48585159a181a2e1c5c31755181e36b86068c770f9c29f82d10c75251661f88fc8b87176c2e141c983922eb2317c62f156924b62ed875e923701fc503405180a228941a8490795ca084a482cbb3064e30f247ccac50ab123566f98ba91bbe17c45ea48cd8a7a138a410ca0d104122b64eb88f2914b0d044bc48959ef6295a033c28f00cd109e07d8426910f0dec14b892a869b1d241a6487d80fe084a43dc8a109072b1424147858776122a1eec53d07ba18be6488ab287ff2ea423e878485030a041ff42ab8c5e241415543ff87ae227a1f6c3ff07d91996428823b0cc9216e394882195be2ae2405cbad0a9a1f740fb86868fe72bbc5b94469975a08ec23447bf84260f5c3b947b18f5210aa3b9c99515a10d2e5d889fd06951dbe71b8e5110f91c7646989a48d0f2eb411d86868e33007c00c808f07820dc2387cbab109623322cec5e113a619a2267c61d0b3902b61bf808f023a02b20d6cacf159a06b21d5c2a500650d0617786cf1bf62ff471c84cf06822eaa05ac3ab01691bf64c88bbe8d1f13e434746218c423f920d5c1ab17511b065d889210edd1a264d485f11751199e1e089f68cc72ea41e087491259122e24588ac8c8712044a6463b88fa2532317c83b120e0aaa2eec9e50b2a198a2aac5950aa9107e0a9841e8743273c48a83a30742312444e87b0864b153c3df42cd864a0b322ebc4bb0e11169e2eb87be8b3f131428644bf831e14fc239415b8dfa167a0a7c14f02b61dca1d0c3a3074212fa2c1c7f30d8114962858bbc898b3214490827507c6169a251c50b05e505ee240817a882717747f243878b2a2b3446b88f886cb0f241cf42e5908218a432142bb9cc21c62157ca6718c6298a137c7230e1d09ae2c886ab0ccd07fe56f804f17561e9c43441c98c3607fa0e1c83b0ec502f64f2826a809f02f402784a1175d013e5d480bd111637845d98c150b5e2ff47378fd504de2eb45d58e2d1c6e288c4bc81c30a6a14e41c3853d122a24744908c8520423d740e4826f17562eb45d981c3070e24846428ba9017a05dc24681bf0206178415788db15de26ac28f87a9085605544dd804f03590abe5d68bb3038614f429a826f070e2484558851f0c31) (ReplayFast.packedGroup 6 0x3be07780f0830311f40c08472871b2b3c48b438597620dec4fc41179672045a1bbcbb10632199a144cba90512120445e433391022eca191cbb3064e14cc327430d948a2eca172c6390c5208a216fc2190dae1c2a0eec4251e161a720d2c1a503ba1e0a16cc21300861efa164c9eb139907ae160818f1541059e0f5816704250ad65278952854714fc48c429f91d619aa137c3cf01960c7c1cf426385ea1504130422d9ee2263c7b9421f9e162ebc01587030f46266a0f3c1e70591084634b86990ef508165d882050061047e08f80570235081614885448393061426c415b9be617c45ab411d8ede3012086c29105bd042e3c28baa820b13fc31e40c78fa216d2056c4a5094501de5838ba88053005c0088bb307f60e4a013c029004d01c6457864680df08f4295848f1695013e32289d30fe500d618c82130626246a015c6ff1e163c5a002c0051ad60994216826f10c6031a002c005001a005403b4005800a003c00b8076800b1ebc002853d1812180a002cbab0f5e00ac0278e4310ce378413f80b700162ea42de87650dee00143d7861b10820ad2002cbad1cde09bc2168e2d04ca0bbc1868c151c76355c6f98e4f047602cc6fd8e6517fa3814703860d0f4209b403787290eaa0f140868baf1c0e1d4c39487af0f4a219c3b28e0504da023c30682ef1aae1344378861d00e23fd438f8727021600d4463894f1dee23744eb8105015a3e14393860d000a007c4c887d51faa17bc34982950a3e270c3b69021123a29147e28f4917623d7438c815b0d122ff42a340ad901e206c0568bb10c8a09d414a851f1125042e433821300c200044fe85ef079901be56f806e820b219c37880b596aa27f409f807d8bde147a038c08f134a01845aa8aa9027d01be05987af0f4a2ebc1e9811d011e219c3788b29094e0bf42d2868d0cf6046c407880513fa085440d8b4f015a2ec43228061118e269446e806f15920aac30b883a80df147c55b406184260da44b0404f90ce07b40e48baa80670bbc2ba402b975e01f4030802b1bc209fc5d487af045a07b40fb8a2b0306087c0bb8bab04de37cc21687291bf60bbc1868bfd1aae187405a8033064601bc58d403395be215400f89911c0e0a7c0198867000227cc2f985f5042219ec3ad880516aa1b8c17240338a1e0f4c2b9803317621a24038804e816b0bbc6ab861d03da219c0008bab03ee1ebc08585a517ae041415189f30be617d4353865d0caa196432d86bb0dd620145aa8ad909ca1b8c05a82048217381400f829f15b2285428783d3021508b603e8bab175a1c943d781fd17590846433855d0d4e196435d40b5922a2ec203ecbab0f5e01f41bb807d175e098c16c82ef1aae2b7c5d487af047602cc10883cf129e1fbc03b897300022c0c30e8bb10c8a178415a8619052a0f141868219020e1574324867b0169084613182ef1aae378413f8ba904220f4c5d7421184220324070822d047602cc57c80c6845b09bc60a8df306650846131861d03ee07d45d782ef1aae2b7c5d4822d11ba0f5c4eb83850d5619ec33f86590a9e0844593871d13861f7c2f98c1512522a4c2ae86ba870b08b430e807d070a16445928bb10ee10e16131861d05de355c5d4823b01662be40f68de104fe23744eb82110bea27cc4cb8b27176209bc60a8df31bf60e147038bfc86ef2eb430d8b44866718345ab430d9bc209fc5d4826f182a37cc43f8b56845b098c30e82ef1aae02cc5d4823b03ee07d403e8baf0f5e0ad41e2810713ae0cca108c26305de355c5d4823b01662be416c8211020e031c1164211975e0a94287826303ee07d44eb88dd0c3a2b7c5d482a306d62c441108a43148a2ec45bd89c3016217842948c150d2e146414a855d0431042e18682f880fb2ea41318baf05de355c32d8841175a214405983c5021a041c1378de104fe30546f98dfb17fa215443f80b5003e264408581f703ea0b641088661188a0ccc46e807d0a1e0dda03ecbb1173e143c152852900fa0dac0278923052219021bbc2a506ed0e1616c87af13e629bc3538a450eb620145aa850886672ea460680770546133c4698b9f148a0fac5d840b583ee07d416c82ef1aae253c3f782a3066602d42fa82e587422ec216cc53d1812108a131c42d04de217406341fd96f60b920d0c411082a06aa08ac6290d21031e39187af130e2eaa03ec01f132238145d5850f175e0a9417c837706d60db45128bb1148a01f45f88701113a1f12031cbb104ea1722015cbab005635ac132842d0f0a09ba015cbab12f200ac0638bad10c618e43d7884103f900ae4bc8ba90056018c08a8a2107de2e1208acbad04de251c08a842c80c7016c5d7402b89aa25e4015886711ba0044110800d099a136c0318a211bc209fc5d487af175e0b3c55382d3175a09bc4fb851710d62b7c50a842d17560bbc30e82d90de21d946ab8df3101637ec083825f17fa01cc1b583711c0a381c4c8801f10fe183434482a7054a1e6c0f387a1078204fc0d0838d07220e141578bbd17622d0c5a787c50376098c3ab88e71342185c5df4757981e234c3ab8921145122ae15382b3175d1db643f860d0ebe22ac15747558eda1d546f98e0716ad25e61fa807684df2eb4737854712f101de3d7831317562eb4137407180e201dc1ba4aa785aa2dec5534b579bf62ff24fbc4d500c62ea45d68e6f12f2))))) (q (q (q (ReplayFast.packedGroup 6 0x195453087f890a725f426e4805959a182238dcae114c21c6c1d7873310091fe61d787f88e2b3f1438a44dd9f8a1372146c28d17510c3e18783e48d9f3f1436586c314f6225438a44dd8d9e22d42bb852d09ba098241ec52d163a275239dc6550e75209629682f4830f0994429818690471c244158a7b10721ccc57088c28e2b3f2438a470d8e1220e453d870c900b19543fccfed0e771cec17a47378caa2b8439b82f48fb71bd4461479d9fda098439dc5770a591cde508852c8e2b3f1436788b50aee14b417a84dd89ba1c1e39c86f508923f521adcfc90d9d0a4e1ad8f7b05250d567bc83548d8f1b1c7f546f795f63f7a37aca030e6d1b3e5018fde8d9b3dac7bf46cb9ed21c52364cf691efd109621286f68017002c37b46b9884a1bd232cc00b0de9195681086c88c3f4084366452da0421b2a1ddc3d7077513c61b78bae80e301c410c42c5801a0b121e7c00d122106c6313865481cf03841e740a782ee06c2052c31909e1008e3678bb2803b008c00e40a381460294053409d87ce039a04dc09d013508fe296823e8a531cec5d742d585aa187a15ec9210a51099e20a826682f30af40bc42c382fe0b0a020c00d0081192e3838bae882b0bbc20a45558aaa2ea2146c28d0f39061e0c38bfc83cf12340f345938db2192a27ec1f5029511e64d486b90b250eee0bc8658847f11e427e83bb047d131649f84c484872ea40e88243035d1f465d2835e8f7f2ecc18c84d68f7701041a247a593da272c4df473f9eba1cfa3d1c4190812193a07ec3d5079203f23d0c0af019a152c04981c708e20dfc5aa89fe8f3b102c203897a8edb0f2415f8b468ebb19d43b1473f8e7e196c7b4475b9eba1c543848f6909a63d1c382475995be0d5a32dc65b09b11d5e38b872115811d562ad822d0ea912a67218a9709522602231ca4b08c505361fe814c88c714942314755914e1e72331cba902ee08ec331474d81220dfc1b74743829e1dd202cc36700b2086a39dc29712d11cae0f88368836308ec02581b0869b2ec45d4804b06991c965d4875d035d008601180210ccd02be05780c10a95033606680e10a951c8600c801b0ccd03de07b897e8afb3bdc40f857d09b118963128a568cc72ec418c83b9009612341a886310cc51c3e18c83c106dd0bae40b82ea8e1b2b84385d0211045181e2f48a50897f09d425f45e78b3206ba299c5e70431147628e85ae835b06b45dc431583ba3d42140cdfb0629005e18c801707ea0a020acc2d10a66181a041c08302b10d265f484d880ff2ec41dc807f06911c1e4a885468e0b3bfc32e46ff94821472379c3f515151bb63f0835e8d9f143c1f4864e8cbb129c32e41ef8eee2aec52e8a63159207ba178c3f705e10d465d8828f09ee0d421a4cbb1051e13dc1a446bf83ee07d4167446d94421ca42368ab08d6f2b3c23e85588c0714042bdcdf31ad6355c4c0857b0c050e9e18f83a71079164e35b84d10d7e18822a3c82b12ce13e2173c59305cd079e14782e083c3381470381e103ce1a2224bcbaf092e151a02cc1d300b201d2278c50309e2139235dc1db1c5e1dba2aec5a50ab9027e1f7809e86db0db461283728d4f0fbc2b245b3975a14e42d946a583ee209234ecf010af908a6437885f0451138649184e08d2327641d389c28ce32dc456e8b0a8c9b108c4c046018c9a18043dd866c8c0735ac33886028c4b3d7431243ab8a1e0eaa333c8b9175d198632d84d482b70bbc0ad8de08a0337cc280465d89f2196e7858f128cb30104109465591b61c8225fc3e308ba086224dc2d1093612fa324c86f10c608a2323c3e307b20862314cbb30a26241230fc195006d186e3d7863c8c2f07b45c546039482252c20a45d38a6a0fbc2394305975e0c141e183008b9f0c3416542a982aa1b7c27b82a88b8b1a943ed88ec8b6b297c45d875885df0bbc5fe86f3164200ca2d9cbad0196096c11445af975616f45ad45a98c3e3d922bac21d0ebe171218acbfd10a6099200ec3c9003a0a5c18a457393da272c4e34389961a214c21143838e860e0c1c48b188abb017c3bd42b38a1e0a941594547854a0f4c2a345538ba61e222a3cbaf059e154c109453f9142273c48045298c46173a284cbab0bc22ce4387426584ca2ff43798b211059140618b8dfb0de6056c6f0882c823b1bb408e43cd884a10b437a81db0799061e18b818689f33cbc39544d99e5e1cea26acf2f0e0d133e796873a80572b0c01544a795863c62251c99b00550ae615c8e3a891f0ae471e400b8572002a05bc0b71c7510b605b8e3c884b02dc005426784ce16ca211c2670b6910561338e3885df0bbc2d7441185de1b3a132c2650b5d0f3e06483ce82cf28ac0b342df8ba20b7a137c53904dd0a0600a8280813f0b04550409b8136027a1a2c3d7113d0d061a08344822f045c5d842a385a20a8a0fec1fd17590fee45788aa822b04545d643eb969a2eb21dec2bd0e090ede18c83bc85870fdc4fd4041858601020bac51313f9052e0ba814a80df0edc03740ab91a21c32054c0a90155053e0c5814e879f1e2436d874c823b1bd408e41c9847607221e6cc050e81047608e8740862f099436741db9c8616f459a41b1891a06c20bcc31702f107662d087f882cb2d9c0ec81db1749052e0b2814a874324f44a085a8873f13e428043919756212c2f087b9172e1802078c8890bf5) (q (ReplayFast.packedGroup 6 0x8ec1f58de1103a35ac1328e3711523bfc78988ab085a076c60283cd0946129c33080bf01aa18e445c875b139e3e140bb863111422b1426587fb0a7e2ee456081af048607540e781d70dba09045f484cf087e3d1c12282850e9224dc1888b1916fe0f0c06940819f8a020478985470cb63d1c5f48b4902b902060408f711ee622244cc85fb021902060118fd510721c345708fe51fce17ec22a8b8d08ae2604057834f17d23d947a88f531e8e1c5c14283c101020c6c1a980dd08450436049873681f31e1473788ab013e37845d4881d1ad609945d6823b07d60f3421681db180a0b7477b84a31c5a38dc4548eff094e19845e68baf01aa05dc11c84690b022be412e87af03ea07dc4e787cb1fea1d947858f13088e3e1407c84f309ee12e453a8f47070e2fa44158f511f8a0d343668ae1021a1e1404f8baf179a03545d48bad02ee16044e784471f0a39bc11d83eb1bc220746b582651c5a38dc45488ab085a076c60282dd1dee3bfc253846904ba08e407c84f314ea13dc7a3882b1e163c4c5f48f51069a1b3457084b9070e3f140d681f503ee1f2c7fa83cd0946198431882a5089205843ea871314c229ec104410d9faa101a07cc785013e2ebc5e680d517522eb40bb8581139e111c7c28f0b0f5e08ec1f58af908d21d940fa81f70f963fd412e82391cde22ac6f0881d1ad609941e6842d03b6301416e8ef7094638b471b88a91dfe129c330864f16aa1de407c8785013e2ea45d6823b07d61ebc3b2877901aa273c3228b39158a132c5758a0d0aea071c36c858b097d03e62a58fc504ca38dc4548eff094e3c4c5f484cf00463f5424280231faa273c11d824510e20eec39b844d09a22c74229893704e202041e1813506a603e41f28913021912167a38f51069a1b345708406888f2eb45d4846904ba05dc2c0823904761fbc41b83c9074a08ac0ea82cd053a06bc14889590d8a1a8a203cb8d069e22242dc8b1d0e6d0eee48a85bf015617d4449420989ee3d1c3c28e6f013e2ea45d6823b07d6378440e8d6b04ca38dc4548eff01aa10fc38a8fd50a1e0e1a0d6cba9047605dc0ff8209036e0a4420d81ac870f2ea445087a3158a107406c434f8e26298453d8fc90e723f647f7873a85bb2ebc3c28bad0082027c16e80b905190b763c28bad013e2ea40bb87bb0b010a361ce8344834317dc278418f84ca38dc4548eff1e262fa47a887f7069a2b8453086f51f92195437b879c81ab03543c28bad031e02ec05c8a8c831f1e145d6834f01aa12f4295852f175e027c5d481770472063c5d88319175208ec0bb81a10b4e0a3420382dc869f03543c28bad069e02ec05c8a8c869f1e1404f8ba9175a08ec5d780d502ee08e4234822f04ba07dc261818f17620c645d4824503422a342d3803f080e102c3a242dd881601ec4ad8a8c81b32ee43a240d58f0a2eb45d8845b0f0a2eb45d880a505ba027c25b8baf175a2ec418c8ba9047605dc318866303420d3c11c81d101aa06bc14280d90e8615321a7cbb106320e145d48177047618c4295852f0b4e24dc13882850e4a1dd41a7803f029e21f20d0c63117620c645d48495090a075448b81a1035e1dd41bb84b5009a276414886c50b3503563188bb1063203545d442dd8f0a2eb416e809f070d05ee3898a7b0e66099471b88a90e1a20e47fa8ae102f62e3477b8fed1dfe20947898fe917d23f647a88fc9069a298216ec785175a2ec40528f491cde22ac04f8de1175220746b58265085a08ec1f581db180a0f341178005005612ec26981f7175e07d41dd8ef70e0a1c4c77f88711f0a1ebc0bb8af90eca11a412e823905ba3f5418c87cb048a22347fa8a751e1610fe7898be91ea21fdc1a6871a870f02ec5d88319175208ec0bb863109ee158c189828501ab035453c8376869b3d9421e8f5c85bb1e145d68bb10ee105860b08447087d068631881a106ed063e5d88319175208ec0bb806f069a0b7424385a681bf2db4302409f8f0a2a2406f8bad175e1e840c78535013e19144e78859112e0e1a42cc0df0c8a18d454f47a18f42287454480df0c8a2bbc56f84c08f43037c3228635153d16a63908ac10e1912967e2870d1072115457089910e421c545868be90b510c3e42c800685e72b1c4d54191894a0bca06fc0df11a621a206fc785175a2ec406f851308b5037e3c28bad01be14d4388885e82bb152c0ae87a0831b21b44fa867081bf1e145d88bad175e158c22d81f503ee2b7c06f80bb07e622f206fc785175a2ec42b181f5175e07dc3dd845b15be234c566850b09ee029418c80df0f0a2eb43dd88d316aa06440bb89d710962bb42aa8b490f11037e11c88bd059e08fc1f98475031a14942d38271126e01341e18291069e23f406f830e917b234c43384c10c6a01f40ba488d9762113458e8937111922ee1338b5a89eb14ac27a84e685e7097417948b9922a16fa3ddc1f703ea1eea455c27f062e377c40e8d6a8d2b1a2c34a880e90e321c448c489f9fea15da27dc53d0a7227cc27d48938c72242c57c86ef12bd22065d68539182115e627b857890c713dc1fa88cc8e3b187438e48258afe20923e5c2cf0f95209630f8824909b13dc5bf418b975a062c0fa8a1a8c0b2744426860490bf2b3446983dc90a72b84429473792a23bfc3ad8f1314f62fa4399873f0e6d16a618d85a914c1194640a86508ff3) (ReplayFast.packedGroup 6 0xa4c5d68629175610f20d6cbad0a72096c2d987dd035a2ea2149cbab0e4621042cb8a1f143a228c2e3428589a61c4a132c8b710f1095639b80af1e8e2ec47ae87370e0a16a2127c9e5142e286410c88d714b1090e5978adf0de2269c35082fa847326046b58d571c6e061c301422f95c21c4c1b187330ff1085e2a78a7d183e153a09ec177057e0174068813c83b31bc443381d8841711343e841b596de06d20b0c61d181e18640b041118222166a104c2d30c1d07ae4f9871c83ab23441ec41cf8afa1c320dbc293066e3d1c2698354836b2ec47a484d3104505767f28fe717d2115c0ae41ad959a06b20d9c53507de07aa0d6c8d31269063e05b86b88317147c514416195be234c105891d02c105ee7e2864b1dfe20e47898ae109ba2e347e4873914c219547b282611ea214b45f485770e4217f20b2c51f0b99058e56f88d313ae11bc57386270c46058628f8c0a82bf1c4442f415d950609020adc8670de210c42d0813e829f17ac23b410d844e125a081cfd51f8a3fa4363845506be1c84184889b0d8503f63cf8a7281f3032c1d340f5852a2ca2078cacf02bd03ae2938755056d03a67e28bb11e8e192c7a886cb1eca29ec3668ae10e2a2e3453087391ee23dcc4448655133220f417a40dd8c261984185896281ab2c344a580d481b7033429d40d990561c3206bc6e7055903566ab864c81a71aa433640a7819e0344374409f8822056a006c00d1765011e184804681232b341d040419752212c2aa400d91a61e1404f8ba900822eb41fb83f50a9a11a40dc800c8103100c202895a801b1e145d6809f175201041fb83f50a9a03541f78177047619144e78a21010200340fb822b110214f4329891d145102065d481af007e2a32026c4cd099208ba020c8d30f0a2eb404085390a5614bc604853d01aa027c5d4823b02ee2ebc0208ef709f6273c7ae8b510ca6013405d80b90c7203f4048804d01b6010477b80d50f0a2eb40408539139e14d429e804d1e1639bc455809f1bc22ea440e8d6b04ca10b428981db180a2dbc35c833d0946140c5aa865309f63d740bb823b0c623e147fa852b0a5e06bc0e881cf03ae059453a86130e12029c4e78653123a2ce45068ac50dba2bac2658ad701d22dd42e886ef0db225742ba40a79f8a29ec0538acf0e8a38b40a88e3701e2153445480dd1dfe035c7898be90e7e2b8426e8fc914c23d947a88f47050a2132053c921123a0a541ee40918aca13947a380d909de38b405380d302c61534030829d01220dd41c180db035d034e3c28bad0a723e147e288ab013e37845d4881d1ad6099421686b91cde0cf43b78c05094612ec3848a7b1c6e3c2c29a8ff50a5614bc29e823b02ee22a477f87051e2620e40868852814f3dc47b98885133224e41248917159e26da026c0d50f0a2eb404085390a7a01044e7865316a214d427d88ab013e37845d4881d1ad6099421686b91cde3bdc19e8f851fea14ac2978c09047605dc11c846904aa076c60284a302061e145d6808108be1e145d680810a723e1406a85350082273c053804d10f63f1427d8f5d0a5e027c5d48177047214ac2818a751156378440e8d6b04ca10b435c8e6f1dee0cf4234825503b630142518f0b16de184c11d853d0ca6034c5678917110a1c2453d850f1faa2ebc3188ff51c5a38dc4548eff01ea03ac7898be90e7e2b8426e8b8d1f921ce453086551eca09847a8852d1e8e15dc4a183c11fda1a8c07c8452820715942728f4701b213bc25d8e2d1f8a29d471b88a90eb61c1453d81b9081e3f94785818f01a60e3444240f986220f92078cfc50b7a390c7ae82651c6e22a477f8f1317d21cfc57084dd1f9229847b28f530e2e0c6c4c0842281a7248448e829507b9029e3c28bad013e2ea40bb8469047606e40d74041975e1e145d6809f175205dc11d80810a5614bc053848d0206010414680b900f611a44478367070606dc0da829705160c0c2278b1907860be2040c8d30f0a39bc455809f1bc22ea440e8d6b04ca2eb411d83eb079a10b40ed8c0505ba3bdc251808106323d1c25d817706561cb4127825d01aa0c9c4e78f850c6238b471b88a90e0a034c2a68639042e053c27e82c3117218f45d78f0b0faa3f540d98f5d09e60364277840f14ea3f147f2817a81a71e1404f8ba9175a08ec040817706561cb4115803f037206ba040cbaf0f0a39bc455809f1bc22ea440e8d6b04ca2eb411d83eb079a10b40ed8c0505ba3bdc25180d502ee18c45e68e2d1c6e22a477f84a70cc203e405f80bb01723e144e7863911723d743ad808109e613dc7a380d31fea3c2c78980d91f8a03c453d819106660a74086873f1ea22b847b2871514c2222456087d50bf602bc48b8737082e3f540ff8160821b2ea45f48a491632036c0d740f19f8a39bc1328e3711523bfc78984f71e8e13cc3ad84a7175a05dc287850b09723f540fc8a7517d21cfc7a88ae1069a0d8c38a873701e2298206ccba911422b1420e841901b1034e5d68ba902ee11f43e5818b058605440d981aa81031e145d6809f01aa2ebc16e8ef71cde2ea411d83eb1bc220746b582651c5a38dc4548eff115610b40ed8c05094e0f34251866101f202fc31c88b91eba3e1405c80bb179a05dc31885bd1c8618f432780230f5e07d41898b550a163f543e58ff51e163c4c0408ef70f0a39bc04f8ba9175a))) (q (q (ReplayFast.packedGroup 6 0x38b471b41578d1a05d20a5c021175600645d6806387d22ec42f08c8313ae2ebc29e85dd0c3a191430c831d054a00a4287863d13421d841cb8235065a23840cf8897145607fc2e8821900c62c3a053cbab0042013400c8c830a7a02347ea8e6f1dee390c6ab84110b7a109419e8f4717623e147fa853d132e17746f082ef085a076c60284a3097603a44548e2d1c6d02365d784a102960fa45d68177176217844eb82a50a1e18f41c9839709c208d4110819f112e1744031c9d70c3a270c30083d5004e1a3a026cbab0032320c5d88b7116da275c5628aeb0a7e1724360858b135e093c031402180422ea400c853d009a2e4c4698868809b00845d580a9176100865d68629175610f47378ef71c86355c2088bab0b7a109419e80190a7a2eb4114815d04820c7c3b080a70fba02344378b55172628844dc89a7136a275c7e281571faa3c2c5d78ff51eba008426985031eba39bc77b8e431aae10445d585bd084a0cf400c853d0fba02344378bad02ee07e4026825b0d1e08f46b586a11c5a09ac53a898109a202dc11c870303b622a46028eff16de3c4c3308be90e121cfc19d87330caa0bd429685771fda2e340d689751ea21c5c7a4831b0f820b42010c3c90a06134c6f9809f10d22bfc0ba842d0526378415385f7180a00cc1b684a316de0dec1bf837903c229044548eff01ba3c4c384802104a2082453a84531e922fa439f8f51067606b438540219e163bdc7378df31aae00cc04f8a4111523bfc78985bd1c863f145d78ff51ad61a8429182d313020084049871710723d4c4ba833b1eca1c5471681b684830ea411e848a841313dc053831f06720d0c104826e82bb2eb431480190a7a055c076856d13722eac5d885e116e22db44d880b1115a2b7c30c88670de2147c58486b514ca04fc10b85d10b3a05ac3e4873c81d33d747e28f0b175e3bdc77f825501d23c4c0ae4229975600644d885c9063e2b144eb89b9136a043c5d68157141a216c29e822901961f744378adf0de21d845c980ed02ea102420682fb0232176c1e84229975600644d885c9063e2b144eb89b9136a043c5d68157141a216c29e8761014e2d54114824281b3090406c42dd8a3a17c42338de111750b4e72184f90afa3d2429185dd1bc1055e00c853d07d2209a089c9e50bc2028c08986e502ae2d042e887f114cd006600c8bae85a3378421142ad8bda205c51c42939c5a1dba054cba9109616544eb801d0bc22f04054420b9faa18947e488b51fb220947f4820b166107ae543825b0fb906b67ae84d30875006608581ad175a006446981eb052614d40b042938a261d843de861c83d706b43148bac835b2eac3c28019175618743e08ba9035a2eb429a83ef13ca18f42b184ff052606b45d685350c3a00645d587c11752234c3de876116aa0fbc31e84ff059611f40c289e5123a24840f58619052a2b7c5aa85e11416147c2e8829906ae10ac0aa83d10a9d0a4e2db88e1036907ae5d6847d030a0fbc2f082d1093606d420d8adf0de2219c1e88b0512be19ca0e2c84b0bc218f435e84ff112e219451341b5830a11f401885d2835b2eac3c28019175a06b429c816080432fa40668d5709522fa40108700835b187446987bd0ec2143c5aa801917562b7c37888d30a0a22b430c8645031a2d2428f8777145229941ab891d042e08742b9859d14fa1082054cba901521654566864680c7228459c89e50bc2018c2b086d9038a2bcc523417b94e2161208acba90b2a2bb44024019803204545d6853517620c6425641158f0a2eaa089c8f30c5901a65d6885d0229006600c8ba9159a1c44469862e803b1754220401983d600642898bb100d213dc00e88d306320a4c5d68ff5098e2e2427a852f02be0fdc1fa8adf08da39bc77b8d5708223784177842d0d720cf45d88bad0ee23f5418c85130e9a3f147c284d31eba3d244c084450e3a221c7858689022635ac19484150b62301425184bb0e1229ec0bd8e2d0a39044e5d88bad0ee23f5418c8f5d1cde3d2412b88cb150e0f141bc837d046e114c53a8e2d0e061dbc25d8c05036900661498e6f00d200740f58f5d175a2ec43b88fd51dee2eac2de8d570822390c212833d1f8a234c4eb8f851762134c7fa8f490c3218743298867115a3c2c08989c91bc20bbc21686bb180a128c25d870914f600644548e2d1c6d044e510851f0aca044c0ba4069941a2cba00ecbb103d6134c18c8f5d052639bc5d68ff51e922eac77b8d57082214e41698fc509ee1bcc1db8fd515be2b542e587290e223784177842d0d720cf40348b790a261d3400e8d6b09da1a244c0841508722aac2d88df313ae1a3c60287311c5a128c77f8705073e12ec41c8713103e0cec7a88f6506c22e3439c861d1e161e4458e80931fda1c5c156406985262eb429c8bb105a613dc0f58319076e2b5456f85cb0e2237843948fd51f8a0f242698f5d1fea2eac43386f101da29744af82a70bee25541b6850b06f20dfc1bd86891e9239bc77b8d5708220bbc21686b9067a1aec60284a309761c245d585bd1c862eb429c8bb1014e141c034823d1c5a114c71b88a91dfe1c1441c833b0e661954130852d0aee3fb45c683611eca3d443fa831b161a00cc19481ad1be50b4e4698a0d11f10ade34c86930ec500667e2870502f620e400c8ae108aa1f6a156c6c309560d5445941eb83d6) (ReplayFast.packedGroup 6 0x2b7c378876509a202d43868869000a1c120acce6f175600645d68bb303da355c2088e2d016e076c6028f491dee08e44548eff0e0a2ec40948019175a2ecc0f68867029618647a48e6f1dee355c2088e2d031e0cf45d580b703b6301425184bb1eba134c38485bd1c863fd43d788d30c3a22b40ac8bad17621dc20accfd515be1bc43b284d1016a288426688691bc2044c18d881f1ea205740d68f651f0a0d8c399865505ea14b42bb8fed171a0ebc7e28355162e1b0c153815912aa17dc3d6415d976204a41428f491ea206b41b18f5d1eca134c42487150ee214c47ea822e82b33bdc2a5858282972eac0a58019175a1ebc39181fc82972ecc5d88bab13ae051c5d4859510962b3400e83e10db61b5c1f187df0911051e00c81f703ea0fcc1108c0907de0b3c0a28adf0de202d600c81ed17561ebc30e88ad10ce02d422d414588fa0f9c4a641299eba134c41c41139aae35ac4c08422821f000414a401980322eca086c5e10fd903ae6ab80ea820711e414f8591053e166426884550bb6074c217866881d70b744c040dd882a392a010c5db0d521ffa00cc01916f60082069c75f05f6298c5aa8632817b2b7c0b440ad8f1e1e2c2a98984814f143c04a89ba809b176c06940218042006429e83ef0ac600840268bab13ae2ea42ca884b003a0fbc00c853d176217843e08bc1135e0712031c1750ad9013601083ef003214f42b180a717562eb40108185003214f402686f917620794469885100c5029e3788bab175a00840c280190a7a013437c8bb103ca178454e8aa5152a234c1f7885113ae18f427f861d021e16740538b5509c21af42f18128814f2ec42f08a2713ae1ad45328b9d028a1ea42e8821d017a225c093406397562ec42f08019152a0fbc4eb853d0a1e0b2c01485cf0d7a0e5c1968843112e30740868218809b2eb401080190a7a234c026892f0c52006429e802113ae234c026892f13622eac5c78bb10bc2197c4f983ef0c3a219c089404d975a234c010847d07de18744eb8185003214f45d585630c7a2ec427f85e1009a18a41ca832f06560cb44e18b2d033e2ebc0c082cf03e20544556813b07a1013600c853d00420fbc2b18f471cde3bdc6ab84111c5a063c19e80b7047216c460284a3097635ac4c08bab176217746f0863d09fe3d7430e88ad13ae390c45485bd08463bfc3ad831b094e207c39f8f511eca018c0268fc5067603ac00c853d175a00841f780ad030a07e42b18f471cde3bdc6ab84111c5a063c19e80b7047216c460284a309762eac454875b1dfe129c2de8bb10bba37846b589811c86108c18d881f0e7e18f40268fc50676018c7ea84ef09e6029c7c28ae1171a1ce47c285bd0bba37846b589811aae108c18d8ef714ea0374785871681d7219c7e28fd5176217847a38aad154a2a745b68b71175e03ac7858361171a1ce40818867136203b43158883117d040e7c28a611f9222d47ec882502061b1c78f86ec815b09740568bae81bb3d74361820a814f05645d740638a7a0fbc2b18bad104e018a013c747095d00865d5802101522ec45d48019190614f443485628043006429e8027004213dc2634021975610f401384f71cde3bdc6ab8411175600640108c831f0a3c2c5d78ff5175a14f47ae84d312760c642b18fd50ec22b5443183f716aa052c00c853d004e0c643b08b550ac60fdc010886309ee24ec56a8fd509a63d745b88b6d1906275c7c28f0b175e3fd45d58d571116029c6b589810c3a22b40c380dd0c3a22b456f86f1011903767e281471dee39bc5d58d57082235ac4c08187085a076c6028b6f1c8616f4212833d09462eb40bb80190a7a3d742f085dd1bc20ca420a88a91dfe037406c870d0afa0c6c7168388828f3d240a3832910d237820a5c09f10d22b7c378842d1bc20d5c53281db180a2dbc0ae89d7158a10242068a3b146e28f4538885b0906040410e85991002176c0a581a682bb3f140ae8a870fba21bc578816682bb3bdc7218d57082216f4212833d013e10b40ed8c05094637cc2bd861d115a2d24454860d09a23bfc06e815c82cf187437888ad0d1a2d24526877c82bb148c0e7414b90a2157a0a3cfc51cde3bdc7218d57082216f4212833d085a076c60284a309761c2453d8a4111523bfc3828f131c5a129206ccfe508f2100c20283d0814f07ac5d6408d96920bea013c01900422dc45b68c831fea2ec402680a7011a03640108bb1132e023400c853d1756008464180a713ae2ec41f4832f0bc214441cb819f11c20ecc5d78bad054a00a41968167145618743e089c3004a0f54013868f0c9216742a7867915be051a06cc9971faa2ec44eb8f85003214f42898761124618744e18bb117561f046f080190a7a144c3b0832d175a0cac51585e11cde26043ec80d90a2e19fc4cf86f881b33d7477b8d570822027c21686b9067a37cc7e28f4717623c2c5d78d6b0af616c460284a316de12ec07487311c0e264400f88550eaa115406c408d814e00840268bab0032320c5d88f851fea14f444581f10c3a1f047168de1011a3f544cb8f471cde3bdc6ab8411031e0cf405b82ef0ede301425184bb1c6e006429e80e90a2614743b0832906562e1a053c0211762265c0a58fd51e8e39bc77b8e431aae10445d585bd084a0cf4053809f085a076c60284a30976008402680191f0a3fd429e80e91152)) (q (ReplayFast.packedGroup 6 0xbe0178baa81f314e407c40f188fa03c20a6c4f5176504ae3288baa818f0e24063400f801e0b12004cb710011037e0f48bf8814b2b2c06f409b814a2eca03ac12d091a0bc4109405784be026a024cbaf025a0c8414d82b314020f4c1528a2b04260dfc1bc837d029a0d9c10d81df00ae012403a82f902561702004cae30011029e18c84af10e60ff43a383cf067e029a034c53d0a6a01a20a5cbab1096274c2f08923123a248427089e70f5e052a05ac3f9016906065d88b39123a1faa0aec2b3025a0d12075ce2d1aae37841778e3701d62eaa0a5ca2707221b5c2b8410981fe0422028c05103cd02a642580a8828f15c409bc5890f71045e3c5878f0aa5044e0c3809e81fb0bac07e821c816b0b0432140a98f1a163c572401d909616544eb801c80b7390c2de8206803300645d7402f8bb62632010c5e90041006600c805b01522eaa00ccbab0f0a00645d6802f03da2eca017c02f175610f2017cbab00b617844f2802f0225023e18c8af50e32023c05a41138c3a1f62074c31903ee0c4c546829d0e95032e15385b4816b0dcc1538b98805f03a47fa80190f5e2eac02d8137175a2ecc05a8e6f1aae104471680b703b630140a580051dee3bfc2538e430b7a109419e84a30cc2034c56f8c090de23f542f089e50c32219c235861d031a147c3b2813f09a22d545a1811700723e1408984431e160f5406589031f8a1cdc397802f1219032e18c851f15be0e040654117913a060201cc3c9064e1fbc3d78adf0de211ac30c851f10ce04fc5aa8765031a034c46981f7181217844f2823509ca2a340c180d1006e0d9408b86f110ce04fc5aa846b06720cd41ba85f7054e203c4ca82af1026200451481bd0072269c12541178f8a22dc065c965132a0abc06583de81d3006402d8bad1766234c56f81f503ee302437889e5059e0fbc0da87cb052203a42c880f7020223fc54c88e281d32eac5d98bad00321ebc02d8137016a051c0fa81f7059e06d414887c50bc2279423e81850ba6081460483ef0f9613fc06988d315be1bc44f2861910ce11ac30e818d0a3e1d9409f8b550ace0c8c5a88443152a2ab44f689010346249a05ace6f1756355c2088bad00322ecc71680b703b6301402d81370296001477b8eff094e390c2de8425067a128c33088d318123f543d7815d1f0a02d408b80e900b624845d68019176607d40fb8137030a0b3c23e81b50522063c0db40e99fea03a20dbc921123a0a545d580d311a62b7c37885e113ca00643d7861910ce18740c687d904ea032c3b2813f050e08745a1815511ca2caa05ac05b026e2ecc5d681471242247414a8bab01a62b7c00c81f70de217844f287af0c32219c30e818d0fb209d428f80b5027e0a1c55c8a8d168605545678abf03062caa0aec05b175a04dc0ae418f952215bc28f415d93461a044d989b11242247414a8bab11a6034c56f86f10bc2279400c87af0c32219c3ec82750a3e059409f82870d6e2af40c28b4302aa2caa09bc15d175a00645d98c0903ee07d402d813702e63fd43b88e6f02273e1400c87af1756234c08b8fc51aae104471680b703b6301477b8e430b7a109419e84a31e8e12ec0a580050eb629ec77f84a70cba378460485e113ca1864433846b0c3a1f643b284431e1606dc0c7831b022619fc15b87cf0b3906de2a2819f0301063e7ae8ef7103e1cfc7a88ae11eca1c54367875714c1060644b80cb043905765d68019176630240fb81f51756016c09b81730f5e234c3b881171f8a39bc77b8e431aae10442de8425067a38b405b81db180a128c7a384bb07d23e1428782a50bc2279449189e7124205741ea83d31ad608e430c88670c3a1f6445482750d423bfc3ad8299094e29ec10e89c50a3e24cc0c0415d80b62eb45d980191812143c5d583e91246279c3b882a506ea0dac4e285f702b906060a58de100321ebc3788bab10122b7c490891d052a3fd406988d31eba16f47218d5714522ae45b88abf0866108c18d881f0e7e3d445708f650e2a2984116856b1076215c4074173859e05120aec61d02b904de5d9850f175a00640fa81f718120a945d5805b0f5e1fbc19383c907560dd41b585f715be0c9c2f089e511a60af431d83e90ee2008c08b84ff138a04dc4698adf136224744d98c0b052a295428f8173147104de11a88e10c56225c198875107160a545558a2b044200dc28f821b026e2ada0b9c587100105765d585e113ca00643d7861910ce1f6413a8801167500be423802e82b31d542b588570f05039e2ca884b159a1c44073414b975616543e08acd151207542b841178bc2279459c88a1158a172408b853f099615bc13a81a31002164a069cb6d0a09016e5d5805b0032034c11287af0e4607f2069c05b00322eb46048bb280b7016c3c28baa81970a5428f8be70431016e5d68bb300b6006450a405b82962ec45d680191766056446989d709a63d747a48e6f1dee355c2088e2d031e0cf45d581ed016e076c60284a309763fd43d7861910ce187445680d317561874456801903da219c4698bb10f5e1fbc06586f30626016c462829f0d521abc33b87ad043a1f7c55f8ac9031a070a069cf8502ba2eac5d88bad00322ecc30e88ad03da219c0a588d306321ebc56280d3176224ea069cadf0de206343b28a0d0da6034c4078b1716da20041558173128905767e2893b1faa) (ReplayFast.packedGroup 6 0xcac1de408b8c3a0c92042ca8913a615c409b8a9e80ef2ec44e985e1124218ac0cf884b0bc21eac03b86db102a1f9a03bc9d30c46109c163403d9eca00f2031c1f503ee0d12027c9e302d204642e880e30cd500f6530803986b61c1c0ee808504c1009658e81fe80373f14045400180022eca007c55d0235000656f8bb10de20004388884b151218744e98645031a02942ce810d15de04dc28f827504322ae422e87350a9e085c3b940019762000400d88670de22b7c5d680190c3a274c322891d052a003c2d1851f04ea174455c87b111ea043426f87cd101d003e5d48019091a191414a861d10ce1bc456f877b0f0e075c0bb81490d5e1ab4007813b1571003e0c685e1039a16ac0e085990362083c2e8883b0541000600d8adf17622eb40588039000214f429c8af713ea27b40a0861d13a604c44de88d90529000600d8039102a038443386f115be2ec45d680190c3a274c0c6803d175200645d680b1007212345d889d30c3a219c2f0806300ee1ca414a8001004a1694339859d07a20544555800f06261a3a012c01b087a3d747a38d57082239bc6f082ef079a10b435d8c05043e3c2c7218039175e02c403b8295030204e432581d31f8a000438f8aef0e4e147c3948bad10ce018c193818d1762274c30e80e1175216f43788adf0bc200640128ba9003212344e9861d0bc219d428d859d07a216644288151035e2aac06b81b9118100964e38b6d009e04f418980ed0ada16cc28780250d3d013e00c8baf06163c2c06080c909a221546f08adf1cde355c6f9877d00661d5441c8e2d06762c3418d8aaf01123d941b086f503ba0bd4296889703c208d45c680231fa900f622189ed028204c4393871f0e52013c5b68a93007a19d410b895f101e2d0c47388a704a618443e388e9021900f65d48019091a274c2f0859d07a2052442381550f2e00f430841578f5a05d43b0414993a6167414f88510bcd05064f6861d102a219c378868b0cf21a544af859d0f8e2d0c4278847114e2efc53b861082632ea400c848d102a219c37885e10ef61e1c3ca81d702ee05043c985ab0382157c2cc884f0a36229c5a1895e80ef2eb400d8867087a00e4058806300322ec44e98adf00ee168c28f8ab911ea137a03bcbb10bc2274c0588baf07920c9c5d48019091a063430e824910ce1bc456f877b0f0e1e540bb85290282052409d8ab90262080403b88f5003101de14f866511ce01dc5a1821b07562992031c7ad00c504ee0d8851e82631ec45bb40598daa1ec201cc01b0162219c3788adf176217845d680390a7a14e457b861d13a626f446d88d915de147c14a85d10f6201643b2821d033e1f5c3e9875d0b3900e600d80b11752219c56f8bb1175a18744e9818d00721874456403982762ec45d789d3016210f43788adf0bc20c9c06c821d033e13fc0118619113a00e428f81308277110c4f686190a3e04ec30e8bb10bc2006447a88ef157e23242d588de82772ae438f8295097e225c2a7821d11be16743e487648273355c6f082ef0b7a39bc5ad8e2d0fc9037e0ab8afc81b3219c3b28b490f5e03b2045c35b0e0e077417a80858a5a07840f484491faa20ca00dc01b0a7a2eb429c81611761016635585a1053e03fc3c3405589d6310c2f2401b80362ec44cb86291759006e5d885dd0035009610b8a648037144c5d681ed1762178400c8ba90c3a037c4e98761091a0c34195832d088628ac00d85170ed62e1c33f805507a1006e5d4861d01be2ec44e98bad03da144c3b0830d1e16110c1ea832d065628ac00c8baf06163e146ab84111bc20bbc21686b91eba00947ea89811e8e39bc6b58329038630141a3821f00362ec44e98bad03da144c3b0830d15be17845068a3f03022ae4058829480373f144568085105207c4395885107ae03ac021891f0b3a1da432589db0d6213440e98a7b0e66077417a852d03c22e34570883911122b0400d8058810b37846ab841105de10b44c08d6b03861ae47378c05068e2ec44e98761061a087c785844313da27d47c28fd50bc23d1c6f98085166e0e5c59980d915b61cc4716864b073e074c5578a7b03e502165d889d3088627b44fa8adf0bc200640cf85450c56058406988f1053e04ec33e8679042e153c551808b02721b9c308808514c907ce04487331eca0774364820681bf18a45d640a1935a24844d88a28810b07cc453402987d20e5a012c0251762265c3148bac804b18742888bad03da2ec42f08025109609044e9859d10320fa41cb832f063a067c33e867915a20872012cbad03da00a42888bb100322ea45d782a50142274c1f4876101be13a41cb832f063a0cb41eb88e107aa28ac1218025010a0c145ca40a1893e09640504243975e124c18383008483212c2304239900208743728810845f274c49582d705c6110a104c82b0411082e0ef882b10722b841b18aaf01123d9453083af0e72077410582f484531ecc34488870d4108961d7873903ba0984105c52d0a620782104c73310720774103cae105ea2e340ffc1e10a5907f61a0839f1e020ac20fcc501062e0a020f5cfef0c3d07a67f7889e83cb3fbc2bf41e19fda227a0efcf01094d07767fa865483ab135436541d389761b2a0e7c6130e11071626a8708838710542d841b7948216c20d1c1dd09b1063e5f48f52830f15e45d940578a5e015a05ac5350169)))) (q (q (ReplayFast.packedGroup 6 0x7ac17a852d03ca3fa42688621108e03ea02fc29113a600041f7801917521204199876109ca106c11a899d123a083458285a5031101765d5805d000201a43df405d97562ec40c080498c8a00242ab4043800214d400c82c107de06d41cb88e0807b0ae432c4039891e1962013c1f9091d00060008baa803b134c7ae88910c9600e2009c6ff0b5d002656f80f480031e14000400781de04243c04001803a17cc024801d1766000418c85f3007a2eb400c8027003a00243788adf176617cc01e8001175a00645068637010e2ebc07c804316fa2db40098bc308de2d7c4b58571052a29ac53685370592208424e883b0b76001a013c4f7004e288450f8a1d0a3e116c577857104420d745d780f900c6233457389d300b901265d48a8915de012428f8a08809300745d9800109ee17cc5448aef06322b7c5d68019162a2df43b88bc308de25c44b58085153e15c45d786910442018c1a8835d09cd009e0008019051e00745d984f70de22d4c01e8bad0ee22f0c4bb8baf15e203e4058807501862df40b14007946628bc42b80070abe1e644964013825a20bc1908027014e004c5434043941a2d4c4ab8a290ab201c44578a31096500760008bad175e2ecc00e8b7d15be01f4024801d1906130200ec03d0092017c4698043003a147a02fcadf0092234c58a40438c3a150c2c4867b008501764ec8350809300f40008bad00322ea40248b7d17660c6402e825b01862ebc0968063030d01765d68bb316fa13dc61b831900321dc456f86f110ce2ebc096807d00c61d845aa81750eb2059c5324049976600f400c8bad17522ebc09683d300ba1234000828f0c3a0c6427b80b100c60bc403a8a87140e025413d804904b6017c290811b10a21ac433640498032017401e8001051e2ebc27b8ba9175a02c403a822315be1bc4433826900020c6427b8019175a00f45d48049175e03e446988670de22b7c02e828f016201d40968063140e09ec111818d0c3a2aec514871d13da19fc34b86930efa05d40e683fb15fe2d0c2dd866c80bb00045d98319141a2ea401e8bad00322b7c37889570ee22ebc1e9812d00ae021c5428a35055e25bc1538b55167a1b8a02bc8670632088c2f7804d82ea1b8a024c50f175e01bc18c882f00ae012201ec03d00022eb43b885f513e617cc5a9861d15be028c433810d0a9211bc28f85d106ae08e201ec03d1765010e4eb829e807b010c0af89811ad616f47378d571bc200f45ad8e2d04cd00f64c08d6b1aae1044089842d1bc2070c35c8e6f180a0d1c015800109a63d7402e8f490bae2ea45d6804d02ee00645d7830b0ee23f5419480430a723e145be818d0c3a16f456f88d313ae1b4c7858fc51c5a192c53d812915c200f45c680890e0e2abc0ee831b026e03542968e4303c204c40818ac90ab101765d680430a722df40b0404d975e37845d48001063226046b585bd1cde355c0268b5b01ba390c289874d00b901360218b7d175a14e400087711e162b7c7ea89811ad6355c2088113085a37840e186b91cde30141a38f8509a63d740c6861d005601345d680430a722df40b0404d9e92175c325812915c20d8c46988ad0da61e947e28b8d0e0e077409b852d03c23f947f3841309a229fc2dd804c807304a4044803880bb18744c08d6b1aae37cc43382290e61010e5d7804300022eb456f871100fa2b3455c4043975e2ea409e8fd5130235ac6ab8411022610b46f081c30d7239bc602834706520064246800109ee0a3c18584d31eba18742de8bad15be1bc44338c371c8603745ad802b019e3e140468fc505e201f4068804316aa2e645a48a65054e3c2c4a881cf14f603a4268873303ba04dc2968e2d03c2031c5c6831b15c22abc0a04043975205dc27b8c3710ce0064246806f01620c6422d876103221ebc0fb806307ae0b64021805d041a1d3c0d48c0706de07440df84050bee1d8c174881b07b625b2068cdf3011a3f1400c8bad00022ebc09e80cf1f0a26046b58d570822044c2168de103861ae47378c05068e16f427b8c371c8603745ad802b15be3f5418584d31eba18740688b5516920d5c306852303be3c2c0e78aaf14f60d240948ae1171a1ce40ee81370a5a22b409d40d18002006427b808d1f8a2eb45d7813d019e3e144c08d6b1aae1044089842d1bc2070c35c8e6f180a0d1c2de8c371c8603745ad802b10ce1bc47ea832906160c642698f5d0ec238b43d780c705d60c6c0ef81cf14f60344268873303ba04dc29681e1171a2b8409483491e162aba0a0c349025103a600c848d051e0c6400186ab0b4215241ea85c506fe0f044f0841e80fb219c27b831900322b5423f806302ea088403e40d18c3a22b2046c61d115a28345d6800109ee04f461b86f115be03445aa808c81a33d7400c8baf061626046b58d570822044c2168de103861ae47378c05068e16f45d6800109ee04f461b8e4301ba2d6c01584d31e1625440e78637141a033c7c288670de22b7c7ea8329063218743b08e2d0f5e018c06382eb04420c6c58b820b054e3d2411782750702240a067c2bf0eda033c06880e90dd104f65d680010ee104ee26881e0827320e43998ae1171a07740f0852d026f0bd45be8260807b3f142698f5d035a00f2098ca21176607b45c4403995c23d941b18a61044a00e2086c6a9029d038634e831480733f1401c40b187ea) (q (ReplayFast.packedGroup 6 0x5ca043c8670c0d02163f8863c80fb0a4444e83ed043a1cb443780f280b72ecc1f784f70ee21efc18c83f116c62d5402d872c80ef061411d856914261ebc3b2407591a6273c038889d033a09d402f4071843a28b43f1405f936e1f12014ca9516f62a945b88b6d155a2a742a080031f8a10f40068ba90de201345448bb307de00a40ca819300aa017c1c987af000d017e7ea8baf17660da40388f4707de39bc7c2805f11aa1d645118b48805300345d486f1009a2a245d988d3139e017403480751faa143c00387af0b9e00a450d884310de288c3c185df015901d65d4805d1e8e0034378804d15122ecc1f78e6f11a6273c7c2805f0f5e1eac31e84ff0b3e225c54f800880e30fc44f740079752234c2f080070082165442583d90ae22c943c7827680d3003402a405f809e149c7858ba900be3bdc0068df30b7a390c005833d1bbe09fc5d485f116ae10b435d8c0509463d7471687e516b61c140e98a7b10722b845c68707112202247b28a61106607ac131852d03ca3fa47f28fe71502288c32b405f8a96243459988b080bb1dc45d983ef001a13dc3df831916aa2d8c0ad404f85ce2ea2026c85708b100ce2a78b24802b2ea44e7861d0bc2165442588670cde19dc4af400397622df40018bb309ee30da001cbaf001a000c56f8bb1176613dc5bd8e6f16fa3d2477b8f85087a219c18c838500622ea46f0804f030605fc39482fd1e1600cc5d98319006a1a3400a804c806735ac7168032809f000c5be8bb1001a2ecc21e80311752091411d8de109ee0c641c284d31eba3bdc5bd8e6f1be616f4721800b067a3d247e28f851e1638b415c81db180a128c2eb8a7b006635ac05986f907a621ac1e28005020e097c382889102522b8400d8a611eca0224524846280872d244f140339f8a134c7ae8df30b7a390c005833d0572076c60284a30bae29ec280882d09a63d742de8e430fca2d6c382889102522b8400d8a611eca022406d801880630c644338adf11a618d4260851f08fe17bc0ba40039762000c017c6171765006652980e0800f234c4eb811480072ecc1f78bb109ee003418c877108b61e9c5aa8aad154a02f4433400197662eac001843d000e185c00040079756000c5d8843d132e18a2001cbb3000200645d580030f0a2eb40d98bae80072eac0008069175600c43788515005e010c3d781ed000613fc0198b55184a143c0038baf009e2eac56f86f1102e017406281d880bb200435a807c809f20344334033806200bc02180031756145400083ef08b613fc00c800107de2eac28a81f703ea0e6c3d7884b1762274c2f0814b0256193c19583690d4a08845348291151200cc3d7846a80672bbc042808b0a3e2492003c01900020fbc5d5851503ee07d41cd871115be1ebc378884b1762274c2f0812b000e00cc3528a6905222a240278641011606640fd40339756178400c800108f61bc4141842904f209f440b80ca80070064000847b07de2eac28a81f703ea0e6c3888adf0f5e1bc442585c300ba2d54612850f097200cc154828f012e019c513827b0bc217541a58ab306b20dfc001890713c216d41108a6502de2a7a02ec7af175600041f785150e222b7c22d86f11756212c5d889d30bc2052c0038464808700041f78031175614540218c2500ba13fc574405d80021c4461280330959010e00c800107de00c45d585150d4e2ec44e9814b072e23845d782c114d206540c983690ec100ce5d58adf0de2212c5d8807713a6178400380431756212c5d885e1144e1b5c4e9850f16aa2c2435a81430066051c2e8404f93a624740a38274808728740424033976224740b588de805f00c45d586f1109600cc3d7802f00862d542878a0d009d010e0188509176200043df4033806600c4378804316aa143c02e810514422eac5a4804e80bb010c50680311756143c5aa884b0dbe289c2ed86f1009f1c4456f8ac701520bea021c0310a122ec43538000806700c42848bb11756145430b800080632eac3c28bad006630945d78001175601a45d48019008602c4027812d13de00045d5806917522eb40c2804307de00645d782c108ea00cc027812d00c61be411e82370a4a142c42883d30902174c289850f184a140c5aa8bb113a617840188ae9052213fc11a863f123a24841c7829505b62624099859d0c4e0b942e8851f00b721bc05e404f80022ea40c2801909020b042e983ef00d22b7c2878c250a262d54378861d10ce2d2402784f700fa1e9c5848a6506ae071c15380e8809f219c30e86f1000201a45d889d30bc200c4148804f143a23640b88925040a138c0e3880d0f9e03ea027c6f110ce257c2f78009160a0a5428f804e80872eac56f80330a1e144c5aa86f10da225bc538819b031a18744338b490a9e1d7c2d082b501fe1e643bf829e80672eac3c28001175601a4019831909ad00ce5d6800107de00645d780b1175601a45d48bb113a600cc096831309c2010a019c001175601a402e83ef175e2ea400c8bad030a120416085d3176200c414885e113a63d1c05a8fd51aae104471680b7013e1dbc7378c05023a2b7c0588fc506161bc42de8df31bc200cc7ae8d6b1302063430e88670c8a03ac015805f064e248c7c2820508861af459b8b331e1627b43d781ed15b6192c1758e4300b607f40e9818f0d8629ec7b288950d9a24c41ad88330e72) (ReplayFast.packedGroup 6 0x17e5d98319175208ec50985070f5e07dc02f86f1141a2b7c56288d312de04fc4068a6b13e20402034cbb306322ea411d8a3b12de017e5aa845b0dc61e8c20682ec809b2a945568b7b00662ea400c8baf0476003402d403381ce2ecc469800315a6006401981ed009a000c019802f05e501365d88b39139e22842868869065d00ce00182f3153a000c4698637009a00cc00c805c809b2b4c5d88b39139e22842cf404584ea1432019ca0d0005001e433827280070064001800716f62ecc0f685130ec20cb419580e7175228ac60982c30406286a00cc53d1765000e5d9800703da2df4289876106560cb45bd80331766001c0f68b7d0a261d8418c830d11a6000c434801880672ea411d8a2b182608c410182c280332df45d9851303da0e5c00689cf11a62b3442180190e22191431a82df0ba2086454d81250dd601c2014c9cf0bc218742ca884b033e00ca00cc9cf119e225c2864007800e10f200ac6f1159a2a2403a400795be3c2c77b802916f639bc0068df316fa001c00a8e2d0572076c6028b6f0b7a390c005833d0946215440a80c91eba08ec00189cf1f8a3e1400c801501920304268800d10aa09247ae80071e162ebc77b8df30b7a390c005802916f639bc19e8bb316fa234c7e28f8509a61dc47ea80450e222a8c6f0827f1c5a2d5c15c87e50d760aec5ad84a316de22440e28a7b0e66077417a852d03c22e3457081290692068c333831b161a20b46b583d3011d00667a3804d0e221ca438f87271bc209d413f8b570fca2d6c448870503aa29ec00c8b0d105a35ac37c861d0f5e0adc221404d9e163bdc5b7800d1be616f40058e6f067a128c71688550192273c7e28f85009a378413f805f16ae004c58688910e0a00640ea8a7a80bf1b946f9882d1ad62ca402082110c3a016458f40199dee3c2c5d7831b00323d943648ae10036298444a888901261f82026c00d00a901165d983190ee20034372824900d2013451083f707ea2adc4058acf10de220c0ab878316aa17dc3b0870f042a0112026c00d0ac6116c3d78b5510ee219a00acadf000e2dec5d98b7d00061bc400a804d0e521c7c3938a9304ea02041fb83f5185a304c40587af09b621bc02f85df102e048c3b185190a650206393871f1766017c04b404d802a3d1c00686f10052234c02684c11bc209fc7ae80071e163bdc6f985bd1c86002c5bd8e6f067a2ecc5b88b6d16fa000c7e28f85156e2afc0ac808107d20fdc1fa8c2d1faa202c2a6886f108a021c0ed8c0509462dbc2eb8a7b01160232040c6f102b23d1c7ae8ef71be616f4721800b067a3f147c28e2d0572076c60284a316de175c53d80810109025e393871f04ea273c322886716921d9414a8b550f5e225c1cb812680bf09d446989cf00be225c10c8644811b2ecc3b280770f5e0cb44ef408b9f8a152c2688208810f38b405b40858bbe2ecc4e7886716522d243b28b550f5e1744270808481033d1c6f0827f1eba2ecc77b8df30a9620ac41c8ae1003629847b2808911222d6c00287e50c7a2d5c27f8e051c0e18345b5879b13161bf200ac00d0de200a4469804d09823d74003823b1e162ebc77b8df30b7a390c0058b7b1cde0cf45d98b7d00063f147c284d30ee23f5400a83f707ea202c2a6886f010e1ca43db822b0f5e0014716803f11220ae40d781db180a128c5b781c514f602047f2873303ba0bd429681e1171a2b840948349019a03f2043cbb3101621bc18c84f7001a234c2608ab7108a2b3c03b800d0de221bc3c18bb306321dc427b823b13c608745aa84e70f5e0c4c10a8221007e256c022806502aa1c3c3d885f7057a12fa00ac0290ee2234c02684c11e162dec5be80031dee3e1422d801516aa1c7c3938a930eb22d244e7821d0202225c10c864480ef2d243b28b5511f501360068aa3000601063228b290a3d00560068e6f1be638b415c81db180a2dbc2de8e4300160cf42518f5d17663f1426987710ac6116c7ea800516aa22440e28a7b16923f142a5834910722b845c6870703ba0bd429681e109a203cc43340078052234c5d4800715be1302003cba901ce000c0148b7d16da2dc45bd8e6f1536001c006891517522b340278bb311a621a438889cf0de22a245a9804d002a2ecc5d48869159a1dc42b187af055a288c44e88e5075a1ed441f4015874601d427f861b0559001e7858ef71bbe09fc0068df3175217c45ab842d0d7630145b785bd1c861c447ae8e2d0fca2d6c44880070eaa0102003cfc51f0a3bdc0068df30b7a390c005833d1bbe09fc5d485f116ae10b435d8c050946071453d8e2d0fca2d6c38886f1009a001c7a3870510722b8400d8a611eca022400c890d161a2d0c41680151ad5001e5d48a891766234c4348acd0e22158c3d780068053000c2a08b7b153a2ab454a8aa50052021c0148aa5155a2a742a0800300ba01a400686f116e22db454a8aad153a2dec2a089cf151201d403b891d124209d40044077801a1bc403b8639088600ec5a489ed16861142043cbaf030a08ec46989cf001a021c02c864510ce2ca44a48219035e225c5dc4087801a08ec0c2805b17661bc41f788d30116205c0468923010d023640b85df1766003437883ef139e01dc31c844316522bf434a87af010a1742045c18504762ecc4e7800d00fa04045dc890100be08741ff81970376248c15782cb03ee))) (q (q (ReplayFast.packedGroup 6 0x60c5d78369068a0f4c50280e515be1bc4007401b8036006400381611761008646989cf0ca62474010401d8a260e74058854d17521234025823b025a0f4c12b809906d20d1403983c5023e01ec10d872902a6069200dc00d00223784001839d1752001c7378bb3003a38b45d7830b02ba02c46b5854d005e3f147c28f5d1e8e37cc13f8b57091e04743b78c05005616f44168e43161a0c6c0ef882b03a629ec0c686f115be3d745d8864510ce3d1c7c28f0b155e02247b286cd15c2006c5308f711ee608b42ad899313321864069851f11ee1d5414a87b70efa26543d785a102f9007600680111752000c1ce8de10b7a001c7378bb3175e0c2c058802d0a9a35ac0178e431c5a3d746f9827f16ae00e4247882d036e30143a0802b1f8a3d1c5d88f85161a0c6c0ef882b03a629ec00e80891e162aba017cbb303da144c4ef832d0ec100b60068adf10ce2ecc059812d00c60da43db80df0ec100a61b4828b052e01cc2d683730992020a00fcfd51eba3f147c28991003e21fc22a87d5027100767ea8fc51f0a3d943668ae1003a006a012c71115120092013c64510ce02943888adf0de22a240208b29031a0e64013803b15de1a0c13a845d022e0f2c40085df169217a430a8b430d65009e56f87110c8a2ca454f402595be19140208b768023234c003800d002100765c68a610e723dc47b9888903ba2664012813680231c4456f8bb100821302003c8d30006001c0088baf17622ecc1f782c1175212040c2804b0dc22ecc037823b077214d423987c302f2026c24c872d00d625b41388bbd05c20f0c4c48135005a0a22008c0071762004430b8bb280232ebc0038bb1176614d456f8011141a0172008c3ef00060b0423d8bb1051e011c27b806706ed001e5d98535000600440f68baf003a2ecc29a83ef002207b41978007001a00bc5568a9d00aa144c1cb8028803b2ea41ce81850162304a008cbaf000e0034433864500062ecc1f785350de202c40088adf155a2a944188b290f0602144f185a516aa1bec1998369044e0e7425f878880232ecc29a809d032606541b48010800f001c001800d08f62b7c490891d003a18d454f401d967e05540048295008209d42e88b2280232ecc05883ef0a6a143c04e81950665001e4e7865280071e145d9800717620074490891d0022000c0068021852a0594004401d91a6001c5d889cf0006194a008c011000e2ec400183ef03da144c29a84e1139e234c32940119766001c008801d1762248448e800d052a234c0038bb100062b7c5148040803b000c0038bb1139e234c3294011801a001c5d889cf0006008448e8921004e2ebc006800717620084490891d052a000c008847d07de007456f88d30de2061411d8535139e002402088670fe6021401d8845044e1ec410e807d02aa069c0d586a304da065c0dd807b02e60aba013c29515be002402080590fe5008646980071762273c0018652803b003456f8bb10e2227240204011800e2ea45d883ef0de214d44e7800311a62b34544804f003a0c344908275098a02442c6819d0c12200445888d510960044507866f08960464403401d939228742b88c0e8023189c2ca8646800f001c00189f30e39002e29a81450d7e15a2003c10b17662ebc18c80070c2e000c09885cd0e3e234c4ab8b750fd2156456787290a261d3418c84f7070a2ea411d851303da01e437185650ec2053400880bb007e256c2978687035e0194205824d0436078c2d34007975e1e1400583d3001a1dc43788adf17660c6405988d30006219c0038ba90476007438c845b08da0fdc1fa83c5006a041c01f8371035e0e0438e802104da1a5c3be401d90ce1bc456f8b5502ea17bc342868d0d262c140b885f880171dc40c686f115be3f54737886711a6000c77b8f85000e002c0068003000e2ea411d8bb311a6273c3228653123a002414a81650a3e14d40c2805a8017275c30e86190e3a194c3d28f0b0066002c3d58c6f0ba2147c0b289c102e205b43bb8ac916861ff40f788e70b762c043a9830e8017003443386f1006637cc6b580270a021aec60284d30b7a390c005833d09463d747a485d717660c6400e8765015e0334049854b038e0dfc2388b550341007600e8b5b1c5a1f92019cba904762ecc18c823f07e214d41f7818508fa27bc3df809b017600fc16a850b02ea06bc03287750d160ed41df4007976613dc18c86f115be234c31a8711159a10dc4348ab50a3e116c5b18b55000d000e0018033009a011400c804d1766144c18c81ed0ec101160228bb30a262ec44e78ba9158a234c4508bb916f600640e480b9017601a41ff8368808b2ec445089cf16722b1446989dd00be1c7c393804480d32ecc0f681c901761002026c003009a01c40198003158a2ea40348729030a2082034c7710006283402686dd0f2e2b7c01986e5019203045b88b6d158a234c5d4823b00320bec5a188a7139601d406480c1141a2b7c17d8ac5113201a45aa87be80d3208414a822300d101d65dc81ae80e32ec402fca0d02f501360018637158a234c0268bb11672273c450850d0ade09d2026c003158a00cc5d4804d0e520614410404d8ee2013202bcd6b0a0101360268b7b16e22db400188d3006600644ee8057009a000c46989dd0de200cc00c8899052a088c034405797660c6402f80b90176061c1898057021d) (ReplayFast.packedGroup 5 0xd944f489190f5e1d9c1e4801100162b7c0fb81f5000e20c442285a5128e0c4c546829d059a0a443e28013043a091c30581bd06ea2d5452f401382ae1de42fb8b5500c100460f686f117621ebc48a8b53015604bc008883518920ec2005cbb3001207b40018baf0fde24645d880bf001a1bc4193836513d21ebc1e4800700160a94287802309fe219c008890f06d617dc21a847112be296c4ca80a1048e211414a864480232ec40f687af122a2d4c0558803106a0e8a004cbb3000600445d8800d017e1edc003823b0bfe21bc00980ed0de22b7c00a80030012036200ac9e30081004e1f488268023002400180bf000e08ec2ff886f1822060c4c1800d0f6e2ecc1db8adf0aa203b437880428013000c05f800713060042003cba901ce2ebc0018ba9176608cc0068adf11a6001c5d886290e22005406c40078546246426087ef10c1001640b812100a61d8c5aa81ca80071e140018bb300262ebc00280b901760a32002c007001200143948016800b00240038adf000a0064369400580262ea411d8bb3078a000c5d780050b0207d400d401795be2d82009c00705e600260018005176600245d7801317521234025823b073a13dc14783b90632005c03f8a2b07ae06bc03280508027001c0028bb302be00c2004c009175200145d984f7000e00340128027003230da004cbb30006123400284f7051e0bc400683190ee22b7c37880130012006400888670c8a01dc5d780170a9a202c30c851f00361d843db8b5513c5006e00b854d091a012c11d828f077207dc031821507ae00dc45281e716262132004c007001a191446989cf0ca62474004818a802700145d98003091a13dc14782f1000e003400980190022009a009c8d30fd100465d9851303da1d84195854d005d0016006800517620604024400f8e52308414a4005800a265c5d840058b7a39bc0078b5b00222ea4002800d17621914001839d000e2ecc5d780b10a9a004c5d980b1005a04b41e9821300f602540148688802735ac2808e2d17621f94721802f00320082007c00717622ecc00783e9002600640b04013801a0044001839d17662ec43228baf0162153456f8005175208ec01786190a3e004c4698bb1052a025c48e845d0c19004e042860d0f6612fc03d87a9164628ac258400f9c5a000c0088bb3001a001c5d88baf0de22b7c002885510fe149c4338f471cde37cc15c803d1e16003c60281db0ede007402b400f9eba3f147c287410056192c2eb8a7b003d00165d88997001a37cc0088de11752000c1ce85bd1cde2ecc00d8b5b000a38b413f8b5710ce08ec73780130fca20b47218d6b013202cc12b83c50e52)) (q (ReplayFast.packedGroup 4 0x87407b877d01fe0442007c005001a000c05f8bb3175e0f2400487ef12320c9c1b289e910ce00440f686f1176207dc3d78007106221142d2894706262a3414e82cd0ace0a444af81210f8a17dc10e899306d900160068003017e2ecc5d783c900121fbc48c832706ca27a4433801103da2ec43788adf03ee07d43d78007001e248448e8b050b4a251c0098bb3001207b40068003017e2ebc1e487ef12320c9c1b289e910ce004437887af03ee001c5d8800f12422b7c48e8b050b4a251c5468313059a0a440028295108a08745d78bb3001207dc00380030fde24645d880bf12420034378886715be247458285a5128e2a3418982cd05220c9c5e6829d052a26c41b289e911a60f24594804105fe0bdc0b2827501e224242488499030a0f1c351806d0749003e4338bb3001207b43788003017e2ebc19387ef06ca27a448c8bb10f5e08cc46983c9000e1d9c00a87290e4e1c7c0078bb1033e210c2ec8a8f097d003e00b87c50a8a006400680150e521c444338bb300121bc456f8003017e2ebc19387ef06ca27a448c8bb10466234c003823b0a8a03dc2ec877d001e1e7c43a40198bb2087414a800f0a3e1de44ca803716aa099200bc003175e2ecc00487ef12322ec444b82950c8900565d9800903da00343788867000602fc5d783270fde) (ReplayFast.packedGroup 3 0x2eac001878500022eb2001c0030f0a2eb2001c003000a14e45d9400582162ecc5d78007000602fc0068233064e00243d781ed03ee1fbc48c8365176227a456f86f10016219c0028b37001e00140068003017e2ecc5d783c900121fbc48c832706ca27a4433801103da2b7c0fb81f50f5e234c003823b02ae1de42fb8b550ace0184434803f03061a6c0d785a501ad003e00789a31242247449f8671052a2c142d28947151a159c090880d13c60aac28f80e30b35003e00284ff10ce002c5d9800903da000c5d787ef123202fc00686f115be0c9c1b289e90466234c00780170f8a048c4db8a8f17e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800800600000808000a000000000000020008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800800600000808000a000000000000020008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800800600000808000a000000000000020008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 101, 157, 159, 175, 183, 205, 206, 219, 231, 235, 242] 0x408800800600000808000a000000000000020008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
