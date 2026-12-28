import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xdc5b1360)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x130e5a4b2)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x106e0640a)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1568fc)) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf1ddc256)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14785e)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1388c0)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1b627c4e89b) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xe6dc6250)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x13ee764ea)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x110e1a268)) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2b446885) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14e8ec)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x128649276)) (leaf 0x1c234450861)) (.fork (leaf 0x14227c4d88f) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 24 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe0dba372)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13666527e)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1922a44c889) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xf6de625a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14a864)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0x12263d272)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x17a2844e89b) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xec5d1254)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x148689288)) (leaf 0x2023fc6f8bf))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x13683c)) (leaf 0x1ee35c69897)) (.fork (leaf 0x16e27c4c897) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1015fb260)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1528f4)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12c6514a0)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 38 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 17 2 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 43 4 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 23 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xdedb636a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x133e6027c)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10960b414)) (leaf 0x1ba344668cb)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x2b3)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xf45e13c0)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1488e0)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f637270)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xe8dca252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x143856)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x113e2026a)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19e23c4580f) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x12f8ae)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x150870)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12a64d276)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844f899) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 13 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(start h 1 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xe45c124e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13a66d280)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10de14266)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1962ac4788b) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf8dea3d2)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x14c8e8)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x125643274)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x17a2744681d) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12b8a6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x1378be)) (leaf 0x1f23646a899)) (.fork (leaf 0x1b22644b889) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x104e02262)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x1548f8)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x13d8ca)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15a2a452885) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 20 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 24 2 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12681c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13e8cc)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x108609264)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x18c7112ae)) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf35df258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x153ea028e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11e635270)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13a26c4981b) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xe7dc8250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x14167b284)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1358ba)) (leaf 0x1ae34c49853)) (.fork (leaf 0x12223c4580f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14f8ee)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12964b276)) (leaf 0x1d639471863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 25 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 41 4 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xe25bd24e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13866927e)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x10ce12266)) (leaf 0x1de33c6588f)) (.fork (leaf 0x19623c4688b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf7de83ce)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14b866)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13a8c4)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422744681d) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xeddd4254)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x14585a)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x117e2826c)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1035ff260)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1538f6)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x12d6534a4)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 20 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0xdfdb836e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x134e6227c)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10a60d418)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x15226444885) (leaf 0x2bb)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf55e33c4)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x157ea8290)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x139842)) (leaf 0x1c23746689d)) (.fork (leaf 0x17626c4981b) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xeadce252)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x145e84286)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x114e2226a)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a626c4b893) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xff5f725e)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0x10317b) (leaf 0x151872)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b64f278)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422744c821) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(prev h 13 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(start h 5 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xe5dc4250)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13be70280)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1348b8)) (leaf 0x1e2384688c9)) (.fork (leaf 0x19a2744888d) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xfa5ed25c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x14d8ea)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x126e4648a)) (leaf 0x1c237c50861)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf0dda256)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14f69728c)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11b62f26e)) (leaf 0x1f236464899)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x105e04406)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x15587a)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x12fe584ae)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ca2a452885) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 33 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 24 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 36 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xdcdb2362)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b4b4)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x10760740c)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x188f0a2ac)) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x15369f28e)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x11de34270)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13a26c4988b) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xe75c7250)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xc217428821) (leaf 0x142854)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x111e1c268)) (leaf 0x1aa34c49853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfbdf03de)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x16ced229c)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x128e4a276)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13e26c4b88f) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12789e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13766727e)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10c611266)) (leaf 0x1be3446788f)) (.fork (leaf 0x13623c4688b) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xf75e73cc)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x15e6b5294)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12363f272)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xecdd23a2)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14968b288)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x116e2626c)) (leaf 0x1b235c64899)) (.fork (leaf 0x16e2644b887) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1025fd260)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x17aeee2a4)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12ce524a2)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c62cc538a3) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 17 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 35 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xdf5b736c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13466127c)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x109e0c416)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x15226444887) (leaf 0x2b7)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf4de23c2)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1576a7290)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x11fe38270)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xe9dcc252)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x144e82286)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11462126a)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1a22444788d) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xfe5f525e)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x173ee02a0)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x13c848)) (leaf 0x1da394718a5)) (.fork (leaf 0x1822844e899) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(start h 3 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 42 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 22 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1288a0)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13b66f280)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x10e615266)) (leaf 0x1e234466891)) (.fork (leaf 0x19a2744688b) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12e82c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x165ec4298)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x126645274)) (leaf 0x1c237c6c861)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf05d9256)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x11a62d26e)) (leaf 0x1f23846c899)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x105603404)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x181efc2a8)) (leaf 0x1b23244c889))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12f6574ac)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 24 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 36 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xde5b524c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13365f27c)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x108e0a412)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x158880)) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf3de03be)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1546a128e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11ee36270)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1b62744d88b) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x129822)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x14267d284)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11361f26a)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x11e22c4380f) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1706d929e)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x129e4c276)) (leaf 0x1d639c71863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 13 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 25 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xe35bf24e)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1408d0)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x10d613266)) (leaf 0x1e2344678cd)) (.fork (leaf 0x15626c4788b) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf85e93d0)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x161ebc296)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124e42274)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x17a2844e81d) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xeedd63aa)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14be9028a)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x118e2a26c)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1422644b889) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x131832)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x17e6f52a6)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x12de544a6)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2b4528a3) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 20 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 50 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0xe05b9370)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13f84e)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10ae0e41a)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x2bf)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12d82a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x15aeae55a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12163b272)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12a824)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x144858)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11562326a)) (leaf 0x1b235c69897)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1005f925e)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x10817b) (leaf 0x1776e72a2)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12be5049e)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844c821) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(start h 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 22 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 35 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xe65c5250)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13de744e6)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10fe18268)) (leaf 0x1e234464851)) (.fork (leaf 0x19a27446885) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xfadee3da)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1696cb29a)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13b8c6)) (leaf 0x1c236468861)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf15db256)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15069928c)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11c63126e)) (leaf 0x1f23644c859)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x106605408)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x184f022aa)) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1306594b0)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 40 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 24 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xdcdb224a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13165b27a)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x107607262)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1887092ac)) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf1ddc3b6)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1478de)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11d633270)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13e2744d81b) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xe6dc638a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13f6774ec)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11161b268)) (leaf 0x1b635469853)) (.fork (leaf 0x15a2344280d) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x16c6d129c)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x128649490)) (leaf 0x20238450861)) (.fork (leaf 0x14227c4b88f) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 18 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 31 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 34 3 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x12781e)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x136e6627e)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x10be10266)) (leaf 0x1a233c6588f)) (.fork (leaf 0x15226444809) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14a8e4)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x122e3e272)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1ba2844e89b) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xecdd2254)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x148e8a288)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x11662526c)) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b817) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x101dfc260)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x17a6ed2a4)) (leaf 0xc21742884d))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x12ce52278)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 26 2 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xdf5b724c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x133e604be)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x109e0c264)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x13222443885) (leaf 0x2b5)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x156ea6290)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11f63746c)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d81b) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe95cb252)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x1438d6)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x113e2043e)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x12223c46889) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xfddf425e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1736df2a0)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x12a64d498)) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744c891) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 13 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(start h 2 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 22 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x128820)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13ae6e280)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x10de14426)) (leaf 0x1e2384688cd)) (.fork (leaf 0x15a2744688b) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf95eb3d4)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1656c3298)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x10914b) (leaf 0x125e44274)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xefdd8256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x119e2c26e)) (leaf 0x1c236464899)) (.fork (leaf 0x1b22844c889) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x105603262)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1816fb2a8)) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x12f65727a)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2a452885) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 20 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 4 (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 18 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12689c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x132e5e27c)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x108e0a264)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x18c711620)) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x153ea053e)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x11e635468)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1762744d88b) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xe7dc838e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x141e7c284)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x112e1e26a)) (leaf 0x1b634c49853)) (.fork (leaf 0x19e2444780f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x16fed829e)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xc214424811) (leaf 0x12964b494)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1be27c4b88f) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 31 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 28 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xe2dbe24e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x140850)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x10ce12422)) (leaf 0x1de37c6788f)) (.fork (leaf 0x19623c45883) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xf85e925a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x14b8e6)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x124641274)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xee5d5254)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1458da)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x11862926c)) (leaf 0x1c23646a899)) (.fork (leaf 0x16e2644b817) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x103e00260)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17def42a6)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x12de54278)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16a2a4528a3) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 33 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 17 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0xe05b924c)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x134e624c2)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19226444885) (leaf 0x2bd)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf5de4258)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x157ea854e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x120e3a272)) (leaf 0x1ba3546689d)) (.fork (leaf 0x17626c4581b) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xeb5cf252)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x146685286)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x114e22442)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xffdf825e)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x104a07) (leaf 0x176ee62a2)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12be50278)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1c230450899) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(inc h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(start h 6 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 32 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 22 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xe5dc4386)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13be704de)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x10f617268)) (leaf 0x1e234464891)) (.fork (leaf 0x15a27446885) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xfadee25c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x168eca29a)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13b846)) (leaf 0x1c237468861)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf0dda3b2)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14fe9828c)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11be3026e)) (leaf 0x1b23244c859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x106605262)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1558fa)) (leaf 0x1c236450899))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13065927a)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2b452885) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 27 2 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 18 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 36 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xdd5b3364)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13e84c)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x132834)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x15787e)) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x15369f53c)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11de34466)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1762744d893) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xe75c738c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x1428d4)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13583a)) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744680d) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfc5f125c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14f86e)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x128e4a492)) (leaf 0x1ce39471863)) (.fork (leaf 0x17e27c4d88f) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 46 5 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 31 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0xe1dbc24e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x137e6827e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x10c611420)) (leaf 0x1de3446788f)) (.fork (leaf 0x15623c4688b) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x105177) (leaf 0x15eeb6294)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a844)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x17a2844e88d) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xed5d3254)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x149e8c288)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11762726c)) (leaf 0x1f23646b899)) (.fork (leaf 0x13225c43817) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x102dfe260)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x153876)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x12d653278)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c629c51883) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(inc h 14 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 26 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xdfdb824c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1346614c0)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10a60d264)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x2b9)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf55e3258)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1576a754c)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11fe3846e)) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xea5cd252)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x145683286)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x340580a012223044010) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xfedf625e)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x173ee05be)) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x13c8c8)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1c22844e899) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 13 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(start h 4 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xe55c3250)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13b66f4dc)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x10e615428)) (leaf 0x1e234466851)) (.fork (leaf 0x15a2744888d) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12e8ac)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf21a42c839) (leaf 0x14d86a)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x126e46274)) (leaf 0x1c237c688a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xf05d93b0)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11ae2e26e)) (leaf 0x1f23846c859)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x105e04262)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x181efc5f6)) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12fe5827a)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2a452825) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 15 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 39 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [52, 44, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xdedb624c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13365f4bc)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10960b264)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x18ff182b0)) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf45e1258)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1546a1540)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11ee3646a)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a26c4581b) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1298a2)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x142e7e284)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11361f43c)) (leaf 0x1b2354698c5)) (.fork (leaf 0x15e23c4580f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12f82e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1706d95b0)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x129e4c496)) (leaf 0x1d638c51863)) (.fork (leaf 0x14227c4e899) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 46 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 31 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 28 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 34 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe3dc024e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x139e6c280)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x10d613424)) (leaf 0x1e2344678c9)) (.fork (leaf 0x19626c4788b) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf8dea25a)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1626bd296)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x124e42482)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1ba2844e81d) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x12b826)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14c69128a)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x13783e)) (leaf 0x1b235464899)) (.fork (leaf 0x1b22844c897) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1318b2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x154878)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x13d84a)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 39 3 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 33 3 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xe0dba24c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13f8ce)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x133836)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x15226448889) (leaf 0x63e)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12d8aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x15b6af55c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x18e19c23807) (leaf 0x121e3c272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1422744d88d) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12a8a4)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1448d8)) (leaf 0x2023fc7b87f))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x115623444)) (leaf 0x1be35c69897)) (.fork (leaf 0x16e2644b893) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1308b0)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x10c17b) (leaf 0x152874)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12c651278)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c629c528a3) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(finish h)⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [51, 3, 99] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [128, 123, 63] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xe65c5388)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x13e6754e8)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x110619268)) (leaf 0x1e238468851)) (.fork (leaf 0x13a2344280d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xfb5ef25c)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14e86c)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x127e48276)) (leaf 0x2023846c861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf15db3b4)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x150e9a28c)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x138840)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x17627c4e89b) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x106e06262)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1857032aa)) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x130e5a27a)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d452885) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 34 2 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x328e1f784669943055c3488693089212b42364c9f8d160c841ba4c9d8d4618dc3284b6584962d941274c9b8d3606040e381a498b7287462d8a1e990f233c62c88d0991b32244028c8d190d32266428c89193532366448c8d0fb932163dc8c850f7d32266428c890f85326e3ed87e30fd532166428c7f0f5d32166428b270f3d32166408c850f1d320664c8c810ef932663ba8777192b3254346833f068e1a2402c868e992b015402e868906861a3a647cc93191e216a649c84d18be213a647cc8d19121f8c64787ed0fba1ee43e04c8f9922323c6408c85164e322463f88490fc6212c4178c971036200c649877d0f1e32543cf87af0f85325e41a883310121b4c4054c95990232145938c7f100620143f587db19261df43c7879f0f5e1ee43df4c938fe61fc441a88330eea1ddc047839f0d19323e6488c8f106132464118c571049323e6478c89191a207c410880910161ee43e087dd190e200c645c7f10d9e1fca643c7e30fd932366448c8d0f8d32266448c7f0f6132266448b270f4132266428c890f21323e6408c8e990b3204642877e99033204629876a990332046418c7d0eaa1d5c3a5874d0e7a1ca439186b90e49323e6478c851912323463f8b27100e1f8c3f6877f0f221e843d887c70fba1ee43e04c8d991a31fc3d94c8d991a2c9c3d14c8d991232343c94c89990a32243c14c85990a314c3b64c85990232143ad4c819906320439f4c838e6e314439c4c8f991e1f8c3f74c8f991e32246468c7f164e314c3ef87e10f9e320c3b687830f261e8c3d987b90f89320e6428c810eb21d6c3a6873f172e1ce2647cc8f18fe2c9c6468c8918a632146408c7d0f921f2c3db87b30f461e4c3c087830eea1db43ac875b0e961d0401087230e5132266298c890edd314e3b18c530ec9323e63f8c8f0f6931fe3d38c5d0f51323e5938c8f0f492c9e3cb8c550f31323e6468c8f0f2932366468c890f0a1e1c3ba876f0ec62c9c3b24c8f991e32343c44c8f991e31fc3b94c8f991e320c3b04c8f991e321c3a44c8f991e322c39a4c8f963a2c6c3904c8d98fe32243b84c7f990631fc3af4c83990e320c3a34c879916321c3994c8b96362c6438f4c8998fe32143ae4c7f990631fc3a24c83990e320c3984c8796322c5c38e4c8598fe32043a14c7f990631fc3974c83962e2c5438d4c8198fe31f43964c7f962a2c4c38c4c7d96262c4438b4c7998f22b7263dcadb18f31a7c56c4c6d98da269263bcc6d134531d663689a098e731b44cf4c7198da2672637c99b18db1a5c4cc4c6b80121bc40054c6980121bbc0054c6780121bb40054c65800a1bac0034c63800a1ba40034c61800a1b9c0034c5f80121b540054c5d800a1b340034c5b80021b240014c5980021b1c0014c5780021b140014c5580021b0c0014c5380021b040014c5180021afc0014c4f8d421a643584c4d8d3e1a5c3574c4b8d321a843564c498d2e1a7c3554c478bf2002a622c5f70015310e2fa800a988317cc0054c3f8be2002a61ec5ef001530ee2f6800a987317ac0054c378bd2002a61ac5e7001530ce2f1800a986317840054c2f8bbe002a616c5db001530ae2ec800a9853175c0054c278baa002a612c5d30015308e2e8800a9843002c2e78008983f002c2e68008983b002c2e580089837002c2e480089833002c2e38008982f16340034c158b16001a609c589000d30462c38006981f16140034c0d8b06001a605c581000d30262bf8006980f15840034c058abe001a601c55d000d30062ad800697ff15640034bfd8aaa001a5fdc553000d2fe62a8800697ef153c0034bf58a9a001a5f9c0070a9600125f8c0070a9200125f7c0070a8e00125f6c0070a8a00125f5c0070a8600125f4c0070a8200125f3c52b00052f96294800297c7149c0014be18a4a000a5efc52300052f76223800297b711140014bd98886000a5ebc44100052f5621f800297a70f9c0054bd187ca002a5e7c3e300152f361f0800a97970f7c0054bc98796000a5e3c3c900052f161e3800297870f140014bc18786000a5dfc3c100052ef61ad800697770d640034bb986aa000a5dbc35300052ed6001835100012ece001834f00012ec6001834d00012ebe001834b00012eb6001834900012eae198800297530cbc0014ba7865a000a5d2c32b00052e8e194800297430c9c0014b9f864a000a5cec31100052e6e187800297330c340014b978616000a5cac27700112e4e13a8008972309cc0044b8f84e200225c6c26900112e2e1338008971309940044b8784c600225c2c26100112e0e12e80089703096c0044b7f84b200225bec00904ae002a5bdc20500092de6101800496ef08040024b7583fe00125b9c1fd00092dc60fd800496df07e40024b6d83c600125b5c1e100092da60ef800496cf07740024b6583b600125b1c1d700092d860ea800496bf074c0024b5d800a07440034b5b800a073c0034b59838200025abc1bf00012d560de800096a7032c0044b51819200225a7c0c700112d3606280089697030c0044b49818200225a3c0bf00112d160558000968702a40004b41814e000259fc0a500012cf60518000967702840004b3980ce001259bc06500092cd60318004966701840024b3180be0012597c04900012cb60238000965701140004b2980860002593c04100012c9601f8000964700dc0004b21806a) (q (ReplayFast.packedGroup 6 0x32dc389871119721c8c35a8724992332446468ccb0fe61fc466688090d9e202a73dce7b0d2639e434a897102b225ba73dc971099225ba73cc9711bd625ba73bca4518c2291a73ace750d1a29dc10d8a749ceb29dc6a88a749ce72a846338aa29ce32adc6358ab89cdf2bec6ea8af89ca7394c3524e6d95ce37945744e6b9b660ba2734c31d07e610425b0c68d01320254365824b049e2d945b08b751891399e4d384e9135139961f784109cc71a5405e81789cc312243484e5f9b861a3a72ec3ef086d396e0bc86949cb3113c3484e57873e0e8c7034e5588921a42729cadf1b662b82728c14d0d25393e1bc868a9c9b06643534e4b875e0ea47034dc983923722724c2811899391e348864306de1222722c7cd06d61f3a721c5310c55390603881d89c7f21bc20488709c7b10143544dfd8d1e37f408a4e3b8d76026271bc3ab1c6d38e609986a29c6b38d434e4e378d3a0e9c71ac51f0e0e1472719c22f1c3138c63548405062a1062717c3030d1138b60ab81590d2238ae31b86749c53379433a4e2783e61a8a712c1a70d6e33ca711cc531931384634680511c2138860f9824a9c3f0c641814e1d934e13d44d44e1b937626f40c9819d0d4d385e70b8207042237ec6248e1983ce093270bc24f049607b46fd4e0d9c1a381a70ac35f06d2312a709c0531c2301b46d44e0f83ce07b46fa4e0d8d3a1bcc2904e0b886603b43494e098ce21c0c33b4e078a3e1a72702cda900da1a22701c3770d153806352820705d137fe1ea868c9bfb1a3c35e81129bf708941158c489bf3122c3484df786421042656ccad0432026a6fac07900fa312259cc69302922ce40a64df385d61a926f8c5010a121aa26f7c3d5043236a26f6c15d0d2a37ae25e86909bd315942b78c4a9bcf1a5405a81769a93021c6a48c489bcb18fc3484de399f618826f0c5330a7e377e0da869c9bbb0ef43464ddb8d160c842bc83749bb30f543468051043202526ebc293030e34da6deccfb050636f43104d839b061a426eac65b0d4a0b4c3494dd19ba21adc6544dd38caa1a8a6e8c68916662cdc0164dcf813a1a326e6c37d0d1532ae5998b3719561a2a5b1cb6316e22ccc6244dcb8c9e1a8a6e3c22b049a371c6e4c5370d39371e0e4824c9b8b0afc3514dc387de10da6e0c14b0d2534ae69586a49b7f32540298d810d3936f6299869c9b77035406c86891b730c642084db7896613826dac21905d136ce14c86310d4536c634e81c71b5f06040da4dad8d3a06dc37181b89b57193c3514da9812a1a326d3c691089213142454da5834a1a6a6d1c68d07721be41de4da1896a12b434786930d4a0b441058d9f85060baa6cec60f0c0e313a6cdc2970532119a6adc6a50506356a6ccc37f07161aa26cbc15702f934662008d189b2b0ccc19b86a89b271a9414b82ec9b231a9414b82ee9b1f1a2419e84e70605363635282cd1b170bbc37282ec9b13055c0bd4d878c2a18346274d858d4a081c16582ec9b0711243494d818d1e180c21b4d1b8d22346c2454d5b8d4a082c6ad4d7f87e611c26bec6a30cf232726bdc403082d35c66b88a569af335c452a4d6f9ade2ab26bbcd7114b135d66b88a5a9ae735bc5574d7194a2318c5294d6f955231a45554d6d8d4a0b441764d6b989611342384d31884e34c26b4c6a5040e0bb45b982509a7334e45374d679a7229b26b2cd3914e1358e69c8a729ac32a0411b8a829abf08440ec4d5d876a1a326adc2cb05d535660ab81789aaf0e246a48d3318c631226aacc6704bd354e25186929aa3167435282210d39353e630829503b1353629f85391a9706ac34d4d49872602343494d478c62351617486a49a870b341754d4183521a6a69fc2ed0d4934f620486909a7703ac13e81109a7329a46328a6a9a0710bc6814d3784de097a69ac6230c4230bc61a8c4e9a67164c2cd8c4a9a63107c6274d2f88921a4c0ab8ca69a5b194c387864e9a570a541744d2798ce17fc6934d298cde304433a4d2789e61772692c0b707b21a32691cc05189534862cf8c4a9a3f1a442b885671a3b312c226835f0911346e67e8d19880e313a68bc4210856313a68ac2cd05d9344e19084109a23092c687c219042a1a341a2869c9a1b0ff41f68c4e9a171a3c06e810e9a131a3c08a8d0781c603ac6264d058d160d7c1bd4d038866039c6278d0198d2313267fc1ef03d2312267ec6910802112c2454cfb850a18143474cf987e6119a67bc0b5017233d626d869499e706b434d4cf1961e2c7a62dcc5b145133be62d8a2699db316c5124ceb98b6288a674cc5b1441321e64388dc99cf321c46d4ce5990e2362671cc8711ad338664388d499bf321c4694c8f991e21b2649cc9310b13376649885699b7324c42a4cd99926214a66bcc9310a13246648882e99ab32444164cd3992220aa668cc911051333e6488826991b323440e4ccd991a206a644cc891001332e64487fe990b32143ec4cc9990a1f5a663c7b90f7933163dc87ba98ff31fc3d64cc398fe1eaa593cb270f393306593879a990332043c64c9999321dea65fcc990ef1314e6298768997b314c3b34c8399061cf265dcc830e7531f663e872a997331f43944cb796221c5265ac69f05ad32ce34f82a499631a5c0d84caf8d1200ac359802c995b0f743454cab86320c8c654c0330d11329e34982cd01c604940a64ca5896a) (ReplayFast.packedGroup 6 0x3b5a76cc95b1db135e64ac8ed89db7255c76d4d7192aa3b6a779c9531de53bd64a88ef29aef35dc77a4eed929a3bd2660ccc11dd935de660894e9dbb24dc76e4d75926a3b7276fc9331dbd359e4988ede9dc324bc7704d39925a3b8277cc92b1df13bee4948ef89acb359477d4ef7924a3bea660ccc11ded35964938cc1998224226b1c90d198333044784ee9998223d2643c8cb190d39d64668c8699cf23246734ecd918e339a672c8c519c93b2e4618ce499c723046714ce1917e338a6b7cd6f19c13c0645d8ce0998333047804d6f917a330666088a09ae72294660ccc111113b9e4468cc1998221ca763c877198333044304e719982219266ec84319b93b164208cdc99b720fc66d4cd9907a336a729ce5319b1335e41c8cd89983330466b4e53998220ea66ac81919a93af640b8cd499a720546694cd19026334a736ce6d19a1333e4078cd0998333046674e6d9022330666087f4992333043fc4c85990a3242664ccc9192133063f28cc10fa1388e66087d49907320c7114f039e06388a678cb0d19e132ee3888cba9d771c4c65d4c7998f23aea63dcc7b1cd931e663c8ebc98f731ec7294ec99d923b12739ce731ce13b267648ec69ce739cc7734ec99d9235ca739ce731add3b2654f8ec89ce72a747394ecf9d9e3b2a768ced11d9939de73b8e749dd73bac7744ecf9d9e358a768ced11ac939de73b8d389dd73bac6b34ecf9d9e299a768ced114c939de73b8a629dd73bac5304ecf9d9e35d2768ced11aed39de73b8d709dd73bac6bc4ecf94863b3a768ca411da139de51f8e769dd728f47754c6f930631ba76bced71d813b6676c8ed29db73b6c76a4ef39de63bba77acef51cf53bb6776894b1de13bde4918ef6990f321c7614ce799ce3b8a672cce51dc9338e6718efc99c3338477f4f019e0222e466f4cd7906e335a667c80d199d32066408cc6998333046624c81990231fa660ccc1198532066408b26998333043c58cbf0e9e32f265dccbb196e1c9a7c5c1f51f133aac34d4f879b661a926ebcb0b161a33c272ece5d0d1d37661ee8dd89bdf0f746f74cad995a1a3264fc0bd193d39066308e409c0b0d147024e9982ae3a62633cc671bad36d66da86a49b7f01446df4f8582ee1a526cbcd970d2934de6338d369abf31846af4d3b9a761a3a628cc5100713e0e0a786929f0305243494f7f98be03327bec43b0d1d3dee21c868e9ef3137c34a4f7789ba1a5262bcc5707993dd624f86929ee712843494f7182221a3a7b7c1a70d353db615e86a29ed70ee43464f69805e1a227b3c02d0d113d9624286909ec719443514f61894a1a4a7afc48d0d213d7624586909eb7121c3484f59876e1a32659cde519653d5e632858e9eab147434e4f5398d617ea7a8cc5f07d13d3e62e835c9e9b31a42f24f4b89fa1a6a7a4cc6303c93d1e0a386929e8b148434e4f4398ce17727a0c1170d1d3cfe087868e9e7b05f434a4f3b858a1a8a79cc2c30d4534b669686a29e6f194c3514f3582ee1a52799c17b0d293cc617786a49e5f0ed43464f2d87761a32795c3070d113ca604c868c9e4f0dd43454f2581361a32791cc6103b13c860dd869c9e3f025c3464f1d86f61a2a78dc0310d113c66015868898ab31541ab4f1789f61a6a78ac4f90d352f3e6208bce9a0703c46814f138a361a72788c67b1e1e188c3008d9c9e1f19ec3104f0d98c2155a785c6170c321aa25e7cc31179d3c2668c84169e0f0ed46ee8bf5181e3a6a782cc6904d5320e64187529e07320c3a84f0191be238277fc8df11c53bf646f88e49df724e449e4ef9927224fa77bc93912753bd64b089649de725844b34ef192c2258a73dce7b12e93bbe73d89769ddb39ec4b94e779cee292a775ce77149139d673a8a7a9dd339d453c4e739ce62a92773cab1156539c67388aba9ca7394c5714e6d9cda2baa737ce6f15f93b9646f88e69dc7237c4744ee19272250276fc93912853b7649c89449db725844b44ed992c225aa76bc96112d93b5673d89789da739ec4bd4ed19cee2932767ce77149d3b3673a8a7c9d9739d453f4ec99ce62a9a763cab115693b167388abc9d87237c4754ec19cf625f275fce6f15fd324e649886a9d7b394c5724ebb9cda2bb2647cc8f11093ae62168423189d3ade143828b18993ad621b868e9d671a3c02d8283021d3ac61f983ef0d121a3c0288d0a9d5f0b043514ead88262f2c2084eab8af61a2a754c6371ba538163468c9506823812753c3f31b713a9618c86889d470c7c18a86a89d4330c46274bd398622f4c6274e9f82261a3a74ec2a3058d3a6e5de8c4a9d33056434886370ce52f3e5e78c4e9d2f11342384e9587e60fbc1fb86890d1e01440884e9380a21a3a748cd1908313a3e6ce8e7d089611c2746c1cd0c553a2e225846a9d1311342364e878d1e0fc419d8cb89bc314cc34e80531bc13a1622484709bc314cc6f081810d393a0e1c3839118953a06068811116a200ba73fc69d00ae36c273ec3f507d636725dcc68b0d1a0ee41da8b9f178a2ee4354831506fa2e742094e79860a1a22666c4cf0d2132363168d9c997310dc3474c7d8d1203540984c538102312264ccd19091532463f187e8991f323c649cc93192232146638c7f164e320464c8c5319061d443a6874b06461a2a648cc9119121f8c3f44c919922211c66a8845192e205a641cc8318fa))) (q (ReplayFast.packedGroup 6 0x3fc601080251b492e265c48c4c9b5f1a7402b8dae9fdf1a8c3168dca9d4b01b47528f269fdb1fcc03f87f09fd727c428689ee9fd326f40cd89ba9b5f36bc34e4eb5985636727eacfd50c51348e5dd8d229913322465a4e059c0a36026f7cdc90c4136fe346805b038e2d82795c04d1ee139e63448e790de63caa7efc6371cc1376668c84129fc7385431c8e609f6b32547da4f919f2233ec7f18dc90cfa18827f1cf9119f63f8c6ec8fdf07b60f54346821907ba092c5b08c951b7e1a246f78eb49fcf18b42728f429fbb36743154fe38d4637647c88fdf07b60f54346821907ba3f8c67d8683197232545b08dc90c413f8e3518f911fbe0f6c1ea868d04320f7414286831fc537667c884af0d1e0a1426a8fdf07b60f54346821907ba3f8e3468f8f0c421a246e4805116c137be1ea868d04320f740f9869b063635bc6f78f2916f62ccc67f4f919f223f7c1ea868d04323f8c6cd8d449fc70f6c7c88fdf07aa1a3410c83dd095e12a46a2868f0d260a4c16782d11fc61a246ec8fdd1f6200a401180d103d231341288b671a261a6c1368d409fc73f7c7f14fe58bfe36743114fe3863210427f0c5fd189d3ef65408fcf150535be64a805b00a238bc273869c9b571a8c2bc8daa9f230f5434682190d46351c7ef841106e634b27e7c5ad1f9d3e3e18c84109ca72b2430d8ac699073b1c6418cd119b2219c7298cdb111e358c6708f8f1d8a21a443e88951926323c4418897190e22bc7668f911dd222ac765890111fa35bc48b8913121e3b0476f8ee11df239ec6bc8d711dea3e5c7de4d278c5a349a7deceef1daa31c44da89b3136227344e489c513ce278c4ef8cdf140227f47de4fd58e16188a7dbce210d3538ee6248cff045e09427eec68f07aa3f743464fdf87b60f54346821907ba0fcc1f783eb07ea1a24347805116c23f7c1428dc91fad3f7e1ea83dd07b61a3410c83ef0d1e3f7c1f986891bb201a471d8b7b00de3ebc7d88cff04a208bc1fa83eb1baa3ac474a8fb70d2612e47ea4fdf87e61a241ea868d07de1a3c1ee83db043201441fa83eb16c21a8c3418dc91a6a18841428d469fbb38ec02881431ee13f6e12886dd049d3f66298869c995b061c6aa4e3b87aa1a3410c83dd1c7632b27ebc67d1b3a18927eac67d1b3a19c27e9cbcf1bf1322664481609a6b34d46e94fd1830a31227e7c5ab18952ca6594800d0d4d3f363498d031ec13f2e5b98c489f9308cc11c86a69f8f27c428389ee9f7f273c4e58f9b1f7d3f166fd82509f870d9c3544fc180d21a227dfc9e713c627fc4fd8fbd9dfe3e7e77e8a3514663e7c7758a9519893eee64a84351ee13ee625c86929f6f03f40a18f289f6b10d479f4fb3859a367433a4fb180d201bc6244faf9bf633fc1284be583ee15dc3514ba38d3a189c7a28f1317462f94640c3390d5133a66748a2e9f43276c4fc4e7193b627ca637c9ad1381330666089c698e726b44e34eed9dda31ca6bbcd7718dd3b9e7768c6e9df3242c77c4ef792163bda780cf0111e535be6b788f89ae7222c4514d63911622a2769c86310e9336e431887a9cdb39b466d4ccf999e336a66bce6d19ad3b0e6678cd69dc73b8c7618ef19de233066608ed31aef35dc6b2cd651ac63ba67748d6f9ade35cc7738ec79d8e39c4729ce6d1ca532b61ea8cac9cdb32447364c8399063e82781cf03190133267818cc8990b3c0c6424fad9e063e82771cf031dc53b0e7818ec29de33c0c7784cc19e063302769cf031da535de7818d769acb3c0c6b24d639e06358a774cf031dd135be7818d6e9ae73c0c6b94ee79e063b9a763cf031d8d39c67818e709ca73c0c7294e6d9e0639b2711cf031c4532467818c909f473c0c7d14fab82ce0b7a7d4c23b03653e9e14780f89f4b0aa41534c8985b60b62642cc8519113e8664287fa9f4732147d14cc999923e82711ce230fed320664087f69f47388c3fe4fa199021ff2648cc8119213afe75f8b049987330c5824c79959a31e263fcacf18fd32f65668c7e9d933b245624cc5998a2b12767cecf1979331e6638cbc9f3f3b3c5464f9d998e2a3262dca0518b5337e5028cde9f37280c66f4f9993a627aa7cbc9d113d53e564e989ec98db31b44dc4ed798da26da73dce7b136d3b7676e8ed69aeb35d476b4ec19dba3b027c9cd751d813e46482891a9d7b240c48d4cd592062472643c8b3190d39d64598e74991f323c44d4ccb99963352644cc891d793e3e6658ebc9c47388c3f34c8199021f9a7c6cb07161132ee3918cba996f1c9465d4ebb8e463aea593c7251d7539ce7398ac29da33b445934cbd9da22a3a775ced1151139de73b8eea997f39dc5424b279cee2a2a775ceeb150d320664087d2990b32046424e239902388a75fcaf71d7d330e57a8ebe9cdf2bcc7374c7995ae31e263fcad518f131ee5698c7a9d932a6c7644cc595323b22767ca3b1d9d331e51c8ece98b7286c62d4cdf9432316a677ca1719dd3bfe50a8cee99db284c6764efd942233b2675ca0f19d53b965068cea99d3282c6744ee39dc627d2761cec313b93b8e76189d89de33bc44e14ec39de226fa660ccc1135d3bc666089aa98db265c6364e7b932a31b263bc99318ed3bbe4c88c7698eb263c63a4ed5931a31d2639c98b18e531c64c48c729da73b4c6384c6f930a31c2660ccc118dd3b4e66089869daf257c76b4ec192ba) (q (ReplayFast.packedGroup 6 0x39ca86ac69d1c7a433419a8e34a1a7105423d8470a19b100c2028df11a3140ce3478cb920664332868cbe10cd9433e5ea8f7ca1931a2c1eb8f26a1971a94865903d8d16372405a903d04320c841258eab21920eb479350c99b92086405a903d0d160c84864868f0dfe104281ec68b064215cc2e08f26a1971a9410c868b1b920c848658db31a8a33ec7ec868f07de14e465c80b5207a325475590cd96c20ea47934fd985063f62865c68b064214e420980b5207a3aac2368e4f08f61a4285ecdc90d1642f469283db07aa135c34686a504323e445b08df3192a33ec72f90c98d1a0c846b78b60a18f10247bf4d6f80a21a241f98d6ea17f42fc6e750c586d21a42861c21716c1430610a8283212d42f63458dc9064242f43528f271d561c2412582150a621a7285fc2131be9414e2dd824a9c9309ec72450bda17a1a3c1f7868b0642104285ec1750d160c84298869d217a0a0c35250bba1763cba85ed0bd20a6104285ec3ef082142ee8598ddc9b8f371c62450b989c233340bf4c87853a357a749c4b1095e3a4c3464cdd8d3a14c471a8f13182a138c6254c838a7a14e4125505185da1a925c8cf4117223cfa848c22504a142766e485330495427e84f909d21213e7e84e909f1f3d3efe84e909f1f7d3fe684e909f1ff1426e84d909f20a242746414ed1a13e3b4273bd09f1ced3b8e828909b1dc53bc684d90511de1359684d90511ac93ba684d90511dd13b1e84d90511d8d32166428cdc991f323c6434e75991e39d2781d0511e0533268288cc89c4741447114c91a0a232427d1d0511f4539b68288e6c99b7426c66d4cd7a0a2335a762cc851d893eb68288fac998f427c6634cc1a13641446604ecfa13e3b3a764d09d1d913b4e84d8ed2998b42746624e73a13a39ca7ced09f1f393bae84f8eea997f427c65f4d77a0a2426c6bb50b7a136219a78dd09b10d1324e64988829697324c4404b9197222d3c6264d4d807a104285ac6a5055e086469f8db5171e33ec5bf90b50d1202d415c86790c423fd412582550a7236f45b9869b0d1e09b46268d4d007a0fbc2084d4d8d1214cc34e80530a721a6c0c08d4d16ce3ec478c8b4b1e3542d6345831907e6104281ec53d0a6240f412550b39776303c6254b89889235fa5c9cb93171142c668c8690a15f36cc6ea8d3e9a6b1a4431b8cfca0fb1a6c273907c984f18846138d34a15b0a143144ddf8d1a3a0c7b54f4b9b621a747a58f17031a37246ef5097a12e1a92644cb4516e632240af50ab884a1074354502d8d360c7481650a987de342a853c68d1e5a1bf479750a58d160c647934b2b93e2142c4f74caf9ece32bc59586a6a1471a2c18c83749997138c7864b599dca33ac738d0a11ce12c865908b590d4d322e6ea8df2992f321466e8ec5192e3342647cc93110e323a642d051190a202c4048c8b1995428650390551411427e52e8f8b14bd42765609081157d324e649909b90ba0fdc42f50518d161d34191874a99973eb46655019a032414434d509986423c9a84bc2971a89415e80b90570d253ce636f8f38a12b1a946ea821f1be53a862fe8ea11fa9424e2bc85750afa41fc34d50919da23b2454a8a97152240d465f508f9baa3cc2846c0d30261422e4d3818913514226352821f1a89421e0798692a10b138c78a4fa38fc63e8a841c32306321a240c08f18a10333ec352507f838e085c1254d318d2634c47b0507d863a3c5283dc4a90d2541e619d83fb197141de34780e3019e3d0283acbcf082d41ce346833b1e5d41c65fc8c031d0541be0c48da49d031a24740868ea0db1264234506b8d22130c834c4491a35419e7268e24a0cb3c3481c5063830e34da830c9bd0db626ea82fc9a7031a26a282ec3eb08e1416e3f980830fe141663f983930fe1415e44f8d03113934ee7b88d3b01c6313282ac9f10dc227ba829c3f307ee32ee34480571e7d3aee75d8301197541464d384eb1351413e7b786d91a8141368238d52a09730bc6d35049937a065c4dd4eb99bea3ca2680cd011d71411e6d486cf013d315e2d28c56a08b0fd41f58c4ea087104475683f51b39410626186371eb940e61ca9038a07f14c4789503d842e1a7281dc6371ba53e7e63989e514023bfc63789e113fa3e7a81ccd49071240de6318c4aa06b2a042d38a82a06732540858cb8a063105c5e78f7ca05f34843395029881a40a2816c4eb1e29348e6098d22a0572a045418227045e3122814c40b189d2c8e59186a6a04f2db46a450259e16131c33a4eb795923adc5635023872a0e2462550218d2604740718e50a03f32f4661501d8d3a0cd4789501b87020e343545019934e060c4d45017913e03b444e4ded9bda3cca80ac44b07d611ba71ec4031c79404e20184051b31404629686a8a01f10cc2178c4e9c4b389434d4eb588223ab475a500d8c5e16542778f0ca0173254048868d1aa23cba804c68d066a3cb41c2838d1895401e1918f26a00b1a342c98c131e59400e4768e5911dd3fe651a89fd1dfa28cc7fc8ecf198a2a547758a810b622a0a800c9f113de3fac28186a89b0f2b246c38ac69fff1a241898dcd173639e27fec231038a094a726c1911c993cae34780e91e553fee5168dc914553fe651b8a331d9e331454a8eeb1da22a045418a310b5e3b943548feb13ed34862d08d209fef36cc6a24ff59b9218827f9c3f31f1d) (ReplayFast.packedGroup 6 0x37cc10c88091d863b4c6b98f011dee3b9c6378fa11dca28c47688a95198a3a7c72d8ca1026e3e343f88e5319863b8c63c8ce9159639dc86b4e9f8d3602c405d824520cd442634d8fe91ff6275c67889810d2a0b3409c81431f1a396c3f88e53198602c405a80bb1c9a20247b7824115a22a048844cfb9e62351479d8139171a396c1228f6ea2671a743528695026644a41fb86910d16448406d80d10d7a2f0489b89a906421a6c0f983230632449c34989491522391471f87e3110e241c6308a0722663964238846b096a18d43178af119f63a7c7988171059e20cc626826d17263cea67dc68b06421a6c191869d07ee448406880db04f633ec626826d1e762e347b7853722752e4e45b869b1ff607cc4eb9017160233c44c08ff71e6238046da82cf059a05045c9880915a231347c687f1158e3fa45c682a319863dbc6248cbd047a43a4540909a9cdb3c246238f54a27f1a446ce8f0b08960d848195133940e1a5434583f70d4a04cc34891290d3a448406d80d117820c844eb91271292247c48390030d26405c4438e3f1696225c45787e31c8a332464b8f1b10fa224c4558ce711fe245c6b38d791cea3af47c989811dde31b489b89a9136a3e648998ca5116e3b2c47d89131a7235c476a89b3139e279c66f846b089644ac34d913f0e1a2c046788f8d227a2bc46618e531ff607cc18a8323063e0c645488c61082e100c2038fe11e863c246358c4d1fd209b44e489e314023bfc8988da51c4a007c0ca8cb721e232446698e6d216e21e444788a719c223dc4878efb1dea31c44d889c513be3fe45688cbca2671a5435283f702661a44345869d2242036c0688bc106421a6c89b913f0e1a44f40f983230c6a18cc7848c6b0bfa313413691331e7544fe348868b064244f434e9121227e18d43198f090d3607cc63585fd0c0e3134746826d228b38945c68f3aa2873f548a0c6071e1144fe099869108d6112c20b8fd5080e36747f08f42a27b18bc2b886790c6e195a89dc62722731c3431051378d2a1a2c190869b03e60c8c1fb81332242034406d8691224e1a4c6308bfd09da13c42358ca5089e112c89a8d9d226e37f40b484171ca2101c1678fe1189a189c13685371b4944de34d81f304f631341368da519f614dc34d81f30d2609ec626862504da19e46d28d41038a072c5c68199032a3cec1708f471ca22d040a986a70112021462451358d3607cc34a80fb01d2037c0758c4d04da36946a081cb1c9a02c40aa8e5aa2571a4c0ab82cd1ca12f065e08bfd17ee11ac727847b08312f065e0841922562fe47278f2708f60e9c238512b88d6119c23d83a71b992f06345869d0b36106420084071fc23c4c29a8bc108d611ec6e683cf1e8644aa5e0c69d083210042038fe11e2614d45fc86331c9e3c9c5e0912b8d3a1064200840722554486344833d224144be5fb83f70d3a1a2c897868921fb0c6487e512f8d1615c434d8f8b17f22fdc1fb80d501b60344235912f007a1a4434e844b082e1a6c2038fe11e86313c6358c4d04da37146ce9133971a3dbc898c5370c4d44be1fb8410a25743347f08f5497930fdc348847b0831442e77e910aa1fb1a2419e8e2ea01b189c3868620a25344a42b5868aa253445434e83f722521a2419e84ef1c5e0c6434551298d3a166c35291290d360fdc06a80db01a240341368c4d21fa1a4c8938690a1fb09ec63582cf1e6236cc78684ed2162105a806c0d507ee43248068692a193449c348500d8cf61a74352859b2252403434d868b07ae3c74864831f21fa034406d81f30a6617145e4912b0c6a2ff479d912f19f63c4c19a8f0b0c4944be6a28f31048e0b3c7128b8d189944ae1fb80d508d61a442259124a01b0fdc2b4862f0d02403434480d508d6195c34583d7225544b61678f30a2573c7423f8690a2531a8c2b4862f0d02372a893c4ad1d093f862ff8fe0a24b14cc78785ff1b3a3f52891cd9d1fa944862778e1ea223277c4f0911113ad447e691866ca0d341a4348511d8d1637a484c4d8f8d120c746c7511b81a21a22733d05f1cce1a7288cc68d07ae3cba88bccbf152d445634583212191444e0f9869aa22327548308c6ea21f1a4470a8f5aa21b325402d8cb8a21728cc86e4c5380f6314a884d09b1979441e67790dd1466441677e8ced214227da881ccb90dae10f2880cd191c2a3d925e5c22f17953f7e7ef86909797089c7e78c5d1891384e709868c966b2cd46244c2b98562f2c62750ff9eba301c7af50fd8d160f5c78e8b971e4d43ee3468da91b9e08746fa50f98d1201dc59b80730d4e00ec65450f7952e358465f50f5996e003c59350f3853607bc107818b1c81427e5198a311d9e427a878c7f30fe241646a48692a1df31ec876ca9321d739cc56550e98d1232dc00a8b26a05b336485b50c3992a34941cf90c30d193c5678a902d031a1a22873c89f0852227286eca351d9e3bac86e50e58c8213dc7a650e3807600347b450198af21a2a82fd05f20321a22870c9b11f7d437e0358c48a1bb2a54662502990e240a443750db885203d434950338d223d7c3818f5a9bcf406c2d585051ead40f61418d449d57432c6e4868b06421a9410c8539016a092c755903d08221194696503d8d4a1a2c85e90cb0a7240f46e48219016a092c75583210266425c6f38cfb1fb21a3c1f79032a1b32a5463f90d79526)))) (q (q (ReplayFast.packedGroup 6 0x430c34e85311e263d1427f8c80a17b34cc861869ca30f04cc3489185230e3464345832108060d941b08f8722fe1a3c85e90d31ed60efc8658eb12102430c34e86270c12320285ec45f1a25461e34583211e4e15bc1af911d0902120c8bf868f20e2305c69183950d2644bc0ab918701da3e0416686a4a30f1a2c1908f2720e245fc347869306be447460b8481090615bc691912f02ae305468c8f871a26117c8c390bd0d4a459484090430c4d461e8c18f2f1f6a420473e8f52a30b1a2c1908412a30702d472d51158d1615cc88a51819be2381a8bfc3ef1a2545f61af8de8a13f45ec6398a3513ca44444fd89f71dfa3b9484f517b945a37245155179882e2f4423851778c5a3d0a8bacde50c6e37128b9c279189945c619e8bc10d1d45be34680ad00ea3ca27b3c68d1e5e3d9c6d1516d9e5e2fec85d516b8a62320c10a869ca2d3271477e89e513f530ce345832103e63e2c6ce8f871e2e430c34e4f178a62189c78b8c331fc1459e7c38eab0c4e42046da5165859a3cc26abcda31e5e021c6ab5163895e13828acc2d11be5451e2ba8f8b0af21a6c10a91469b670a5c6d99158a2c30fac1fa8d9d22bf19e47ea515d8d2644ac16680ff1be5456e13d82cf1be5456635186911d5319e47545157859a37028aac6370d21454e35186810aea372a8a8c693182e3a628a7c36d082530f66208c3d1ec1453634990391e8d332e6998ccaa2970b2c1038df29ecf166c7414ca999521adc7b351499a4e1a2259ad0811be52dae5ba8b6b1669451e0e3824a9d1b08ac1284ff9899e1a4289dcdc90a6614c47db4b9396c22d541284f7982de33d43828f78a1af12c467a4fa58c1e3f84310501f9f1a394c80f4cb383e61a6c190868a968b0be45a28cb302be3e940b14c81866a320289ad081226939de05a8254a1834304352512f8ce61c343364d519aa244bc3464fcb96d23f2a674c68b1c2a3c72771cd331e5d3b3e64a8ecea2131a3c1a28d80974f2e9c6ee4ecf9aa2024c7974cd99a0e3d0267dcd5118db343c10c8f2e992f420430191430d393fee7288b7b1f053f4e4eb906113a934c68409088a187430c3525143a2861a92709d081211d430e1419143842a3512889c6a5215e1b948474bc99a4a134c78dcccd1e65391e34a81331e6942de85b846508ba3e1c34586a31c8e349478d8f33199a2f24689911297933abc6f2841106da398286fc07121bd3496692868a9c8f04cc34a8f1b0d1542de7c390b70d2a3c6c3454e2b859a38aa748c6911fbe18dc69186729f730b447dc4f1b8d4a0f5434682191f2234fa85bc679216e4204316846508ba3c6c34e85fd0d223464819868b06da3a4285bc691216e11947238ccd1791391e85b84651c8e2f265e48f330266450c3454e479c8e1a945e4862d08ca11742318f870d160f5c34690c30d3a087c70986890632422485782831bc61a3c2db8e990c52106c6188d30a187391c29986209c5b14cc310514388220dcc64e4e479c8e1a74316846522861a42723c46308ca1a9485b82151e360a0c857868b179232e47be8e47025a3ccc6668e2d1fea430a723cc950d4a42bc85b8bc908ca36a41cf8e2d199a3ccc0958df70822420e841869a9c5b42dc5e4862d08ba118c6a98e2d1e6604cc3488e471af938b674c8e2d0cca3f4a85bcf87216e1a2a89acfd90c412f06141869ca16f1a947c890b69e371a9410a8d46a16f1a941ea868d043234fa63fc68b0ace0da478e4de78b26379a74fc2431d3d43e659990f89ce739cc63f4c93992622625a5cb4b112d333e66790b6990b321478d4ec59d8a3c6a5e4cd250d1544be11186a49a4b0f7469286949fcb1c2c7f24e059c0a1a3a644c2f519113a862ff8ea09a7734ec3474fff9ffe1a2a783cf070d19438e87186889b13362434a5041a0821a4283cd0790d1d3fd68408ff49f770fdc7dd4fb587ee3ed2693c3ff1a4d43f687e8688a19318bc7865121a2421a8c345913d0d2144ce5ca8f30a253396472851218d3a0fdc34591211a26036c068869b03e644a41368417189a31ac3488401080e3c247f086331c5f13b47a14b73840e37cc5b98250a25344a4717913307ee43248978bf708d62f24727512fa25244cc34e859b17d62fb4786912f1bd21a2a897c69d0b3644a4899912f1e19432634e83f721922f04890868aa26718d43178f6c9783036c0688bc0a1930c843454e2f87ee1a7406b80d5019e1a2419e84ef1c5e0c745e0cbc1189a432406a868906321a2a864c6a504f631ac894869d0b360fdc89790c90d260b3c7988db31e1a13b4784869097831a6c0f98bc10d1544de7f08620978344a4352869d0b360c8c8978bc1227a1a425e0cf6d1b8a36cc5c68f0d09e23502894c6a50d2a1a742cd83f7140e04cc4438691123e1a2c3f191291c7e449c7228a910d26252480b912101b603445e0832106320c8c34d81f3226e44cc08080fb020603a406f80eb226a22dc626801f04da32dc7fd862f0ae23c327fdcffb13ae260448390031696225c4578cc9192e3c6c43e88931156339c47f89171ace35e477789a9136a1a6c7f489cd13ce3b2c47d89131a7235c476a89b31392278c5008eff146a39d475e8f9318da3e6466f8c9119a62c04678869515e233ec6d98f0d06e620d466c90b710f2223c4538ce111ee243c77d8ef518e226c44e289df13fa3bf45198ecf2212) (q (ReplayFast.packedGroup 6 0x34941e983cf07422bc4419916b0fe640b478188791d86223c76988a71ae6338478088f71dee243c7738efb1dea31c44d889cb18e627a44f29111140227f462d8cef082638dc10a82831be62b44166901f1f7a43745198efd19da282482a89f69c6f100420383a70d3a3f8471b8f1309ca433261cc69102661a348c38c830d160c8461c8412999737a46658c4a98731a742988407080211ec7f0846b1cfa189a641ce890d4a12b434991150d1645fc34783210d22430c10a82831b420ab415882930556456c6f98c8b059a344c7538ead08260fdc1fa8e7d0d12101c20484831a32015c8548d3b1ee205c42408119023603a41288c83225e3f2411986271f9e30e42b78fe100ae39fc7a58f15033e36b47828cb1051a3ea41484c0ba2f6399c71f8b4b191e3af47c98e7b202e22bc76688ff122e359c6bc8eef136a1f8c3458e4519923344642887d112622ac76588fb122634e46b88ed51366273c7ca8b010d4a0c846788d5107560e9441a8dcd1bb63c9c3f9902d06d20d7c5788de91e0621e46998c0b18123b0c447869d141227c45418ed3114e0a0c7cd8d7319c237cc78088f7059a3bdc4878f8d1dce3bec7298cc31dea31c44d889cb18e627a44f2911113fe27ec4fb8eff1dfa3b9451a909f146628c463c90ed9dd632fc54a90ec9d13461c099868b22fe1a3c190869119f23a2480a868922ae35443528baf0d1a11b4233844907ee0fd43498c111c9e42f42b28de9052634cc6068c090d3a015c1418d3b1be631a41668c4f0826181c23e84750cd9304623d8412975f04cc3458691230e455c1908baf075e30446e64bafa2ae3544099868b22fe1a3c34891870d4a02d44198cf90d12400c48388871c7e2d2c45b8c8f1d7a1f8c7228cc9123e399c4058cd1190a21f444988b11d9a23fc48b8d671dba2ebc236902d0892113c43c86931292223c80b8fed1af222b44538f031dae3b2c67088fb11ee244c4878d391df635c463b89b519fe392c0ab915d0d0e460a5d7c133230e432c5d784669c971a340288e4aa2af04cc348918722ae247c667868b19f21a248bf868f0d1a014435291850cf602d410c8e4b9b523ca42368b3300de11247d7807d0d25333e48390030d1645fc45b88871c7e2d2c3f18e451992202c6688c8510fa224c4588ecd11fe245c6478ebd1ace3b74347868d19f21a2473391850cfa260405a8e7b106611b4816844910f21a4c4a4888f202e3fb46bc88ad114e3c0c7778ecb19c226d447d88f71226243c69c8efb1ae233fa8c2d0cb08ce2ebe73e862299ff45ec80b8b010d4a1a34028880b200638fc67889070cf619e433e8a9115e2260405a82191daa20cc6d48f2908da26cc7618b3300de01f422489cf1da633fc624902b12923e546b9825116ce2b4477a8f011376407c6388ef7139226c477389e9138a27948888a0113fa316c6778f9f21ba28245038a3320aa27dc67651578266461c3458691064211b48ab8e4f08f6104a8abc6910d160c84099918708da455c23383f5202a2ebc8658c111b9a0f3c8c2869d199e101c8668fe11c95333e345832108253046345832108da11ec20951578d160f4c6e6847b08252ebe0999187175e45ec34586911d1237a434e8fc7140e399c23684491292247c483900322fe22dc4438e3f16961a3c3499017115e3b3447f89171ace35e43f18e45199220246688c8510fa224c4558ecb11f6244c69c8d7118ee26d42bc8af1191e3af47c98ed7202a119c1fa8d87222a2a443528b0122ae304460b8a830fe63dac7818d2507aa333c419898115a221e47618ed5111e3b4c4d988a71ae6273c6708f011f2a23dc77b8f9b121e3b9c77d8ef518e226c44e58c7313d2279488889ff13f627dc77f8efd1dca28d45198a3121ba3bac65f8cbd152a2a4c6618be7a1d6375c63d8f579cde2c0a8abc69d0a621a2c3488e891bd215bc23383f5202a0c848ab83cf0826101c8668fe11cae3d5c3138be721a9455e23684490d26113c6e68f6b08ee11fc6918395225e32848ab4baf8d1604cc8c3869108da0c848c28dcd08f6104a8c2c1330d1645fc34791870ade3e2c348846d08921a4c88a8e89064234943528215050609446f98dd5059a104c619cfcf1d6b11f423a912ea30f1a2c8bf868f1f0e430c8c38eb50d3a14c47c38c331a8a42048b3868b06421042619c68b22fe1a3c35283210d2208643468dcd1a4a0f4c1e7841107ea104c6198d189d6b04cc8c38eb51f0e1a2c8bf90c30d1d42f634583211c9e159485e4eb59aa21a2c19086910d3a14c475a868d1c9e164c6e686a51bd20eac7358e972102459e73e86269d6b1a2c1908eb522cd40f681e86a4a30f04cc8c3868d21961a2c8bf868f230a3e1c34886a5175e434e1419088975f101c200869d1fc244e431351878d224614201868b06ca0d847c3917f0d1e0c848c38baf07a614ec62a8c8121861a728c3c68b0d2245fc3478361230a101c8c381711a260fd48698c2b186710042038f870d4a430c619869d22d63f84313860921a9434e1af83691f0e42f28c3c1330d164614348836106be0da47c3917f0d1e0c848c383d321a6430c81f8d330d3940fe68c8401080e1a3c861869d0a623f8486a86090c4d434e7c383f51852308c86190d30d3a0e9c1d5903ea30f1a448c284030d160d941b0835f06d23e1c8bf868f223a42f48c38c291846) (ReplayFast.packedGroup 6 0x12c06f826d20cd42268bd8689211619f44c0891f120e400c45b88870d2238fc7228cc919a2321443e889311563b2c47d89131a7235c476a89b3169622bc76688ff122e323c75e8d671dba39ec6bc8eef136a3e6433d8a9119e220cc710902d042a084443c8ad10d3a281c4479089203d438677d84cb0cc23bd48008a8318e24382740d17b0d12422c33e8981123e241c80188870d2238fc7228cc919a2321443e889311563b2c47d89131a7235c476a89b3169622bc76688ff122e323c75e8d671dba39ec6bc8eef136a3e6433d8a91160233c40e38241047a2b4434e8a07106634ac80f902d10f2223c844c8a719c223dc4878efb1dea31c44d8909f1a32313c81984130c760d941b0831f1bf2132c330900115063efa84fd09f0d393d3e1fb869b07e61a2463383ef07d607cc75880b51b6a08640288e951e5641fc08c811b052a0ab473f8fdb0496341c0a1909d038a31a46058fe11f623d3c11690889e9311247a44cafa1f219e435186910d4a34b434d82cd05960b243498449195e3d26256846c995f0fdc1f9868918ce0fbc348868b03e61a3475880b51b6a0864028811902360aac6d48caf1f623f6c12a85c30b7e3c9c78e803d06d63d240ca81a11d02313287cc6910d4a43e41668693089211aa87cd17b1a5a1a6c87c8689211619e435188870d2238fc5a587e30d163914664891f03e61a945788b0113ae400c4838cf10cfa260461c8d2502e202d405d80b1106a1a344048ec5194a334443e88b71bfa449c8168893191e2e54349894910f222c475e901701d2038c0a180df1f26223c76688ab1c361fc473d8c83114e23fc7cb8f0311f6338448b8ec3122623dc6b38ed31a72243c6bc8d731ae23bec7778f011daa3bd44da8ef7136631c44e68ee7139226c44f38c6f18e6278c4ef8a0113fa3e8462d8cef19da28cc7748a811506090411f8fc91a8a0a4c1568c4d03323892774d17b0cf62a4486e8ad1203d30e68bd86a51a5a1a6c33c86a30cf62a4433e89810e1a43e4344908b110e1a4471f8b4b0fc61a2c7228cc9123e07cc5788b011baa275c801890719e220cc762887d112622c473a8ebd18720854171821904221a74503868d1012329466888b708d6449c8168ecd0d26252443c88ff202e0b3c6f48f93111e245c45581690232046c73d8c83114e359c56888fb19c235e480f891311ee3bbc69c890f136a35c477d8f991daa3bd44d98c7113623ba4540824d1f7e2cac78485ff22613ba6227869b0d121a8c0f9823d1dd22c8c01e8410a13f2cac84f4ee98d2609bc1368417189a341c204847d08ea03447c18f7f225e2d0c1198b2896471a4c34d8f3b1b4a38947e5818716ae2e346268d0701a2004c7c18f711efe2c945a18b22987334b434d86790d4619ec0f9870d21f21a24348824b1cfe11ac2258c39082d427e8bd8a07120e400c5a58ec510fa224c45888ab19ce23fc48b8d671af23bbc4da8ecb11f6244c69c8d711daa26cc4e789e713fe3bfc73a8ebd1f2639ec7cc8f9b199233448168879111e229c67088f7121e3bec77a8c711362272c7df909f150640ac773822f21d23bdc8788ee89e9f1a6c02883b307623c4c0c48d4116ce37d47d88c0a9873101c7f09130a1f33a9c3454caf845608c411a83f707e63a5434480fd1f6232bc605818521f237ea71dc69b030209b47268e251a82070c844c03b0d4d34b6696868a986f34645e78c3b0c4d34b674486a30af234b2605c219013d442e77f89fb2215427e34e8a071656427a8c0cb2b189d459e66684b71cb537a66fe81391cb5382e25a84709b1f1a241f98d8ea12b1a4c2248e83095a354a865c44b20653d5e7ab8dd69adf32dc00b8b2698ab0e743494c839d96339445a9017114d41864e789e713d2275483089c8a30f379479d4e898d221a2c099832122fe1a3c74491871906315405a8413080e10046b78e4f219642047f086a50d3a344c10c909507ea114c74a8f291be6346470581430d26130c7ba839d073237a2865c68b2196459c6894c558266461c865868b0d2231548c08d1307ea34643108c350c4546063458d13230e1a2c8bf868f2302016c3488c8318aa120424183f51a32302c8408c3721123ac435282b1052a05c410f8da91e5237cc5998b7b189219ec7468e3b225d302e099918721961c3431351818d22315420084070d3a3f84099918721961c343134c558d160c842094c838266461c8658e890d221a2c19083b3075a0ec46e6835f06c20d946418d1307d60fd4209869d0806101c68c8fe118aa46028c3d17b1d12461c099868b22fe22dc34790030d2238fc722832119e2241c48f87e3110e399c3468809222a12c42568a9113021a4c4a486a51602405c6058c3918ba0d7c2268e4f1b9a11ac7c585791a4a0f4c1e783a107ee0fcc1fa8af1106645ac20987f31e9e1a2468c8e3700ae430c10a82831b4242a47b8829504a2092c5688119023603a48158c491f5e2d540e3822d16ce407c4ea86a71376459c00785fd196e282484d4c39a2f6221c348891f0266241c801868b22fe1a3c45b8e890d1a202488a8a910962260425686931292302c7338e3f1696323c75e8f931cf6405c4578ecd11fe245c6b38d791dde26d43f18e4519923344642887d112622ac76588fb122634e46b88ed51366273c7ca8b010d4a0c846788c391c9e37347c585790ade))) (q (q (ReplayFast.packedGroup 6 0x187c5964baf8c360bf28abcedb1da940566fd825298f3227c073889c96f32de44f74ee99df63ba27d4cb031bad43667758cbf21b12d3e7c08b4f1b8131c663890f513963c52670d09b19c2338c45a90171ae532c610c8d429e0b31246fd81e704a536b63448b27196e003c00886a69e2b31cc4f28e671e9728047a54d6f9ade1a227f1c6911fc6312a7a5cc5b220d43be54a90eea223444434850559dca3a0270ecd711dab3b54885500f913e403c44e517ba2f631cc7e989e51c392d56670909a9c6f35c477a8c839daa31c48858c8296472ca47bf4ee99dea3c7e63890f49b9f373c3688f1e990743d486e4c5598aa1fc261ccd6319c2426c4878efb1db63b5488590dd21ea31c475ecef51de6251c77b90171de335cc7804ca999521a227cfce650d1d40b629686269ce72b447395111989638548884dc39b861a3a888c63d1cc1399e7339110a117422c816517b9cce45ec7cf5003a006422c7338ef09acb400c8458d649d8f422c7634cd7a116335a761d08b1d853b5e7338ed698df399c6374cc7a2f6331a660d00321163302639ce6718e53e768bd8f9c9aef400c8458d769cf7399c73d4f01a0063c0273ace7520063af266ad0031cea335284dd00311ed43d673389b09d0345ec5184c93992622ba762cec510fd321664988b0a153400c47d5065a00623fa885ce671365438673389b4981745ec519509fa2f628d26f4cec510f9419e298862696973e1c14b846e9e9f2b4480f4fa793c6271470eca011c39353e0f88d4e965b42ac7be4b438c423ab475084129e733ce47574c558fe63fb462a5169853e09b479d4d55852609bc0c3828101b635526e8c5fd0bfe3c2259bc689166e37426a7c1851a9d3efe3338dd2a17f42fc6d44b499a7e2e0c6f94b47968e2d2472850dda2f6273c4e589e913fe3bfc62d90dd1f7e28cc7e99168972b06640c880b3015e1a9a5c9c4791eed42265e582529c3b277c883d17b220d414e6e48d5120a52d667d08b58a20f27f48834c8f8b723c9a70cc22b1c31417e722869099333264348504fa09e1a6a73acc931cea417c3498c8f21ce22da82fcc931cea323c80b88b499271a447628c931c7e21f2733ce670d36417c70e869c9ceb22bc73a4caf9bf63f6a633cc21183a346420c4d439a861a92685c68f00ae342a762cec5211720d46928832995700f46558fd19fa23c6270ece1d21161a2287cc6a51baa34b434d86790d4607cc87c83f707e60fd43448c67195e19ec844868d1d6202d46da821900a23a5408c811b16e60a541568fdb1b523ca45c98b951f62050c5a18b6b165a1a9c5b38693196a00ec6a08d0305ba00747d38c51169a03da844c6910d4a3d24349908905a23d3a844c6790d461a447a486930d4a34b434d8caf0cf61c3433e90f907ee0fcc3448c6707de07cc578844f08a642245a590670d161a447a489490d262a444c083f50d4a0fdc696869b07e61a24633905721160fbc45b83eb1c7e391448f87e3110e07cc58089d719e220cc6f48e2102d2354410a821904222b44404901f213e3464627841318d200f46838fbb1f063d647978d4920720dcc5b38f0d0312352a5a5d17b13ae241c80183ef116e221c3488e3f16960fd41fb869b07e61a246339057115e3b3447f8917191e3af448f8d671dba422c33e89811cf625246bc8eef136a3e64349868b0cf62a441f587e31c8a33245808cf1038e090411e8ad10d3a281c4198de91a56407c762816910fa224c4558ecb11f6244c69c8d711daa26cc4e789e719be302c4048cd1213e40b468c8c4f10f2104c634863b111e0c5418f8d07114e3eec7c18ce11aae23dc1b683cf121e43847b24c0ba2f60fcc34483f507d6275c34d80511d2a341c0a18c691fd2302c62789c900d22cac4f1902b13fe442a844c4530d22113c3458f490d262a444c086a507ee34b434d83f30d12319c1fa83ef07d61f8c7228cc91c7e247c4438b0113ae33c45409089038e07140e58ad1140e407c83280b5101242a2832d17b1a5a1a6c0e38a070d3a2a044eb8907200622dc4438e3f1696415c4578ecd11fe245c6478ebd1ace3b7484589811cf63d244a48d791dde26d47cc869315221a944198de91fb63b140b48d510432084443e880911263344455902d1d9621e447d888f1226229c69c8ce11ae223dc76a890f13663bec77a8c7113623efc4f88b2b1a32313c898841318d2145428b8d071eb23cbc7c1837320c93d3e8bd8d2d13ae241c80186790d4643e41f788b7110e1a4471f8b4b07ea1a941fb869b07e61a246339057115e3b3447f8917191e3af448f8d671dba422c657867d130239ec3458f49129235e477789b51f321a4c33d8a910e1a1f8c7228cc915e22c04678846d1e9e20246688c8510fa224c4558ecb11f6244c69c8d711daa26cc7408a812112071c0e281cb15a21a74503901f215220cc7ed902d1aa221e444788a719c223dc4878efb1dea31c44d88fbf13e23f1c5958d19226240cc209851506e23c3470a50a9a2f6252434983f520ae0fcc344908b07de22dc1fb89071a4a05c40588835215237f4684804b0286037c7f487f10d4e43d484d508987e61a241f783f70d3607cc126825302e242a46fe8d090096037c1368e9e9d030fd41fb869b07e61a24633905707de22dc1f587e30d1607cc58089d71d024224833c171017602c48548dfd1a12) (ReplayFast.packedGroup 6 0x8648d484d11d5234d464651a98d461a0c352919f214241446928f87025e3ddc23584791ba547068de91c10d4a1a7410c91a918fa02d409984d92276092c34890e11f0e11ac2258fe522721892870c6a504323fd46a24c7d8d2219f434591a90d4a1a7410c919f166a12ec63e8f76a33f3e448cf51c1a37a12a44a4891f095e22dc3478693202e324c3488e3f0fc61a2c7228cc90962202c6688ecd11563b2c48c8d671af221e47f68f0318a622444538b55122a34e46b88c7719aa3e4c76b869d16021a941fb846107ea0fac1f98eb1120e1a248408281121e01448628efb19b23bd463a89cf1f2a470457888870d3a31a46278b2b1ae2229c5aa890f1df63bd463a89cf140e35cc7808ef71dda272c4f490e11fad47063528219056a435c88580b522753f5e503869d18d2313c5958f9b1b0e2f9c2988fd697cf2b44548869b13ae3fa44f189c513f6277c77e89f720aa3b4454a8cc71e9e32f46b08cc3197e2f9a8dec6a50d22086434591bd0d461a0c67b90a1237f3e4425d84e0a37b1a9434882190d1646f46cd905109763e4433e84e0a37b1a9434e821907ea0fac75890810cfa3f5c67b913a981b086467b909fa2761882749cc951d26387c34484f30632427c20d4b598d4a08646f98f9116b142868288df31f0e3fd48d250d78d061a9410c905100a235147c891351fea33d47bb90d70d36094c71284a91f722d9c3498fb11b9e353c6fa4c7d8cfa1a9410c8d25213a44e431250a98d4a086469290a8994712bc6515183a1b6460a71ace351eaa062434d4ea58d16428c7528c7c9c3f387c34450998d1615cc84c51bb82460542792cdf51e4a1aec8dd4ef99df63be44908f011c7e4282720c1851c8140a664989171ace35e466d88ab1d96244c69c8d7118ee39d47c98ed71daa273c7ca8ec3111e229c5aa890f1df63bd478f89cb21ba27a478a8b2b1dce40a460651bb9e52373c1048fb0a18b46d469290c4a17f014485f51b99f1632cc72751b795022a0c2d585ad1a394316028868b1f1632cc0f48f2707aa42fa72ace5521894176228905ca36b3e2c6598f26a367034406d8c4ca36311648d7c475082d46b62078f5a99b33364347517987d645e2862cde51cc2431468e51ab8496372431051a7a34e1a2a721cd9d1c853f265408fc91505309e6e48c26a35332cc20850bfa17e082403e8f28a17f01447d890be9a3b347434851a79e3a1bd46e6507d8d36016c028869d20fa1a227e8ccf11fa146968a9824b1f16372a8d1c44908d946867578fcb04a1467e25d8f76a33b3db45c38eae988f311c7b0507d8a6241f259bc68b06be3732854c24b1b923f5a5f3ca9317cd41963418ff51be5442e341862099e32ccc04f4c399dde30e27a7cf4f19e1407e80f8cf09f1b3e3467850e193fe3bfa739c5b120013e267d08ced1dd62a547c48e72981714d4310509f97a639e2660d003198227844fe8cc4a1eb22ac6424ecd90f23b1266bcd6f19ad33167d08cc49fc70e647f14ce786421042698cd310c061a7274ec1eb1d393a068668e3d0c3a3d4a790c39707363a8a5bbcb771e413e265498e71197d399e6398e6699d713342658ea2998b33b46628a951da239c682a8e7119d52f965f28f889d933a943454f9d9dd6415488bd1171f39331e6638ec89f3b3e747644cc5998e3312675cceb1d0132166428ce69927324c7664ed3990a3b32762cec51129336e76288929bd337a44494ec39d86336a66bccd71da53bb677690f499df33bc84f4ced99da302a63bcc7721c131d663a910a99cf339c8324ecd9d9a4192672cce521513b2e76590a8965b14ec5964cab99561a2278bcf170d35379e2708f3297672ecc6f34e519ca21a4a6abcd570d192d165b48b4496e72dcc35251938cfe464a62dcc5b0d1545a68b486a2a297452c35250d7a1ae1a528add15b0d4938b63408e2ca00f3494803500b9a4a402a8cad1950d1532c665886a49b9f373c3464f399e721a8a599cb33166d444e7c391129cd735447354e139f0e384a8cdc5ff0c413e9e34d89d720923e9a7a2c90f111e3d12877c5630ad6312a6ebc3f908212f2e5408bcb15052d663338f76a1371a2c8ca8f270ad638528c2c8a71ac6227c769848f230941864f3906113ad338e671909aa20b44145ac8cc318163a046eb8eeb197e43bc5814e9b9a46304c74d8f5aa3333b9463d8e6e9afb15d46be51978d3a281c5958ee49dff3bfc84f4eef9dde43825c8cf3f05022e427a5c9df1e953aee75d8688a32b393c37d8dcca3270f6c8c6519193fa43b68828b5921d9463e6e48da4a31b12ec27050a198a635ca711c7e31c45316e1e883611e393f0e3e687cf06c63f0a81fd03f21c1337e66f8c5b214227fa8c5c6a30af235f28c4cb671a95410e0c28da49e8b229c5aa4ee598e6399c4f289fd13ee441477290ed98163a048764e039d6e317c6c34b9d973a380a61ccf99187140fe6bc8eee985730ac77a4cff9e0633fa845d1250d3939466838c4d05aa3942606cec318193276351867919393346668908aa1df43bc7374c2b9df643564538b55121d46167618ccf8fe63c0a8c1c0f3189933fe7618cfe9c9742046a250918412424285ed0bd1dcd33fe7738c0d9da642f67788ef699a7422c6688cd31016304682c8f029dfb3bf46054c539d863b4a6d8c69d00a6085c6d85037873a40dc6294b2d8a5e)) (q (ReplayFast.packedGroup 6 0x19fc25d8f76974344a42354b8b971638927c8c0e91c35424e85b8472a2173e1c6d984669c5737547154def8d221a2c1b28dcd17323d7a72fceb717cd44367c38db30952468a67bc0e91e8136ae6d9846c9fdb40ac7d34eb3838e388288dd11b1d661a8c3418fed0d4a08643458dab0d1e12bc6518c9719ee34fc8868e5f1efa37bc885909316c23e443148ba11e4e36dc5eb8be3097e3a8a6d5d11b1d661a8c3418fed0d4a086434582831a8e374c6d58dcb0d36424c05a8b591faa36c47c78688a2373fb435283ef0d1e0a0c1f986891d661a8c34182190d16351c6d5869b223639fa759c67d0d4a3fb410c868b1d66366c25784b10d1e0a0c6f9919f016a36fc689869aa33f1a2c8cf8690a18b0c6419086890d3600f464d4d9b9d661a9410c868b19ee366c69f8d451f223fd48da824a9d671a947f682190d160fdc1f7868f1d66016c1418f711be6431425484b10d26050c7948175233e1a427f6cfed0d1e12bc35282190d16328c69f8f91231a1a42590cda5164233ca7f6c6a51fda1a7410c868b226a1a8c34190a91faa3a4c3518683214241440ba8f871f7e3dda749d1350d461a0c35290a904321a2c69290a0a15344d43518683215212a434984b10d4a1a7410c868b1f220b446ed869b22363f543038e931c1e3f047c38db305c2374c2358b59016a42747f94dcf914e314c4484fc18d161a9485484b109521a4c7c882d1226a1a8c6ed869b0d3a3fb4341911b1faa181c7498e0f043235147fa824b02ea467c3484e0f9f16079c0f68e0f214631247e08dcea2371a8c3418e7d1fa944d633e86a5226a0a5c7c3911b215212a47f68219181611ac85a8df301fe44a46f5816f1eed42d689a8c0b0d161a743528f87052e11ac10c90b5016a44ec7f9cfd5082e18843078bd11fc142d6352919f0d21302e3529135215212a4349821909623fb46058df31cfa42b2605c3f30d120144352868b04320b8474a81431e5205d48cf8690a26b1a2c88d86a5215212a4349821909623fb434e90511a8a0b44840867d0c5239f489a8c0b216a467c34851358d4a086434591b520a23514840867d226a1a6c3148e7d020e04247f991a91fea36e420882530d122da47d88cab1b9d3fce0b9919f0d21446e35290a90d3a086434584d5223542a67f690a90d161a8c3418cf70d4a08648508f911bb6138434d8ff31f722d946da8d471b6611b48d28467179a309a5b2c68900a2041c7fa824b16ca07b47d88cf1189142a635290a91b363032854c6a51fda086434583f507d60fcc34490a91ef230347c3829708da360c6f980ff225211243484d838cfa431635291bf0d213036352869d04323514840867d181942a635282190d1634941ea8f911c22414459a8f87215211b48628d82a37b01bc6a74ca39f0e36cc6514fed8d3a1a9410c8fed0d461a0c8de868f095e0fbc67b91091b0232547028b6108ce3fd46a351bd8d4a1a2c7f686a30d061a748de90b909521a4c8e0821923563e1c6d9846b1b96374c7c58fd520ca336485080b517261a4266cc6a51baa0b845ac8665016a3a640bf51ab8d4a1a2c7f686a30d061a748de90b9238212c410c90511a8a3f547fa86071d262d8405a919f0d2147067588e7d215942e635286a30d06086467b86a30d061a948508f91217233d27f6c6a504321a2c7f691c1216a1a0c1579051233e1a428e0cfed0d3a46f48e084af09521a4c352868b235633647c3829708d619f4352821922361a442258fe51be638a405a91af1eed3f963528219233e3f9405a909ea23734947c8913b166a188266cc4af09521a4c8d586a504321a3c8ad868b1a8a46a48408281170e313433e86290c0e3a4c66c8db9223546ae34786a507ee0fcc758868921020a040288cd904da1a6c298913920cd3fb634e91bd23821a9410c84af0d1e1a2c7f691ab0d06302c7c38297056611ac83286910896435c6f98eb91c51435e34186a50432467c7f280b522761882832cd251f2241941254c0b8d061a9410c868b20a235147ea8f9121023fd48da8c0b0496186430b80b51eee435c25f86891ffe0c6469386a91cf20bfc6ce51ab8cfa1a943458219238212c4257868f09521a4c8d5829520fa371414b8f8708d61a442258c8b1c52349475cc0b509763dda714d081043244ec89c8624991712a434986a5043237cc6458cb1233e12ec7f280b51c5244ec89c507d9f1646d40f481f320fa349475c51ab8d4a1a2c82891ab1ed93fb634e91bd238212bc45b868f09521a4c80b8c9319aa12c44058fed1f5a33444a486a50fc61a2c1fb846107ea0fac1f98eb1120e361c3448281122e01448628ec119b23d0463480df01d241145958691123e391471f8d671e063b3443c8d7918a622ac76b88911d96229c4898b551a72243c6b88efb18ee3bd463a867d0d4a4204503869d04322c0489a869b13ae3fa47cb8f9b139a279c4e489ff1dfe42fc8858ff522762e5471250bf95e237145f382a31e3e42fc05a897ea3831a9410c91c11b363514840867d181947063528eb1210219f460651a98d4a1a2c8288eaf23573e448da518d8cfa46328dec6910d161a748de86a30d0646ac7ea8e7d235146ae351868319ee1a9410c91bf214146f68de86910d161a9410c82ad056e34fc6a290810cfa467c05a91aaa37b46f434e868b23821a8c3418fd51cfa46a635186910d4a) (ReplayFast.packedGroup 6 0x3c6e25b8f1a9d1b40bc3528e8d0d462bc44eb869b0d1e2c0445b86930d222b444a3891f07ee1a2c3f1907b1c8a26046698ecd1da633547c98e7b110e0fcc71f83f50d1221e40288d55111e415c45688a71d962d5448c89151ace34e46bc8d711dde3b547cc906119be42447c382951b663a4c7a4890f1df63bd478f89cb0cf62a4405a82191b523ca46788fdb00d2407c5ba902b1f4e3ec2848cbb51b6a420473e862699e31a2467881f30d6e42428c3cf33230e3ce26afcca916a604c2678c68904323f6c112822b1f6236a46788caf03da357c6438f871e913a365da8e7d0cf2188a848c689212208647468fb11fa12ed681786a5016a08645da914723561a8a5dacbb5235619e43514bb58d222ed48d5d13b1b920fbc1f9868f0d1236bc755869a976b1a8c31b8f629ca3036c7284b2d965a1a3a8aed15d0d492ec65d88bb498ab2fac62a4bb38d221a4c261815e990730446414e5181aa3942740ce811a313936726869aa0c703ec8314bb5976a2eca87dd0fb0d194436886841097232e443474c8f8b6a323a88bd1170d45367e6cf86a49d533aa43515037873240da859c3a3216547067c3908ea2cb459435250b9a0f61a52669ccc919a531565f78c54a28f3e2c702869d228e1a2a702c219213944ee10c913aa30f37946d34c2f87ea41146179068a09730c48254ecd9c7e3b32600cccd09723cf284ac6910d261124345909506d243fc730840f1802393a7e6c6910d2611247b086a31f9a10cc137918720d1315662a8cc10d1936061f98c26a2130d941b08c80a0c7341c07f90629b073d040b491289ef309b41378d069b9f34e47708921121e38fc6e78b549ca30fdc068846b1cb23942606cdb308d543ee87d806f1f6237d41068f28984f0c6420c4ef98d4618dc6e94f459d863d1477c4bcd8632375c6ec51a5a26a275c80b8c9319aa245c7608e7b1f321a6c6058f4b18a6386c78187f301161fc2726c2891c9a2e147124daf8d3a0a0c6d74b6d96da352a5b2cf81071e3cb27dcc68909de43f28d4c9fb1926245c6f488ab1d96244c76f8d791dde34e46b88ed520c2280477f8cd51d8239ec4e78f9519be3e7481a8b5d21e2400a6f5c68907f213cc87e4cf78d1e012c67b50a190121a3471f90a0a16b12b482e50d99f4233b473890d8981744d478a8f4b1dce3bdc7808d73113e227407780e11c353fce69290a49f833b9c6bb9059129140466298d629dc71a341a28ee29bff1a2c83d8dfe9827304c60b867297af2f5c3f94ba38d3a3d545d18bab2021383e3528db3207945c619d91709f7f38fc850c88719fd3a4e6d9890699831fcc81187f0982333246688879111e229c6b1901718a6304434950d59ae23b6c4a38efb202e43527a5c9cd138a279c7a54c839bd233246688879111e22b464289171ace33944898d391db23bbc5aa890f1df63b6c75e8c829d7737a46648cd110f2223c4568c85122e359c4538ce5122634e476c8eef16aa243c77d8edb1daa41844e5913514023bfc73a8edd1cf63e6466f8ebb19821fc46bb90032153399c4fe9034a26b27944f18fd313892f065e08df296e32dc47c04cf39aa2375469f517384fe45ca638c68d189616446ef4d5d93e2144c6ae50bd8d26252480b90bc9de73b9c7798c709b7f08446fd4f8f8d3a071c7c74cc19992334466d88ab1d96244c69c8d711daa21e444788a716aa243c77d8ef51e3e272c4f18c93122e359c6bc8eef1cea3e4c73d89cf1f2a418466f8ebb07121fcc660519f94023bfa841c3212105436e5c68e249a2b34543525087a10e436a6cdcbcb19fd367e10a8d9e9f1f1a7410a8dae96b32b4465e82811d6d33fe6648cd119b622ac76589131a7235c476a8879111e229c5aa890f1df63bd478f89cb1926245c6b38d791dde39d47608e7b139e3e548308cdf1f4e3c548788cfe974f2fac7e38bcb21b936566ca8ba70d5133ee35282cd19f634fa5ebd0390fe12e9e5d3843c9c7718a45f186209e5715941b48e4ea22f04cc7b650b39b9a3c9c5fa8c03216540d677e8fa1198a41545488ed1206a445a75ecef51d7a25246088c529d63004c7bf516fa0c2280466f8f9d13be275c29c8a91205643727cec9fb1dfa33bc4fb902b1f392f961908eac9a032fb45f88ddea1b7436c68050878852421a830c9cf20c136de68380571ee13dde1038d6ca3271a9413d82cf1b213a761368e9ca21b0fd46ec502fa0f61a5261cce7b187144f67e78d2104a130266028c4b1812377a602cbff180a3c72651ce831a462ffc78e5149a2923672616cc2d189d446e3178656a2c70c6401e8688a0f741ec8b186a52236328c34751638d4a086469f511ba236458c342907b0d4a08646de8df2a0f7446c8b186a50d22375434585750d0a0f6c25d907b1a0a18dc89e902ea1170a0c8455163a236458c33f86a5043234fc6f98ca31b7a1a3a8b1c68b0d22458c7c386a51b6646fc8868693059a0b8c17086a30526446c8c984bb07b642646ea867f1eee13842588db717ca15ac8df868f224a1a7402d916f1d6211ac2268d211d6a105a758c68f00b60fdc1f98eb11e5634ec344811b023238ea6dbd11b0d160f6c84c91930d1e19fc34d90a30d12449473f51bf87d63a2a8c9c4af2325458e34884bb223619fc34583db0d4a458c3478dbd1b694236090908ca0f70b3483d91be9eef1a2c88d83db0d22))))) (q (q (q (ReplayFast.packedGroup 6 0x353a803c6a5171e1a5434586911f8a04cc7998d251ad2428c34484611a261a6c6aa90071e7a046408d9193052e3134831811d02623a947fd868d03d612d42568f83082e2cec2048f7f003200745948f71031e42046a58dc9201936465c786a50d2a1a2c7e281331ad23ccc2308d130d36401c69290a31e7a0a5c6c880ff02123c64724811d20423a94256868c9e331a9414b8d9302663a7478c8b6302613c66344811f02523c640c2820718913f1634884631d512d8e5b181509ff71a9414b806d20c6437c34684ad1ff535a606a868907ee1a2c18c84109b531a2c18c8410971f12c45c74ff78d4a0b347984b8fa0f61a326a9c6930892130c6a95185912238fc6294c4789da311a771c68d096a3b8a623c6331e19461e23d84010906120423586331f65391e2418481225d434e81e869c9de73a240f9869aa11719ec8454ec798c23302762cc931f5a33447818ec31d8a22ac76589191d8e22444538b55122a3b7c6bc8eef19aa3b0473d8d731e0224447708d711daa273c7ca90611e8a3bcc6b2cec71ae63c0477b8d651c7e24827c4cd6115223e227e0cc9118a635cc7808ef71f8145f6793917d1b9941360ad80b11bcd3cae795868a9bcf379c0bf4ec99f0e09146a24dab9f0e36aa698d0b91e653c6e6928f269f3f0c847324de79bce3cca636cd5118d92d2e3468d991b463d641e78c80a247192431691229bcf19f46f34fb39baa3eca6f3c17302ea05bc83d868d096237fc6f384bb0d2136de8d98db6a11b437c624908d18992e7634586a91d462e7420c4d8b9b161a92617d16b0d3541c68388f269d1b18243089044a3772ccc8dd50b982ae383a606cf871819383e70780b52171383e707868f1d1a1a6c8bf868a9d1b1a2c3498e0f0d1e1a4474686a5185e1a8c22484ab169642e474281331e7237947cf86910d2630bc707868f095642e435286a31d1a3a140998f1b089239845a58d311972424c2398c950d261a3c25583711d920864857904c9c1f30bc35186a51d1a1a443498e0f1f0e434c34e913b0d1641ec34a8ce70d36391c7428133230e101c2008fe1188d391e83d8695185e1a8c7238e8920f626044a3891f1c1e118c48386910d261a2c72287e319a63b343528c2f0d46221c71f8879111e22b425588b71d96244c69c8d711daa12b4405918516aa243c77d8ef51e3e272c64289171ace35e47778cd51f2639ec4e78f9520c2337c7c38af116022e3c18c868900a246f47fb8a91043232cc6d48d6900d23ec47e28fec9fef383c7c390d30d3a1a2c3f1907b171e3fdc7f586a5185e1a8c18c8689237a014418f83150d221a4c256913b098619ec6da90810c4a3c2c1b083d118b6315c10c856b206e3ca27fbc6a51f0e3fdc13d8db49fef26044a3891f0d221a4c7228cd31d9a1a9461788871c7e21e444788ad190a118c48389171ace35e477784ab116e3b2c4898d391ae23b5466a8f931cf6273c7ca82191fed46166698879111e46127fbc3190d1201444eb8463120e12b440584ab116e334c43c888f0d461a947c390d30d3a44ec7fb8f29210219ec5bd86251e3e185c30c8ef51e423bec3f9890f1e0640445aa51bd843a46f25bdd0d3140e42444fd8efd20c227fc77f86a50d461a246aa805119be2bc45808219196636d469f8da91e522b44037806916f6312481590491dd627144ef89f720aa32fc54b8cc7203e45a46268c5f0cf6422a7f6cfed1e9d2e3e74684109c8f41ec34886930d4a30bc3518e0f1f0e434c34e913b230e101c2008fe1188f18843868626972332545c84c439886311a707ce8d0d221a4c224846b0d4a36cc61786a30d221a4c7468e0f0d3a44ec345907b0d2a391c09981191e66344c34d9187080e10047f082190d221a4c0998f1b1b26425c6ea8b8f19123c3c7ed4e0f8d4a087c224847308d612ac707868e985f1a4434984491d1a1a94617868b08e611ac25584ad0d1e0864708868906321042617c6a504321a2c35286910d263a346178f87187638b48b390d30d3a3dcc256862f0892351c85790811eea3f8c79480510d122d8460a8c0f1c1a381489d8f8b19392d8634886930d1611243178e2d22ce38547ef4fe3873a3f8a716cc2f0d223a343528f870d2630ec869869d1ee612b43168f090bfa38b46da821902122d8433c8ff49ee71a4c7c38c3b089211c410c86930892351c8578f611ee6459c78d8109025a411a61dc68f095634c47be50d3a1a61a92617c691185e3a347848c3b188219e43144c2f8d223a34349862d089230bc7f3868f095611ca7f3cfe71a4e1a727f3c6a5043e383a693c62d1a4e17fc3448fe71e8601b402880d50d3606246a68f18985f18b4224846aa127424c2384e8d87de3a3261ec6910d26112461e8c2ea35b46b46e6504b8d221a4c2248c3d209634328c5c86f1a7a21c2848c9cb22693a363458e8d0d1e40bc848918b0d220fd45da83210d4a41ec05a8413186e3a247c28119221a1a4c78d8f330892086484c8b41095a3d848578cf096831a9410c8c6b0d221a4c7448f1b07e61a240288bb5089236a4794806900de2d047d78bb31cfa19640b286271eea3eac8408081196a37ca7d7c3211bf63ebc657825118ca356c7c591b91c2a421434e50998b864262678c46d1ec237546c9518b9d1a462c34850919d1a0c845da86910c46188461a910c9d1b2ed47468e7d0c45) (q (ReplayFast.packedGroup 6 0x321448b8d670d1a304467289131a723b647778c39129235c476a906107de22dc5aa890f1df63af478f909114023bfc4e58d5507ee2b444eb8e751dba39ec7cc8cdf0d26405c5808e5303e62f9c6848c4d02e235bc8a5824b1f82407c10890fb9cce46a273bcd25083230346dec47b1b99323e348907b231a1a328c7ce071c6a463a89fc4ab1d09432e348840121953bce099868b0d223bcc89f86891b020fcc18c8401183a465423d846b181a120c240867b1b1a444c6478672a27f3a2434d81f31de604cc348913f1b7a308634d8f8f0302071c10a8c210d1a02d46d880531cee420487d8b671e1e352c2de85c1007a3c9a610c68f07de329425a8f87222639742388c971e1e334c20b513f9b7a1a7280ec625203a44fa60ec69d0cf644926dec6911b7a43f460e8c211e1136f633d83eb2249334e23d8eb50b6e16cc78e4ef38cf604cc3458e890d361a443498e0f0892130c34683d7224e12b47a483ef07ea39f46d58ef30d1e334c20786291b7a40cc82090ff1c2645b47e68fba99a71a2c34683d720e2426c2c88f6a9cbb1a3c16691651a7e42046878e5c9f1f1a741418f8e987312b474283ef0d1e11246d590c30d3a30e46698f48987339f47ea867918723ce46f28d7e987312b46d54d7f87ea35fc3454cd387de1a3c7c38e7d1faa430c503867d13022c0448388b707ea0fcc3448d5520ae324c48b8e751c7e0fac89188871bd222ac76589131dbe3b7457890fd1522416456881f31d12247c34587e313ae34e47228ed919a621e44478d7f1bca18ec32e865f1e764114541901f04da31ac5958c3919ae31326bfc4c3095a3d74730906906c217f432c900d0a5a14d471e90130862129a72dcde70d2204cc8c68e5b03e60b348a58d9f020e03fc084869d167212b47fc8449216a35fc7c391bb1c92448c8b4514b82ae379c0998907202e221c3488e3f1bd243d448b8e75123e359c76e88ab0fc61a2c7228cc9059a367c503869d16023a244eb8d6122ca32c48a58f8705260a5415a868d101232948df8f4915e2334460888b7129221e46728b551af2223c489890f1dae34e477d90d51dea31dc63a8f9920c2337c70c90f118923c0c59c8c5301c6341c6b98eb71fd23c048c689c91dee26044f18ee71dda2b4487e8a011cce31bc5488eff13fa441c7c491049c33055c6f381330d1632c434691651f0e329445b82b515e21a447a491bf10120a541668d9f140e1a7458089070fc6247c7448d612092394c8c689811cb6046c56890fd152238640e28eeba02e221c71f8de921ea245c6b389491af239146648cd110f2223c4558c1119ca244c69c90d518ee2d544878efb1dea31d483089d71392278c5008eff1e3e33fc4e28cbd13be330c4fe8fa91dfa39bc7758c7b152a43b48758c6f152642f47e08cbf18a6415478189f70fe61fc44f889ef16563fac04183830a062f348868dad18b23a8a87ec67b22492d9634880ff1cb646362588dff231937be34586910c52403432f86630a5a14d47ae8def1cc2100c1b08c810d52429c5b24d37a2623862864cbe917da34cc74484e30d4615b48644d698d1634141b48c70a0e341c46e64ff9889211b27dbc0b51b923aac7db5175863210428a4c69502ae3cf2702cecb19ca22dc87388a69f8b40847244b8f8d4a1a445c78f87052e3aa25c7c691171e118c7544b8f971e1a44860869d08c2105c8068401080e3f825c7c6a5171e1a54860869d0a621a6c0f98fc50d1a02d47024fc5971e1a547e2869102ae1a2c35281332292118c860869d0a621a6c0f991750a6637247bb846123263fe46b484b5095a34dc08e813121fa36a434490df16463754172825316d208bc79c8637225d2c8e08e80e31e8e14c434d81f31b921a5408e80e30d22054c0aa8b2320ee00647bf8409082d2c8e08d816d082e09342048229164543f60718f711d4e105c344840900323dfa69bcc4d1c92355469b868909ea43f28bac26d233a45d433c8656a2932e3c34a81330d163f147c58ff921821a748a485bf0aea3abc6f28cfd224945265c786950d4a1a2c7e286911eee45245ae8b5b21821a74230845718ca3e2c0998ff91ad2413c84b8d3f1c9204e409a81311fbe3abc8d08de502da02d47ae868d081212d47bf90771b7200643444fdf9baa3e2c3488ff90d1615c432686471a3e3f7c7158e9917e60dbc30b8619227a02d434691092009413e3528b8f0d2a1a2c7e2869121821a7422b81571ff2354410c868d209e19343238d1f1fbe34a4609836f0c2e18648848f2ca09f2e3c34a8fc50d16118422b81331f163fe47578de51cc20dc42084f779eee1a928a4cd69171e1a540998fc50d16428c098846121be1a2418c841098cb3e2c5c7869502661a2c7e281571ff235a48ce85790c9a191c34d8e9d21821a7485181311a6a347c6328d2921be4522851c6a5023e04d46c98211040e31227e2c68b0d223f1485186a5052e2e3c34a81331f163cf408c811b1e66464c6b484611a263a9c20b84110d361a242008409080e458c6aa904f189a418c08e8f7f02623fec00c806d0d1a12d42568f7120423e0c84082e5167640348458b291b9208a4129504f8d363e2c1368f6d058e19345c6904f1ede1a746e49136a1472e3c35286950d163f140998f331a4a0a5c6b484611a26428c34d86891b220b448038e9d21be04c408f8c490422) (ReplayFast.packedGroup 6 0x26040f98a910d16241c3f1891f1c42094c692816b198a22dc30184b5068a440c2388d571cb23e0a662c9d71c7e221c6f48e45199220246688879111e22b464289171cea359c76e8e7b0d1a304467289131a723b647778f99129235c476a906119be1a4c80b869b16aa33fc6cd890f150640ac7dc8efb045e355477a90f11e3e3c0c8488c53140242f477f8e6713fa331463790031fd243a46838c4d236636040098123218d42867798e890d36457c578868d0d2204cc61c869322b63fc46478981123e241c71f88871bd21f8c3458e45199220246688879111e22b464289171ace304467289131a723b6477789491ae23b548309017160207cc54889d7055a09b41378ea70822105c8618d3f189a0c5418f8dd10806281c6ea82cd1ade44c47a78c911c42094c6298d25016202ec670890f1df63bd478f909114023bfc6058bed17d2318477188b7214243ec7398a8298171a347228907181622dc25a8e97186611c2605c68d101230446f48cc919a221e444788ad19ca244c69c89491ae23b543498c9118a633844878efb1dea3c7c4e59091190a245c73a8d671dba39ec76c8eef1f32418466f90171f82302c7338a8313fa33142d68cc120053fc674489d71de61a6c64789810266241c3488e3f110e37a43f1868b1c8a33244048cd110f2223c4568c85122e39d448f8d671dba39ec3468c1119ca244c69c8ed91dde3e6461c89491ae23b548308cdf0d26405c58081f315220fbc1f983f51cfa22dc3448b551f1e243c77d8ebd1e3e4244500915f15e23fc468482ad04da3de48618a071dfe41047248d6f19223f0473389fd18e6094c69f82cd1e9e40a46628a83200608bc2d68ec721e131ce3f186911c7e0fbc45b88870d163914346891f101230445aa890f1df63af478f8693202e0fcc6b78fc118e639f484086270d123e3c7ea915f15e22b446f48cc919a221e444788ad19ca244c69c89491ae23b5464289171cea359c76e8e7b1db23bbc7cc8a911aa20844172916f165643ec80f81571a5e2ce46f78d251c2d45be73e915f15e20fd41f783f70d2244348228d19062a18ec8b78c991eca114c6c1836d1d9d45be29a9091099a33342658663167240048b78f4ea0833a2434d8ff11a120ab48618a07026639f41f986891f1e3f54346869118721a4c7bc83f50d1641047988d451f76443468c90f91aa2117c22c8f2f06da40ca7f8cef31d121a6c0998e7d07e61a247c7915f15e2323c4c0891f120e1a4471f88870fc61a2c72288090d1a30e44a483ef116e1a4c80b8b0115223fc48728e5b1e9e33fc540823d1a8a37cc7ea8f8721f1396e744869b229609146a150fba12237a46648cd110f2223c4568c85122e39d46b38edd1cf63e6486e902b21d23f0487d50e5842234aa7f8c69b07e61a247c78e7d210244c2684ce890d360fcc3448f8f1cfa0fd40f9868b0d22389468490811fe227c44f78fc716563fac281910d208a3464675900d0c76439464c85110a1e34747b2845906e23c327f8cef31d121a6c0998e7d1a12420487f8af1191e260448f89070d2238fc4438de90fc61a2c7228cc91012334443c888f115a321448b8d670d1a304467289131a723b647778c39129235c476a906107de22dc5aa890f1df63af478f909114020a0c5038eff13960fcc4eb8e751dba39ec7cc8cdf0d26405c5808e5303e62a444fd8efd17ce39246b78fc11cce27dc82a8ed1152a3fc4663824d04963d3c10881571cb637ea7f8ce890d361a347798691026630e434983f30d12355464789810fc638fc48383ef116e221c3458e45123e20246088b55121e3bec75e8f1f1bd233246688879111e22b464289171ace33944898d391db23bbc4a48d711daa41848488a011a120a0c5038eff1ca62c044e589d71cea3b7473d8f9919be39f484090ff15e22f9c68381f31c4a0fdc692816b02e23d047f88c951aa20b9c10882e51e5a3cec8138f809fe33a2434d8ef303e604cc1f9868907ee0fbc0b8868d0d2230e43498d55191e26043f18e3f120e22dc443868b1c8a247c4048c1116aa243c77d8ebd1e3e37a46648cd110f2223c4568c85122e359c67289131a723b6477789491ae23b548309091140234241418a071dfe394c58089cb13ae39d476e8e7b1f32337c73e908121fe2bc45f38d071e823fc40b58d25202e39246b78fc11cce38947c7825316ce342c2c9859b1c2a37346a7840f235240cc6978f4e9a1737a4664880919a221e444788ad190a245c6b3868d182233944898d391db23bbc4a48d711daa418445b8b55121e3bec75e8f1f212228041418a071dfe272c34d86891aaa275c73a8edd1cf63e6466f8693202e07cc5f38e491a0e35bc7a08fc1192a3fc47338f2d1a9e35248d48b4f059a3d3a684c3f30d120fbc744869b1de634248208a07042a342c0b88eb29a133a2409983f30d121a6c77981f31c4a35547c783ef116e39f41fa83f715a21a343488c390d26405c4a48809191e26045808a910d16391448388870fc644348228d1922c63f54634863b1b4a19e46838d091e9a06145788f7102e2046408d8197033a012c00d914b21e23f2465b8ec5203d4106744869b07e61a247c78e7d0bfa410457890ff8cf218a2820ce890d363bcc09983f30d123e3c5958c6b191e260448f89070d2238fc4438de90fc61a2c7228cc91012334443c888f115a))) (q (ReplayFast.packedGroup 6 0x41fe6478de720fe33e43448f2507de1a3c0288f29027e383a792cf25221533e67c383f319f23c963808c0ca0ff3acc34e8fb71fb60a547c38c8f1bce42e466686930d2246fc83f86891e4a2cd6117900d1fc22cd431d8dd5225d41fe18c83f30821323e744869b1de607cc647907f1a1e44fc05a824b1b92403289fce8902663bcc64786910d1e0fbc89f869320fe343c34d81f30d1a329425a8f87215e3a5c2388c391a4a46f434e81c704a6397420b847b1d6a3c745fc8fcea37b1a3c34684b5068a370a61cc68f096a3acc34e83451b85343e34782191a1e1a3425a8dc2a0ff04cc647868f20fe1a346528f87192d41fe647868f1d121a6c77981f3016a41fc301869c991f3bcc64782191f6e30e46ea8b35201930e67798c8f1c1e02d410c8e890d3607cc1288c39237a01447f8907f0d3a04cc3488db5237e428484085ff166a32c46ce90f91c1142867798c8f04323edc8064db59de6323c10c8fb71f0e36d4840900c9fe3089c1178fb19bea3ec404f4c398d123bcc744869b03e6323c05a821920fe3edc34e86910d16360420084071fc24032759c2151d6532160758dfc991f3a244eb8ef30d36323c4c08133120e1a4471f88871bd21f8c3458e45199220246688879111e22b464289171cea247c6b38edd1cf61a346088ce5122634e476c8eef1f322c0472981f3152230e434989491ae23b548308cdf15a23fc48508d51042a0844103869d140e452c840827b05020b9c172914d116e2d54662890f1df63bd478f90911396280477f8def221a2f348b18689201a3c2469b846b1e86396428c850f231e0aec7bc8af1219934de3468809182237a46648cd110f2223c4568ce5122634e44a48d711daa2d544878efb1dea3c7c8488cbd0d26405c319862d17ae2f2c5788f03203e330c62991691f5242f46268e6f1cce35bc63d89fd200643b26f7cad10d261a34729869b0c0e2cac8af8af1203e2f9c0ab8d0722522ce46248def1a4a34da8a6d0810d3a1a3465284b5068a041421e84711eb239648a6863317fa39b28a5cff1082e3bcc8508215140e1a741088ff11d121a6c3468691026630e43498c8f13022c04548868b120e1f8c48f8401229611c4606846b096a45947989123116e0b3c5788cc51e9d452e7f884111d121a6c3468ef30d2204cc61c869322963cc416791652142085434e8401080e3f842028403140e08447f88ad1191e260458081f31522241c3f1868b123e0c6418f91630d1240346e48fb3189e2e8c45b8cc5203e2bc415d906f22ed2e8e10a869d1aa2329425a834518da10f461483cf17453ece77990a1042a1a74744869b0d2210042038fe1201a14b4346813318721a4c8a58f31059e459423e84750806281c1088ff1191e26045808a910d16241c3f1891f1836181c7d9915f21f22bc422a8f4f198a22dc1a28c6d087a0f3c2158ea2998b1a4c80b894910121a3471f8e45110e33128a5c69108f604cc72c8ef31d121a6c85082150d3a10042038fe1140e08447f88ad113ae323c4c089071c7e221c6f487e30d163914664880919a221e444788ad190a245c73a891f1ace3b7473d868d182233944898d391db23bbc7cc8c39129235c476a906119be1a4c80b8b011ca607cc5488f8705260ab415a8ca515e222dc5aa890f1df63bd478f90911396280477f914b0632458c344900d1b9236940c48f431e122cac5f390fb1a0e4336895901ea2973bcc744869b191e26043468691026630e44a4891f120e1f8c71f88870d1639144048c111f0e329445b8b55121e3bec77a8f1f056a2bc47f8910b2142085434e8401080e3f8450382111aa237a46648cd110f2223c4568ce5122634e46b88ed50d26405c64289171ace3b647778b011522275c8868dcd18362cac69283cf07a60e9c8a590cd1e9e3d546cd84ef21f542867f88e890d363bcc34881f30d16428434e828322863acc8638e769b7b36f420c50a19d121a6c3468ef30d2204cc61c86930d163fc48508607221a458c5e6868921ca34ac69f82cd1baa42040f990c7140e3554386915b191e260448f89071c7e221c6f487e31c8a33244048cd110f2223c4568c85122e359c6088ce5122634e476c8eef129235c476a906116022a444eb8ff5082e3c247108253080202c405d9043224618cc5788f4f1aae06146d2826d189a35bc6488c0b18a63bfc6708a01121e3ba4848504388d638bc2268c329a574204386869b03e63e1c15691bf1b3a3d0c7fa906ea1cb3bcc744869b2142183c7f8868d0d2204cc61c8693202e25244048c8f13022c045488e3f0d16391448388870fc6247c8728d451a863e1c15a91bf194a2bc46ce8fe1116e3d3c7178d9aa18f0a0c86282ad228542867f88e890d363bcc34881f30d1642848638a07050643148a18e771d65431e8508e890d363fc434581f3218e34ac840869b1d4e10448b1913120861a22863cef31d121a6c8af8af10d1a1a440998c390d26456c7f88ad11012323c4c08b011ca607cc548868b120e1f8c48f90c7203e055c1668d431ac23ff469f8b491f0e30346528d2f225222dc6268b651fd202ec77550c79de63a2434d868d0d2204cc61c869322b63fc480b8949191e260448f89071c7e221c3f1868b1c8a20245488d57218e22dc662ccff198a2a02863c6032261355e7798e890d361a34348813318721a4c8ad8ff1191e) (q (ReplayFast.packedGroup 6 0x3b8c85b846319f6464c2328c6d212e42bc840868b1efa3a1c249917f0d1219ec806912f0d3637247209088a32719e4351813308c642dc7c38693232634547b58da31bba3544735869d1a7e42048b8827904fe1a2433d90f321ce46747578c4d023a034c098806b1f96094c6e4900ca327439c85b846317f63cbc64a8bf917d62fb434986790d4604cc2328f871eda46747578ee30d1e464c3458f27214a4474344869b236609bc8b18f79189a3dc408e8d5f21020a0c20b869d1a7a1c347bf8f77226200745b6cb6d21bd41ce09c8f709dc719e47c390b717f631845f48bed1dc641cc34e8d8b0d4604cc8a182cf0d123abc8ce8f6d21022dfc3728c4d0cf61c3408e80d3026201ac7e582531b92189a68ac6930cf21a8c0998463216e11947c38d1520421a3c88f90e71eda46743868c6d192e425c69f8eab1efa32e483c8b7f059e05b48c1913f0d12313434e90f3023a40e47c150e78cf21a8c85b91b4a23f19e435190b7236a19e4351813308c642dc22e8f871d5e379463690af0cfa1c3479e8ccd223e3a9a810cf87216e118c33c8d150d4611742329021236a19e4351813321ce33347c38eaf1bca11747308d230d221a2c70a8c17225d40863518693232604cc8da8417082246747578de520c6333434586911cc238546918c171c8d418e34981330d160c641908dbb0d121a6c6aa9063189a04740988f8300e240e268ac6930d4604cc67d81571a2a0b348b2868f21ce408472480ff233a3e045af90389f833df421e90c3227e1a7283dd07b1f8240ba838d071205d3b1683d8ec49acb41ec6b24e0f9c1e365481750c9a19240ba7dfd02f20f63efa8c2d07b2309407680e902e9dc7383c7714b4b9c1e2d2a6b4ce0f1ad13d1683d8f44a21344248175171a2e240ba7dccfb9205d2f5e5eb902ea16b42d48174deb9bd640ba84ad095205d373e83d8dcea34b41ec8d25023a04640ba6aece0f1ab934067078d0099f733ec8174db599f640ba6cdd02f20f6366a75dd07b1d7640ba641d02f20f6320a859d0b3205d3af6817907b1d793046817907b182131c67078c709813383c6044ca3994640ba67fd02f20f633fa660ccc1205d40a683d902898a741ec6294ec3a0f63b0a668d07b19a1445688a902e9b1f363c8174f499e9240ba665cccb205d3206640902e9ecf383c7b351199c1e4462890d121205d449e893902e97632ec481750bb9c1e42ea878d0f1205d377e7078ddea14f383c8535059a0b240ba81cd039205d41e683c902ea037406c81750059c1e4012804ce0f2011404e809902ea00741ec8014d77a0f635da783ce0f1e0d3296652902e9773383c5dc4e879d0e40ba741ce83205d395e72b902e9a9335248174da39c1e368a6cccd99205d3fc619b902e9f9f0ccc8174e5d867240ba8dec335205d30e62cd902e9ed7383c7b54d339a6640ba7acce0f1eb13a5e2c9902ea27f0d148174d0f8b2e40ba59ac599205d33e619e902ea0ff0cec8174ca1994240ba8cac3d3205d36861e7902e9fb71bdc8174fb1895a40ba610c3d7205d387e1d5902e9b630f548174c25896a40ba6f1c383205d3c3e1c4902e9e230e2c8174df586fe40ba6f0c39f205d382e1c2902e9e530e3c8174cd3874240ba6d7c391205d3ede1c3902ea3571bf48174ddd9c1e3772797ce0f1e5d3cb67078f2ca1b33bfc86c513b9b92094a8bec68b064245f2753cf1d1a6a3982885d17d0d15434e8178d510b32434a839d02f1c1e12d48394d31a05e32541a28f409a8f383c8538f2f171f2e3c3494bc1a05e2fa45f68d511a662f02873d18d1e79338e5aa8ce3116e439c6b94c039c1e373460190bb17ea3cba69acf8b1f0e37943218eaea31b40bc8c686909fdf1a941668f30a1ff2fc45f98d6aa0f7383c404502f9c1e1a327a8cf511b3946466379190a1733f847ee4e0f8d4a08647074ef987d63be274ace95082d383e3528e0f0d4642e48174e0fa05e02d43528e0f20f61a446be868aa0f741ec84090ff1b92403287fc24b1f161a94707907b210243fc33c8fef1ec636743338d34a0f741ec6a34ef997a2105a6a3c6a51a8e1a5433c8e0f1df21a4274acbd11819383e05a8e0ea17302d47075159a2b2422a707c2191c1d3aae80686291b9219ec1254e0f9c1e1a2c6478de71d5635146f99097027242e474a8d130d353aae8408eab0d3634c48854eab9d564032698d07b191e42046f386910d1634c46ea813d201a3a9c6e48eab227646ac7db86890d361a746d7841700a61a3c669809f1e5201b4705510b8d1634fc6c990b8a2b3317c7244d7d9afa1a8a85ccc8f1bce42e433d8e0f0d223e1c8df91592216449434e8de11b3a37d47888f0f1bc61a3c6128df300b604f479483b11b62387a6fad0b90cf637d40f58e0f0d223e1c8df9159224a1a7429c8db918421a226f0c67b0c4618a48408de11b721a228acc67b1cfa46ac3114df59c1e42e414a8f870d2246fc6fa83ef07e61a3c344908b22b23ec26fac691052a37d47ed869d217230346d08f2900a61a2418c919508f6106a6d0cc0d22161a4414a8f8707ae32946d0868f1f621a2418c8dbc9fb742e433d8f87224a46fc34850b9852a3e1c6478de7217233347598fdb1f6e07cc34e907f194a1a3c67c86930d2246fc59a8d0f1f622dcc840900c9a1f1a241f9831908213ec60288fb099f33e1c83f8f490d21) (ReplayFast.packedGroup 6 0x11d423e847b080604cc6d98dbb1cb204c46aa8b8f1e3a365c6a380ff1a0e351474e820721bd351e23d8f1d1b4611d423e912b201a14b46a38c81178e378c75a8dd51e8d365e34591750d123e3c5c78da31b7632cc0998db3231a365c806852d2036347c88b8f791a62351e6a38f0719e630148974b8f9f622e3a8bac3f322e9456635280d5026201c403590df1c02081c84091591a7e40347e5913a99371a3c1f786931f6239c43484d4d8d36353464d4fa19f4233b27b1c6031b85437684890dd1e963f1c59589bd1376312c27b8c4e99673e2c65986a322aa19e47b14daba16e11ca659ccb3082610446d58dff186a30c48224dff9b5642040f9869b1bfe1a54849868f1cd21a24659841107ee3ab42098e89236a34947c58f170d3a015c7b890730d263ec472590c11f0e3fe434850739bce04e46cf4dab83e61a6c6ff869521261a3c7348689196610441fb8e89236a34946d586931bce39f480690670d4a3f6434e8d9f00ae41ca6d5cfb10d4a392c6d584490d21424e0f9869b22fe1a2a725c1f3236a3e2c6598e4f0d22392c34790c308261044756869d1cfa3c5a725cc2507de392c849519193be46426dcc3f31b7135c645b868f1ae23b6c4a38efb202e3bc44884f959f2a3e647e989cc985b43b463d4df19ade41ea6b6cd331f8e2cac6258c47189d37fe6ff91b496e31a4c1688b711ad943de71f8690a0b73244781905b1b5939c622490b708e533b66768e7121ed395e34e8e571e2637c46164cf597b2038c7a04c5183463142607ca83044e2a02879c3170825338e7c7868899f333e434e4d639ac6338a5e7ce67233143de76890f69c9711ec20d50d19e0640a287bd0f7198d2f8e5f190d097bf38f468c8c291e262f7c7aa4c6d845e43c28ccc9f720aa3b4454a8cc7197a330c7c68fa91ac24662846cc6920892e2e5c28b8a97b346cc7248f3ea0eb41d43144ddd923e3bea85bd0b708c637745ec908d0d4618b42328f870d4a31b46a290811c96105c5e786289c971a946368e4b1f81423685b91b508c62f64345908d227e1a748798c0f216e377467a84651f0e1a948a18c6d210209fc13c8d930c4218a46e4907f222e18b4818507fa0fe1a2489f869d192a2e1c62680d308223e7c841869b030200f45bb8b6ca11b303c85b846308ca1a947978e6b210232e2879cc0f216e118c23290f31e5e1a947359081197143ce5ec913f0d3a42dc2318ddd19ea04cc60784651f0e450c87981e91d5e18b484090310c5143ce3528bd9227e1a747c390b708c6377467a914318da364c13c827f20fe1a2464a813321e61a6c8bf868aa1e71a7487981f3038e06041638b7704da42325bbc69d04162dda607d0b708c63e1c6078f6b1b46354481e869c981f42dc2318bd9181e3cbc89f869d1f0e430a607cbd91bba118c85b8cf50266117460786a517f61a448c68e6b021a3cf4666868b1c2a3a9a5eccddd08c642dc22e8f870d1e2f6434e8da31d361a2c8c686a5177239ac5fd8c0f2166420413d8e0b02660c7c8da8f5b1d5e46746f28691221e38547538e3b199a404c8318f3c9eb742dc2318bd90d3a368c5dc868f1bba1a94735845d0c5a3d6a705c68f17b21a745dc90b71bba1a942318da308ba1a8c31686a31cd63d6e859868b062a0c7c6078bfb0d2231fc6748e151a66190c7ad8e0b1cc234645e2860921592ee685b8ddd17b21a7474d86a50d1e118c6d1845d08ca3cbc8de8e5d1772323c09386a30d2218b43178c7f1bbe408c3498bbb1f0637040768dd5059a3a4431b90330c2e3f525ddd0b708c61a9474d8ddd17b21a743458bb9191e1a8c317869118fe377c3498da3199a2eec0ab86431826347a5dccbd90d3a11945dc85fd18463c243484bb997b21a7485b84631e5e39748de8da31bba11945dc8f1d1786301c7ea8b9d17b6105a603c52d0c412ee685b846317b21a746ee868b08ba11943108fd50a5a105c2088bdb06e22ee47534bbb8d463c747b18bbb1a46301c6ef915118953a6e85b84631bba33d25ecc68f1f0e430a5e2cbc517b21aa2819cbc50d22132c71e86a920663a6c5cd8f510ced37766ee867d0d2937763528f871bba1a3c85b84632326430c34e8da308ca41c4345831f0e1a105c34890131ba240b26eecf871bba44fc34e91431bba44fc34e911319f6118c72a8d530d2139566ee870d227e1a74141908122263e1c6c58ff119f6464c33c86a30266118c85b845d08ca37d472a8f611a6a2ffc59682f30cda37d485b8f1d1e4e2e5c8558be120192cb67c38f3916592ffe7c38de51e722cb678e8f270c4e1a6c5cb8b2c9a6b3e1c7c58bf91a6a3abc74182f317fe19b272ac4911ef937768c986790d4604cc23190b708ca3cbc6ee8e6b210239546008491021a3df272ace551bca3e1c85b84630cf21a8c0998f2f17f6464c6ee8d511a7e3d9c6798ca3225d39567c390b70cf21a8c09991b51d5d3d9e35182f3236a3aba67dc6790d4604cc7c390b708c633ec34791b51d5e464c861869d1b4636bc24a8f671caa1a2a7b3c6790d4633ec34781331f0e42dc23191b508ca104420b919321861a746d1849d093636bc7db8df51e223db48c68be90c6644847b38c95176e447434d8f791ee24204740869099f719e43518463216e3e1c67d90e7236a3b8c8618c6d0d3a425c6d1810d223d439e87386790d4604cc7c38eaf1bca)))) (q (q (ReplayFast.packedGroup 6 0x30848478d550d12429418c856b1b9a2cdc6908e471b013556661867b0d36309434786a51aaa3ec43498f31059e3bcc7d481f31f1e46746268c5f22493fde7b590d30d1d454e8a98ff70d49454e7d891650d253fde3458c210d363fdc35185751e3a459434991530c5e35a43484ff799863ea47798f390d2237943458c211fee3ec42248dab235a0d7c63884c30ad63c9c2078f5c9fef3fdc3494ef9a31a2602661d18d0d2930ae3498949202e30aa712c5ad198144d64e5909114023bfc733913513fa3bf45688e53179d3bbe7d88e831b4544b689686a49db33b647774ea999b63b4c48b8d671dbe24844898e3f1d9621e47544f459f5a334463c8d6f1c463d128d1cfb123452e3e2358b8f08e53dd661283ef08e546ae8d58f7498e330841b48c709d2b39f474a8d9c9f531a2c7d4868f0d4a389415782b3052e330c33c8ef91a4a376c34d84111b7245846714ef9a18a1a7418c86891a4a376c34d91631df145767c3846b1e4a39648ae4ef99faa1a6c7c391610c0e11ac20b8ef91d4242c47d28f431b9241ba661c6a51f521a3c8c686951c4a0a5c749829505660abc7c38c8f110e330c45b8e07199a32846dc86890cf21f8c617841108d637dc7928d4d1df2247c34989490d3a281c87e9155202e2a4432b86910ae2347c1b98e451c7e366c6bc4c2f8cf2458473e8f8f185e188a712c6a5231a1a546478fa90d1e430c34e8e250d3615e419085311d5a104c78b870d1685389671291750d1138967d488b70d1e463434a88871c4a159c2b88cc11f5a334466d8ed319aa15d454886470c961f8c35290c3140e1a745808cc315a21a4448f8e451c7e3c0c608887918a646145aa88ad1d96246448a8d671a723b7476c8d711cf63bbc76a8f9520c2337c729911b120e3d244878693217a3bec75e8f1f139642447338a0113fa3bfc77e8b8d13ee41547688a95198e32f48db8ee518f63afc7c68ca122920b348b280ff22c22e828dbc6911f7a46dc226835f179246b42354b8d8d2227c44f78feb1f8e140c68e8e15179233ac6e6511b9cba1a52712ce251792446c5c68690a2373ea434790c30d3a1924322862d1faa33f46ce4e259f521a3c8c690c30d3a389432486452236381c6668fd50c5a33f46ce4e258d222e3631b86790cad446e7d4868f1e4e458c18a831f1bb61a946aa81f321861a743248e5d0c5a446c634826d058e2e343488e251a8231fc6828dc91d92062469990b92102100480e511b8c8a192488d862d1e4e0c7c78e8fa90d1e1a94861869d0d2231fc682836119d234cc6ef90090d26341c73791bd08be105c7ea8bd11e1146f6348831508e246f47ea4e6f88aa396423b8da32256304a899c68f1c9231348998f709b333dac6d18d510d3a0a0c6a250259bea3c448128d989f533ea4324862d1f0e30941f78c9720ea3f027d4cfa9231a1a527d4ce5d1949330e8c689809f433e8465e8cc31f5219ec7378a9118593c160f68f049ab3356434a4d0f9a1e42ea6dbcdb70d1d3f6e3478f7d1fb63dea5ecc68f1c921a6c6428bd9189a012c6fe81871702037c5904b7d96fa397a642c68f04f632126bccfd51b72324c48b8c551f5a33444438cdb11563b2c4898edf1af23bbc5688beb17de2fcc69990091f8e3ef47c68e5322c236d430386170c3232f4208841715220c5418f901b1f863cb47818ec31972373c5808ef51db63afc78f8c7518f6272c848906114023bfc7728ee71aca2c9c5e985ff22ee14648cd4e079bce1a52640cc811c0d377e5f58bef1f62377a6dac67917de2fcc6998beb0a6634842ba85c49973221c7a24db3852e1a8a6d8cd251b623cd26d5c4491b56449a604cbf918112cd66a88b351966094a88bd0b7120d39763488e5d1a4a445c34786a51b6632e46128db51935397688b868f1cba1a946d98c97197204cc612918d1bda379c6c482f705f61a4c738904b1af607cc34d8d8b17ba1a726bdceaf0cf218a265cc6a51b6642dc35291170d1e1a441f78cb3184a325c65c900d1af6105c7f8913f1b921014345847308f611f423a8bc71a4a30846884bc78d3a325c1f78f1d1c1e37546c54e0f984a44bc5f18c051c1e16a45e38d1d17ea3daa5eec5312019326e88b8c9a9cbb397433c86a29cbb42dc88b868f184a0fbc2398dd3082e11f43485117a22e1a92754c88f1159445e3489117216e3aa288bd1170d2146f67468d331e5e46f472e8c811c7a2f746fc4bd18c1238f288bd1170c6e2f441f98689216e39f433c865720321a6c8af8f8ea22f1a2c0998db319663abc6f2911717a20fcc344845b07d60fbc5c78f851bce3494860841306420c5434d8f8f1bf246b426184cb099a0da41af86931a663de47978fbb19024204296900ca183349420784050806101c6e6836121821a747f08f1a9f0b04cc7578de5233a0fdc6668e611bf20d841b2840f0806101c860869d1fc23e1478d90fd201a45646e48b6904993c6e6928f1b180640342968c809f0b3e14692816d1e362e446014f85a1821a746668133231a3e1408c90fd201a37241268b4516d2428a5e8c691026636cc3458dbb216e2e3c2398e59026245d43448d130d363e3c2089163063e105c5e88b99196639c420184071fc2365c6928c211b423acc8068dc90a5a414c84e824d190238c47ac82071752437c71a91889b2f2f4434591750d123e3c2038fe10d26) (q (ReplayFast.packedGroup 6 0x42445008eff139633547608f9519be1f8c3448e5d19662a447298c5f15a2117c1fa91611d5e37945b491b7166635247e587f3030a438c82f8d651d8a3b9c7e48e67165e27f44f78efd233146de4a4918b1bd243d44558ecb123240944898edf207e35bc7d18879111e229c5aa890f1dc238748308a011dfe33547608f9519be1f8c54887f11c461a4448f8e45205243c463091b6977b2ef4757907522c2119a5decda31292405c443918b1bd243d44558ecb1232244c76f903f22ea35bc7d18879111e229c5aa890f1dc2387483087e31bba3bd478f909114023bfc4e58cd51d823e5466f89d718be37945b48bbd08e20fd46a487f11c461a4448f91ad1c8a40a4878835f22bd35267878d4918c243725dec949202e221c6f490f511563b2c48c89131dbe40fc72c8bbd1f06352448f905f18c23ef48d24b8b8d121a6c7c790ff116e35645ea8d171be21f8c3458e63059a405c6b090251aa208541088207048608fc1228249140e417c5c58a91190a32548b28b011bfa42041408e4915a235bc79690a71f02436481c8e0307ea18cc71750d9910e3324754918b10f2336c4558ecb122632446e78ed91972455c8308c531ae6275c34d894916723bd4624891f1e3e412477c909121b2399c6378a011d7e27f477f8c2c97172e1c5c582fc970f2e1c86d4f978d120b346cf869d21fe35645ea8d171be21f8c34580e91f2e090c11f824522ca3a7c7268b8705f945960718df1059a392468391651f0e395c5ec82fd0cf237947d44f979ab2247c7cb8f911c7e1a427cbce450d213e461668d9f140e275c5ea869b1a2e3e444a49025202e1a7487f88b71926245c4438de911563b2c4898edf207e27344f38c1116aa243c7708e1d1392278c5008eff199221e44478e751d823e5c66f8b491a0e038c75b8d4315a22c046b08a9118563c7c4e291a516fa277c5ac89f113de27f475f8c7b21da31bc77c8dad21d23ff40d781c51e0943fe72e868b0d2245042258e59194a3e1c61283ef1ce243fc89f86031ec6440c21e8e6522560c7c861917f183618cc6148417201a37247978b3519e630ca797cf551eb23cbc5d58bbf17bd43c66648879111e229c5aa890f1df63bd478f90f1189243a48018ef9215144d633c903a9afb35f489a515da2ba330a8dbd1b7198546368c68e0696fb35f45be4fa19afa3e825e7cd7d179d35668c68d589cbb397466151999afa466277ccef920f541368268cc29d8b3be476250c9a192330a7dfcef91f7d469677c91a49b373be46cd4ebb9df23aea641cef9190542f677c90bc99ff3be467f4be79afa2f9a814cef920513c7e77c8f1e9e9f35f47a74d2d9a5a330a80fcd7d203d44ae8958cc2a24346348904e9f9d3e330a5e4cbc91985400e77c90029aef3be46bb4ee79df23b9a731d18d1cc535560a98cc29be3055c6614e0f8236330a5f1c119198531160b88cc29a2f02ec6614bd58162330a64fcc9f198532866508cc2a10f05546614fc182da330a625c16b198540160b48cc29e7b463479e4f35a31a3cd2799d18d1e65436677c89c913c627144ef89fd1cea3e4c7cb88871d523c0481f8ef720c23d2c7738a0118de4362868cef9199233047de90d098db31b45414c05980a40146254c97a25a3132647cf871b6632926e9d05f19913b0e34989471d860bcc7984ec3a31a3be46be90250d1e221c82c8fad19b61f8c82f8f031d86223c4568e05122622dc754903f1cea3b4c48b8ec11f2a3cf479990c3140e2c0484080ff113a32e46e791751dea455c8748f1f20c2359466f8ee7226a27c4179869d1a4a34fc6a890a70a2640327d4cfa91ba5372e7d48dca9e6f3ea479b4c81853e1a8a668c2a10d4539ee13786a29eaf09b43514e399c72330a5d8c2950d45395e14986a2a1bb3ef486e4de19bc2395a899d1330d493216642868e9b573ec46d54e719ce23a125d6cbad17613afe75f8d7d1ead3b7677c8edd1cf53b0677c8ec11cf535d677c8d751cf53e4e77c8f931cf533266648cd09f473e8c6684fad9f5a334276ccef91db140fe77c903ea2af3be48ab4e1d9df238728b1d1630d153d8e3478c25227e3d8a879c40521e530fe1f590451fc2189c7468c3f190145fe61290b71b3a45fc1f78c8f0d263a143484c8f998641d435186a51f0e323c0f98f6d04de3ce46f28c970c4e330c7c386a5192e0fbc6128fc1210e42dc20b91411cb2125c8958bd5080e1a425eac3ef082e2f546278d17188a46c63458e65062a0c7c85b914107de105c34891b108f62f8c3548da11c1e3c728bfc69b22fe1a2a8afcc611f7943fe5f690fea34f1a2c1af91a6a28330941f78470a0eb1a4483a868f1f0e430c34e862d22c245048af51179df222dc34786a5222e3e1c8b290171be2392271bcef91c6d41d61f78679184a18b47c38c9720ea3f0281dcfa9207535f65778fa915e133d66a882151e253f7633d8fdca04b330c72e89069733105c2088bb717324092642cc85236633d265dc3f707e60fbc65d5153a22a454a7c8c0df1f21454e8a9868b1afa1a428a9d1530d36355466186a51f523bcc79c8de51bce1a443458c211e3a3c9c62d836506d23c2c6878fcf173e3fda687cc211a1e4462785c31f0cf61a44785908f0cee19d42d18cea9bcf19ec3458c210ad6158c6a28d511ed6379c6098d1c9bcf330c66682491bcd355634891530d16) (ReplayFast.packedGroup 6 0x39d4349894917ae3b04348891f110e3eb47228d671bd2304443c8f03207e22ac5aa888f18a63e547658915185642f469c8f1f1c3a418466f8d7d1f8e2cac8804f2599fa40ec6d98f871f2632847c5868f05c20b9c7928c0d22ba1a4c8948e630d22037c6de832106323e5a67ecf9321023e2c34782830d3a14cc33d86250cd219ac67e8c1c9f2740ec7c5868f0506281c34e88b718c22c047a78691123e36cc7c38f4912922ec43498bd71f5a3a4c4438ea9207e405c71f8de911563b2c4898d391c3a418443c888f18563c7c73a8f931f2a337c4e591bf1c8a2f2c87e8a9122f642f462987e31e0540ee7c3867920761a427c5cf87194a36cc7c586791f513e2e31b869097d735bc77c4dcb8d2246fc87e4f3798a642f2630cc610ae23e1c79b870f1b9531866308b011d2639d41708b8305ce3e1c8408db317d63e2c2b7856b17ee2fd4652868f116e0a0c890869d140e306c82b90f71926245c4438de911563b2c4898edf1dba345c3f18691123e374c8d18e45237e34e443c86931292361c76c888f1c3a3e5461590611e3e337c84889cb14023bfc59e8f131a0e4606634918117cd3c4e4a4869d152234c47898dc9213a094c6258b39205637ec67f8f4e967b2e0c82b8b0105c20b9c84080ff1679345e6d98f871a2e3d243484d1797062fac2b78db31f0e329434782831f1615ac5488d1722ea03fc5f18e0f21021a7460d905715a2281c45b8c6116020b841738e9317d2361c3f1900d1d2a372484e8fc104a62f5459c8f8116d62dd481587cd189208a46d690d8967b25245488e93201a3a546e48fc104a62ce48158dfb1f7e3d3a68bcdb11a2e0fcc18c8c0d1b7a1a4268bce931b663e1c65288b717061a3c84082830d3a306c82b8c93122e39d487b869b2242221c6f488ab1d96244c76f8edd0fc6374c43c888f114e2d544878ee11db23e545808f3d19423d3c79a8d17167a281c4eb8c610d123c34349894919ee355470e8e1b0d22247c83089c91c8a337c4f18cff14022a045418c0f1dfe08bc8784f0d9b663e1c7a4869097d736cc7c38beb0d263d243484beb9b663e1c5f591a30d212fae6d98f87194a1a3c5f482e105061a7487b8a07160242045f58f0c97d336cc7c391bf0d212fae5f68f8717d62fa46658c691b6632943478bc1188e22dc7498d6d13ae405c6498917110e37a44558ecb12263b7c4a4903f0d363fa44e689e713fe3bfc6c38e751dba3e5466f8fdd0fc6374c43c888f114e2d544878ee11c3a27245f38f1f123e30aa786ce931b663e1c652868f202e22dc64989171cea221c5c182e117820a0c34e8c4721ee37a44558ecb12263b7c76e8949207e3e5478684ef0d122fb45f58be91996275c34d8a072242318458082e7210239246838c5f1ade1a4448f8fa31c8a34e443c8e1d111e41846158cdf1e3e42445008eff16f237c48438d551e9e36747ee8a9119663f047a08cf7009e386c7a58a811506303c11787e321e13f067e08eaa96f33a4c6d98f87194a22dc347901717060b845e082830d3a311c87b8e49123e3c342778d6f0d22391462f8d871a0e2fb45f58be919962b445038c61160242047ee8c93122e221c6f488ab1d96244c76f8949207e34e470e90611f4621e44478c2b1e3e42445008eff139639d476e8f9519be2a443f18ef91cce2de44fe8efc9fbb14cc7ee4b79967240ac5a790d916f22f3a60dcf87183630648228e2e9b1f392462f82830d3a43f46c78949202e221c724918b1bd243d466a82830d3a43fc45b88ab1d962464760902512263b7c81f8f951a7e0b345808f4f0502341c59f8cb315220b4479e8db1027a1a4448f87e30fe2391469c8fad1e06387465c8c5320c23bd485e8f1f1396389478a917d150216ac5414d8f9292405c4438e49231637a487a8cd505061a7487f88b711563b2c48c8ec1204a244c76f903f1f2a281c69f82cd16023d3c72e82811a0e2cfc6598a9105a2317c13d90810d22247c3f18e451a72332470e887920c2223c6158f1f139638946c783211fb243248d98f2b1a6233047818c53217a3a5c78a8e4321a22a0c226835f0cba19847304e978d3a0fd42728f131d2e45f470f8d6a9c4b0a0c5039017110e39248c58de921ea1a7487f88b711563b2c48c902512263b7c81f8d391c3a41848488a011dfe33547608f9519be391454882811a0e275c7128d9b19fe44845408a83205608bc09190f107e6309c7dc8d3d1d6138964eb869b21fe22dc443918b1bd222ac7659025122634e470e90f519aa24647608edf207e3e545488c5f18c238946b78c851bd63aec86e4c85990a06140138f229c4b37a487a88ab1d96246481289131dbe40fc69c8e1d20c242445008eff139633547608f9519be2a4477c8e671e2a27f481a8a81150638948014b3f967e3114141869d210232cc84e900c967f317c166908b204a2a44083810917c6383c5808f4f05a20a0c34e90ff116e462c50390811292405c4438cb31cba40348ba8dc91fb242746b782530d36275c6928fc1167e3e8c43c888f114e2d544878ddd1dea3c7c5de91b70822105c69e91631d5e41d489a8690a2c71a6c8b1868916d23e0c0918b531f9606147b44f838d36458c3448f831efe32ac594801d16ae352a8dbc949202e462c6f490f511563b2c48c902512263b7c81f8d6f1f4621e444788a716aa243c7708e1d20c2))) (q (q (ReplayFast.packedGroup 6 0x33447618c489e3b3e1c6d98466999b12ac1f78e710d213cf679e8ccd042a3c7489791211a4536c679c8de51f6234fc3478db11baa3cf46668f351a8a36646a8900b1f6e429c79f8fb51b7644bc6048466a35746ac7b04dd5a382423c6ea8db31aa2429c7d88fb520da3daa6f9cf871b663d2267ccd452186354467c4dd59baa37ca67cccf9214d34fe3488e5d120e34fc82c8fad1d9a36ac1f788b71da6245c73a83f50d1e0a0482b88ab1d96244c76f8edd1c7e21e481d8e7d21020a0c34e8887111e229c5aa890f1dc23b647ca8fb120ba422c5488a07098611247228cb3123e18a4313852d16023d3c82985351b4636bc7db9013222237e461c865d1aba1f8c5418c82a0a734948ca9053229e10142018b4aa29f453c7af503b9cba34fc7d890810d2236ac1f7868f05061a7481d8bed17e231747778d2518423a3c833869b2262385a747c3f51d1e1a4281dce5d1a7e1a446d583ef0d1e0a0c34e83f51f62417481d9081230a2a4461090d30a66377c87786271d1a40a488451859cba1a4469f8f490fc636ac7d8905d07ea361c5c48e451ac232cc483903b123e41647d686911d9a0fbc45b8ed3122e359c1fa868f0502415c4558ecb122634e476c8e3f10f23c0c8c288a716aa243c77d915720c20a0c503869d20ea2b448408b01110e3af478f90911396280477f8e031d7e31ec73e90670c521a6c32f916920d639248cb8d6f1aed380e1f788b71d9a0fd4347905711563b2c4898d391c7e21e48c288a716aa243c77d91571d7a3c7c4e58ed3122e39d46b38edd1db23e548308cdf15a232f47018c8322f6251c595908d222d40a6309860b189d380e7019057205232f2884d0a722123c7269fce5d1a7e42045d3868f1ec632948a083ef184a1a746e186e51f9e42bc8068417219e1a4423e91b0974f241c73a86931a7e221c4a4903b21020a0c80b869d140e43fc45b8c93122e3b04348891f1c7e39146b38de9207e22ac7ca8ecb122634e470e906119be2e9c6c7903516021f8c7a78cc910f2223c6158f1f2122272c5008eff20a241145488e5320ce1a6c4eb8be71fd227c44f78feb16563d2c281910d15022a0c2d88ea2a08b2c0463486911ca6100c8338be71656411420b50518506281c4a489070d26405c34e90ff116e324c48b891f1ace40fc44386911c7e37a44558ecb122634e470e90611c8a40ec5d38d8f210234fc81a8cb30fc6332443c888f18563c7c8488a011dfe272c8288b011cea3b047ca8cdf1ca6185c3868e7d0c0e18646c68d251b4246541288dcd1c9e0c541908f289c9f375420c8e4f1c7a461c5d68e149b9b0dcc8864d8d9a7e1a4c141869d0d22363481d8ba71b1e420465990511b9a0c8418c91390d361a246e48f572289373630c8e7d0e1a185c6ea8dcd08320d7c8849187180a391a794d00117cd40d6299867b0c4a185c30c8c211292241c73a8693202e324c48b8ec1123e359c81f8f950d2238fc6f488ab1d96244c69c8e1d20c2337c7228b010fc644547a78cc90d36275c43c8fe9111e272461589e31e3e28044e28eff13be27f481a8c6f1e6e3c0c3f987f118aa3ca46f18ea321352e9e3488e451c7e247c34982830d3a43fc45b9017120e34fc443894921022c047a787e3199208441038879111e30ac78f8ba70a6619ec3128e7d1f3a319c60e4f9d8d3a14cc33d86250c3244544eb869b140e241c6498917123e359c81f86911c7e37a44558ecb122634e470e90612122280477f87e31cea3b047ca8cdf1c8a0c5418f831921e22d7482489c513be3e748008361219630725d3c283140e25244838693202e1a7487f88b71926245c48f8d67207e221c3488e3f1bd222ac76589131a7238748308e450fc6332443c888f18563c7c8488a011dfe34fc103821116023d3c6a88e751d823e5466f908115222e9c8be8f930d36275c6cd8cff15022a0c11e8e330b6216bc878917107e60c646c084ef19ea0c247aa8535174a38f27c9c531201945f671f8d2522fa08fc3f18a8119fd363683a91350d2134fe349903b1a7e1a3c87f8d8d0d3934fe69f86931f2637c4166828301fe1a7472e9075225245842354d3f9f261a4c81d8d8d0d3a43fc34782cd1a7e35646928ddb1b722e2a7c9c6931be20b3481d8f9319a2320469f8d8d0d3a3d8c1408d0716722dc41088c489f273e4c3498df1059a40ec84090b71a7e36346a8869d1ec60a046c28cb304223cec6e38d591cc608fc17e8b851c92341c5a38ca7169e2ce46988c491e5a318c787903919ba2e2c1f98ff317f22e3a6e3c6931be2420462280ff0c4e2ce42998dc69f271a4c6f882cd20763e4c5d78d3f1b1a36fc11f8d589b7f1a4c34e8f631be20b345d780ff167236fa85bccb31d5d3e4e6408cd10d2637c41668f93216e3f143498df1059a42043478f6307de3dd434e91731fb53e4e3498df1059a420473e8f930d1e3d8c61291410d3a3df48b9d12901e645ca7c9c6931be20b3481d82811a7e341c59c8b710422312279bc691123e38fc79b503ba07636cc7c38f9319422ec47c5868f05c20b9c6598cfd1e4a0fcc7498dc91fb240545c186931672037c07f8f96970736cc7c38f490d213a4e81d8db31e4a39f48408f870c4a3a4c7a486909d273e4c32f86631d263e2c45b8b830d1e40ec79283f520ae324c48b90f719fa2a44141869d0fc62ec45038c611602) (ReplayFast.packedGroup 6 0x43de6f9869320be252480b88b71926335481289171d82431450387e3110e43dc6ce8de911563b2c4898edf207e3e546088b55121e3b8470e906119be377478f8e272122467a6eed0250fc6221c6088b55121e25246ee8ef49c4f37cc4a49025116e1a4c80b888721ee37a44558ecb12261f8c82f8c1116aa243c7708e1d212237cc34990751e76395c68390f71c4e2c045d89153204a2a448628a070d3a22dc80b8d1313ae1a6c3f18887129234fc348891f1c8a37f47a78fbf181e2d726fec91f0d26395c87b86891a0e37f45f18e0f1ca62c047c38ad1204a22dc80b87e3110e37c4166904d1ac239448948f811ee22c9470d89c513be3f544fe865f0cc63e8468d8c6f18d62faa713c6891be61a4c69f8dfd17c6383c7298f3b160241d45d88ad11a261a6c8a98e27204a2a448628a07116e405c4eb87e3110e25248028c450d22247c5b98e4516ba3d3c65e82cd1ac23afc59c8c7b1c2e31240e2904920b6271479b91909e7737cc34990751a261a6c79d8e7b1eae252480b88b7192633548a99025122e3b0454890c5140e1f8c4438d3f16023fbc7008d45225a3d3c1088c4d20be462c6b78cc9182237a46488ea916aa22ac65c903f121e3b2c77a8f9512263c7c7708e1d20c2424466f8a011dfe247c5ae4f3b9be625243499017116e324c66a9153204a245c76090751a261a6c7138a91218a281c4eb87e3110e34fc79d8691123e391471f8d6716023fbc7008d45199237a481f8f4f042221e44558f951f7e223c7658a81205630ac4898b6921d23c7c69c8ef91c3a399c830909113fa337c5008cef21e1454e69f90c50d3a454c83a8db31f0e372a862d0751a261a6c71381c7042a37cc3498d3f218a3c9c6a28e571a4a0fdc1f98cbb0d12311402b8d3b1eae2e1c6e24d25a0ea344c34d8d3f042a389c0e38d251a8a2f9460650c5842a41d4689869b1c4e37cc3498d3f063243143448f571cf6456c6db4f279a261a6c0e3821520ea389c1258d251a7e3c9c2df85bd1a8a30841f98689168639fa610cc0d1b7a1a42692cd251842092a5f2cdbd0d21344e34883210826344c5f28d3f080e399473e8f871a5939966f989490d26221c1908e65116e445481287e31c8a3324754903f0d1e405c71f8de911563044672891316aa243c7708e1d20c239d464989171d823e5443c888f0826101c8868be51a260fd46c38ad11522247c6158f1f2122272c5008cb31a4a327c8d3910b0ade31547de8f031e6e2c047338f1513fa407c65e8cef059a3afc6cf919718f532ce1908e651a260fcc3448be519663ccc8b5900d1fc23e3a73ed1430d3a39f47f090669f1f1a3c6f986931a7e1a747c78d9f00ae1a6c09c8f7107ee339a5aec9d7204a33fc8788b5d205541d683a91350d2137ce6f98e5d20ea3d243484df39be641647d68d3f204a39d46668e390d22247c3f188871f6239147668e851e92112471f8b891e06454c1fb83ef07ea39ac8e088790d12314c548868f116e223c6b18ea9115a38144878d7512263b8477d8ed922ae3af47ca90611e3e337c85a90a71bbe34047b58fbb223a37d4838869b062a2edc7c78cad16023cc48a190571a0605145038d73128e46ac78084c11dee40047738d7ca16b333444390591f5a409471c8fb10d223a141f788b71d523b3471f8879111e22b470289131c8a1f8c7818c531ac6243c7708ed9123e3bec8ab90610d1e3af478f90911402272c73a8d751f2a337c69f8df322a62a445c4868907ea0fdc85a8f2b0d363e3c6c38b012286281c77f8cad15a2403c82b8c691ae63c0477b8c1f13f63bf45e78ee71df2251c6b78c96983f307c6d0869113e227bc7f58503229e13047518dd8a29f1a442038449229d403e5688a91204a403c6278c6b165627ec77e8be7179e2fae5f58c4c995b39ec6564f2b9b4234946668e390d2234fc7a48e6b1f623a141fa8cb31be60c8479590c9098237648b590f32286307c61f869ca1930fbc34791c11cd61a442248fb11a8a085434e90c9212a3a0c2538f5901da3eea666cccd1aa237cc6598eaf1bca2f2464a8d3f224e0fdc1fa8f711e7210cc8344f399aa234947998d3f192a449c1fb8f7102760fd46f98cb31d5e379479c8fb117921a4461e90690892423c6218f52a24f397489386909e7337cc69f91431e721a726a8cd3f1be635448a18f390d39354672e8df31a7e35146a890a71e62430c34e908f19f23ec46598da31d5e18a471d8de505e639f45cc4cf9a186281c34e8ccd0d1e37cc69f908f116e32548128e7520b23eb47d88da30cf61c345808d451e6233e45488d5104221a2485388871966419c66d8ea91eda467434d8b6f201a3b4c73d8f4f0a26245c4f88edd1e7e2f8c7078db11ee244cc0a280e5231631e46b78f45169a2d444a388791156388c654903f1d963e544898dcf1c6e3f2481590e300762cc46284db187ee449c3484f3f9be632cc7578de5199a1a3c64a8d3f1e7e36c479e50c39be63334861868e992b37cc69f8d45192a37cc666868f1aa245d48538d25231a3ec47ac80571cba32cc8bc8eaf1bca3c448ca8da10d3a1a446d38e71080e38f420284031fc214b46f05175a2ea1a226f9cdf31b663e1c89a86909be73e1c7a486909e733ce46f986909e7317f42ff86911a32104c190869b1e7237948354b6f8d363ce469f8d4504223cc45b78fef05e2)) (q (ReplayFast.packedGroup 4 0x10648a98a91218a281c34e88b71a261f8c4438d3f0d2239146338d191b0e2cac78e8d45042225248128693202e1a4471f8de911563b2c4898c1116aa243c7708e1d123e332443c888f18563c7c84889fb1dfa324c48b8d67207e41845008eff139633547608f951f362b445808fef179e3d3c79b8cff1e0631b45404f1da18a281c34e8df30d263cec1f9831908321a4468c8b2b1292454c81288b7202e221c71f8de911563b2c48987e31c8a30445aa890f1dc2387448f8cc910f2223c6158f1f212227ec77e8c93122e359c81f906114023bfc4e58cd51d823e547cd8c671b0e2b4454890751e3a30345808dbd179e334c6678f369e77454c81288b71be61a4c80b88870fc63cec82f8cc919b622ac76589131292324c66a89171d823aa481f8f9516023e1c72e8d130d364314503869d13ae394c72b8c691fd22734348891f13ce38fc8df8d3919be21e47f08e1d111e272461589e31e3e280477f918117ce0fd47a189f10a1e403272bd0751e76395c7c38e5d1be61a4c6838bb121ee0fac74586909763454c81288b71be61a4c80b88870fc641d45d8905f1992336c4558ecb122625246498cd5122e3b04754903f1f2a2c047c38a91218a281c34e83f50bfe3d0c7178c0d201a143c5eb8bcb1cb2247c4f88f03225634e465c8e371e9d) (ReplayFast.packedGroup 1 0xd161a9469f8f3b0d1e41d434790ff22861a7279dcd3f1e7643fc34e9075042a351283ad075191d3cee79d83191bae37cc79d83f30632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x9002010000000000012102000010000100010002000000001040010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x9002010000000000012102000010000100010002000000001040010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x9002010000000000012102000010000100010002000000001040010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 54, 60, 97, 112, 128, 148, 169, 176, 181, 184, 232, 241, 252, 255] 0x9002010000000000012102000010000100010002000000001040010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
