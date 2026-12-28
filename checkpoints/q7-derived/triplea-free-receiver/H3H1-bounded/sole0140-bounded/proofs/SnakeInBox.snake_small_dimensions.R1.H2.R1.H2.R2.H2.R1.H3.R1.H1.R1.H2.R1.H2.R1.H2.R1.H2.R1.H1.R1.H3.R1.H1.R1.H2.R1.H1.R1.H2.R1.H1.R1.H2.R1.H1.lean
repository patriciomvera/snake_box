import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c619c31823) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x7f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b42682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e46c879)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x400708de1b836050060)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e2384688cd)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15626c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x119882)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2023045c841)) (.fork (leaf 0xde19c31847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b468871)) (.fork (leaf 0x16e27c4c897) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423807) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1c43782f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1161fb)) (.fork (leaf 0x1822844e899) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023e4608b9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1151df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x42004)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb65652c8)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1aa2644a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc3a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0x14621441803) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ee2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a424829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1141b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfa1e43a855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a29442825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11a804)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433829) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e25c43817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc36851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x13224444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708d1)) (leaf 0x1f23045c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc3)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a2644a885) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1c23646b899)) (.fork (leaf 0x101177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1722dc4c897)) (.fork (leaf 0x1722dc598a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1c234464851)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a464869)) (.fork (leaf 0x19a23445885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x20230450841)) (.fork (leaf 0xce18c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a468871)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1c22844e821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5b036)) (.fork (leaf 0x1d62b45588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x10215d) (leaf 0xb7567236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 2 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13a25442815) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43b859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x107145) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1c437867) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213424845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b634c49853)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb45612c0)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434865) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13225c4a819) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e2384688cf)) (.fork (leaf 0x1e21c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19222442809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215424819) (leaf 0x2023e4788e9)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422744a81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x73)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c808)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118a2f)) (.fork (leaf 0xda1a432863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x129822))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23645c879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1422744c895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x101133) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b226444819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13225c0c817)) (.fork (leaf 0x1762d459833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a29451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13a23445885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c474871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c23045089d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1d232462849)) (.fork (leaf 0xd618c2582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ea2d459835) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469895)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc58871)) (.fork (leaf 0x16a2744a885) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x3205404805)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1722d4598a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10c611420))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb3d60234)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644b895) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc34851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19226444885) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1c237c6e8db)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf21d434865)) (.fork (leaf 0x16a2944a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1da3945686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x108177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346588d)) (.fork (leaf 0x1da1f43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ca38c51863)) (.fork (leaf 0x14624c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1c236450899)) (.fork (leaf 0x17e2e45b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3846f8db)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1c628c31823)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e238468851)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xf21c434867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023c458871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19216428849) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1de33c6588f)) (.fork (leaf 0x10a16f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c230450891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19222443885) (leaf 0x106605262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1c2374688cd)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc6c879)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1e43b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x60040)) (.fork (leaf 0x1762ac5182b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c15d) (leaf 0xb8569236)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1822e458841)) (.fork (leaf 0xd219c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23b474871)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ce32463887)) (.fork (leaf 0xf61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21a428849)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb55632c4)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19a32462885)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422644a819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2d459893) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e21c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023fc7c8f7)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1c43682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x107151) (leaf 0x19a31446885)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x7c078)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xbad6e238)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1171bf)) (.fork (leaf 0x1c61ac31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a25449885) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee19c2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1c43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e45c879)) (.fork (leaf 0x1ba2744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1aa32462885)) (.fork (leaf 0xd219424829) (leaf 0x120810))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb0559232)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x202304588a1)) (.fork (leaf 0xde19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b458871)) (.fork (leaf 0x16e2644b887) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x6a0940a805)) (.fork (leaf 0x17e2c45788f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2344648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47b879)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe21b42884d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc58841)) (.fork (leaf 0xca18c22825) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23bc68871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d638c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x130830))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023c4608b1)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1161b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a884)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12223c0880f)) (.fork (leaf 0x1e2304588ad) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e21c43786d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444885) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708d9)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023e47a879)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x64048)) (.fork (leaf 0x1131ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb956b2d4)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc76871)) (.fork (leaf 0x16a2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104177) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0x11621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1822e450899)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e238468891)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xd216424845) (leaf 0xd212414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x108a0f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c230450899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1d239c718a7)) (.fork (leaf 0x13222443885) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1722d452835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45582b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10815d) (leaf 0xb7d68236)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31847) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c236464859)) (.fork (leaf 0xf21d434859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19231c24847)) (.fork (leaf 0x1722d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1e23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc788ef)) (leaf 0x1f23045c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1c43684d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d45c879)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x104151) (leaf 0x15a29446885)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf3)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11c888)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x103133) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0x10117b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x14226410819)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234464891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c474869)) (.fork (leaf 0x15a23445885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x104159) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230458841)) (.fork (leaf 0xee19c31827) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23244c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb21240c809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1fc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x18e23c43883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1a2334648c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232444849)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc748b9)) (.fork (leaf 0x11519b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ea354698c5)) (.fork (leaf 0x108175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c4a893) (leaf 0x134838))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x11b886)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2744a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8c9)) (.fork (leaf 0xf21dc34859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x102145) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2cc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32463847)) (.fork (leaf 0xf61b435863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1722d459895) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xf21d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c43827) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c24829) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1171b1) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e21c437869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13222442809) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc708df)) (leaf 0x1f23045c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d474879)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d452835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x70060)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d2d8)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16a2644a885) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10c177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1201c02803)) (.fork (leaf 0x1622b44682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0x1da1f43682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x12621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x202384608a1)) (.fork (leaf 0x1722dc53897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31442845)) (.fork (leaf 0x1d21c434829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1e43a865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a24446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234458871)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c698cb)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e2304588af) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc36869) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c230450821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718c7)) (.fork (leaf 0x19226444887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c237c688a1)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ca38c32863)) (.fork (leaf 0x1722d44a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x43)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c4b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb85692d0)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822e450841)) (.fork (leaf 0xee1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c476871)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c859)) (.fork (leaf 0x1f21e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c43784f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c23045089f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf21a42c849)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4708c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb5d642c6)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1161f5)) (.fork (leaf 0x1b22644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x420740c815)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0x1e21c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x119802)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1f43886d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023e474879)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c151) (leaf 0x16a2944a885)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13225449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbb56f238)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe06638838198020e066458381982e0e06652838198560e066438381987a0e066368381989a317200dc01b07030da462f401b80360e061a18c4e80370dc400dc01b187d0dc61b5837186e230ba1b5c36b07030d0460c436b86ce0dae1b58c0686cf0cfc1b3c36717d90cfe5f2833f867e2f9a1b2c3651925004e009838186d20e061a1838180360e061b8838186820e061b58381994e0e06654838199260e0600f838199160e060b6838198e20e0662f8381989e0e0661f8381985e0e0660c8381980a0d965fc836596522fea0b6cc9302db318c0b6cb4118c9007e649801f98f2007e5a28c7a8027007c009c3710027006c009c36900270d0c009c34100270d9c009cc8f00273244009cc79002731ec009c16d00273064009cc2f002730fc009cc4f0027317c009cc71002731cc009cc6300273174009cc4d002730f4009cc2b0027305c009c01306cb2fb41b2cc0106cb03845fc401397ca004e0098be682db0dac0b6c36702db30140b6cc0702db2fec0b6cbed02db05b45f3401f86ca007e1b4801f8686007e00d801f86e2007e1a0801f86d6007e1b3801f86c6007e63a801f98ee007e631801f98be007e627801f987e007e616801f985e007e610801f9832007e602801f980e007e5fc801f97de007e00f838197a22f5a1b8c34106e30e0460d4341981e0d061a08c1086cb0da41b2c36518c10da66298369800631521b2c34306cb0d94628434398860d0e1a18c4486cb006c1b2c3651881006e1c2801b8702006e618801b9866006e610801b9836006e607801b803630421b2c36506d30e1461a436586d20d961b28c1e86d30dc41b4c36918190dc61c1837186e22fda1c1c38707070e0c5f143879f5a0e1e7d58bce870b0d941c2c38118390d961b4836586ca302a1b4c37106d30da45fa437187060dc61b88be087073eac1c1cfa917990e061b2838186d630221b2c36906cb0d945f9436986e20da61b48bde86e33ea41b8cfa717950dae1b2836b86ce2fc21b2c36906cb0d945ee43699f4e0da67d28bc886cf0d941b3c36317b50d967d283659f462f1a1b1cfa306c73e845e243619ed60d8657c8f668017002c729435f801639421aec00b1c9d0d6e0058e4c86af392c005caef1c8d0026004800b96e6002a1aac00906ab2dc400540078012001e5b7800a800b0014003cb6b000d0d3e002834f96d2001a1a6c005069b2d9c003434980120d265a6800a80070014001cb3d000d000600080039672000a1a3c001068f2cdc001434580020d1659a8002868700041a1cb3300050d060008341965a000a19fc001067f2c94001433d95f60cf65788b0c86772be419dcaef16150cb6578832d95f62c22193caef064f2be4583432593c2002a191c9df00150c864ee800a863f276c005431d93b2002a188c9d700150c1e4ea800a85f3274c00542ed93a2002a172c9cf00150b8e4db800a85ab26d400542d39362002a167c9ab00150b364d3800a858b269400542bd9342002a15cc99f00150a964cb800a8543002c150c99300110a6e005829b9322002214ac00b052b263c004428180160a064c6800884ff002c13fc98b001109f6005827d9312002213dc939000d09e649b800684ef24d400342759266001a139c931000d09b6497800684d724a4003425d9202001a12dc8fd000d095e47d800684ab23e4003425391ee001a128c8f1000d093e4778006849723ac003424791d2001a120c8e7000d08f647280068467238c003422391be001a110c8dd000d087e003821f91b2001210ec007043b2354002421b800e086e46880048433001c10cc8cf000908364588002840f22bc00142059156000a100c8a9000507fe394800283f71c9c00141f98e4a000a0fbc721000507d635e800a83e31adc00541ed8d2e000a0f5c6930005079e2fc800683c317dc00341dd8bea001a0ecc5f3000d07262f88006838f17bc00341c38bda001a0e0c5eb000d06fe2f480068377179c00341af8bc6000a0bec5c3000505ee2e0800282f316fc00141778b7a000a0bac5bb000505ce2d4800282e3169c001416f8b46000a0b6c5a1000505ae231800882cf1184004416188ba00220afc45b0011057622c800882b3115c004415788aa00220aac4290011054e213800882a31094004414f8846002209cc41f001104c620e80088253106c0044119882e0022089c40f0011043e20580088213102400440fd880a002207dc00901f7100c00540f3801203ce200800a81e30024078c3ff0015039e00480e787fa002a071c00901c70fec00540dd801203761fc800a81b70f5c00240d3879e0012063c3cd000902961d7800481470eb400240a18752001204fc3a7000902761d1800481370e8400240998726001204bc391000902561c6800481270014049c387000d02460028091870a001a047c005011f0e0c003408d800a02361c0800681170d9c000408986c20002043c35f0001021611080008107087c000408182fa002203fc17b001101ee0bc800880bf05dc004405b82ea002202cc1730011015e0b8800880ab05bc004405382da0022028c16b0011012e0ac80008083054c000403d8146001201dc0a1000900e604e8004806f026c002403581320012019c097000900c604980048047023c000401d8116000200dc0550001005e0288000802700ec000400f806a0002006c0330001) (ReplayFast.packedGroup 6 0x1416330832c8a032b94280c7130a031c74280c3070a0327cc19e4335866a2bca1d9c3b907670ecc19344fd8fca20ca27cc53515fd139e57684e795a213963f7883289c7157c57f44e18ab62bfa121caeb04872ba4121c74d0485137e77e84df800a3bfa20cc6ed083110fe21f841489bb0b2417a44db95ca136e0ac84db82d6084a26ccae109b302e426cc19d0049135e4ab832c89ab250426ac949065908360c1820d835207520ffcb0103ff2b1c0ffcac503ff07fc106c20d1609134e5628b0089a31b7419e44cf8e721e0a265c0b70997183c265c60b09970504263c06b15c112fe39c8782897b019425ec05d1605129600384a593d6129225dcb0109772b0425dc273158d12e60e584b9839a12e602884af829e0cea253c915094f242c19644a5909a268a24dc451092b01340e5449382be124e0b384c8891f1324247cb630985123612b848983760cb2242cae9090b1e94242c79f090b1cf4241c257065911ce4a6832c88cf2ba4233c73b08cf1b543d24423816e108e211846784b21dea232c32d08cb1cf4232c61f0f45118e31487a288c311f4260445f8dbe117e374833c88bb1674570445b95ee116e4a6845b927e260222cc8c915ed115e1f2845787c2115e4bd845591762bd2229c0b304bd113e1f18558889b177457a442f8d9610be361833c87870f0c215c97d15ed10a629b842995322c02213cae5084f084c212c1db084b078c19d44238322108e3668ae48843247c210c91d0843245c210c101083f0134579441d816e1076059877e8837160458044198dde10660ef8419867a105e1aa833a8827098c57344118afe2c02207c3b115e51036576840d82ca20aa205c82b15d9102656c8af686730ce4579440785e62bb2202cf9f1f5d05b60b68ec8880705b4763440182da3b12095c12b1b210ffe0958d8e87fb04ac6c643fb8256362a1fcc12b1b110fc60958d868027004c69240df81be34421f6c0df1a1d0fae06f8d0c87d3037c68543e781be34221b8c37119d50f5e1b88ce887ab0dc467343d386e233921e8c37119c5006e00d8cd8879f006c66b4127824e32ea1e6c127197104960928c848797049464140bd817a31a21e4c0bd18cd0da61b48c58878f0da462b4343868631221e2c343188d01de03b8c3880e701cc61343af80e630921a0c34118290eb61a08c12867f0cfc5f543ab867e2fa21b1c36317b10ea61b18bd6874f3e845e143a595f62a7a1d1cafb14790e8657c8544873f2be4282431595de0c52189caef0625090e57c8242873b2c041cec499073b13e42c04399847a0e6649e832c872f2bdc1cbc97b072f25f41cbc23d072f2ed4196426784ce2b9a1cac83315d900be0178ae087271ce41c9c74507230a34574438f95ce0e3e164838f85820e3e574838f95d60e3e39c8780871b231457b438b81aa0e2e059838b876a041a1c4caf3071323041c4c8cd07132bd41c3c2fb06610dae003836b890a10521b3c49706cf127419d434795ce0d1e059826282db3afc0b6c0011d8104ae6c1812b868e361200dc127003732fc00dc01b02d9049e09281278256049a00dc12b0037006c6464125817a04960928c6a82570494095c36b18dd02f663180bd98ca02de05b80bd95c602f630c80bd817a2b82093cc89024f327c093cca1024f007c6414125824a049e1b48c5a824b0494093c3431895049603b812586ce30ea03bc07300ef04ac6144073984201ce611806f80de01ce57180738bae01ce2ef807395c201ce0398ae480df01bc03bc077024b2b84092c5db15c9004e06f80138026344a06fcd0501bf0d2468340138026037e00d80df86d6037e68080df99de037e1c280df824a037e65180df9916037e64680df98f2037e63680df81be318a092c371024b004c092c12b024b0d9c092c343024b0dac092c369024b3404092c385024b340c092cceb024b0e0c092ccd7024b32f4092c127024b30a4092cc3b024b04941c3cc4b070f316c637438599e20e166778385968e324a1c1ccf1070733bc1c1ccc507072d2c6634125825604961b38125868604961b4812599e204966778125997a049665f8125995604966568125993e04966448125824e0496614812598760496625812598b60496635812598c604966328125824a0e0e3348ae2824f32b4093ccab024f33c4093ccef024f3084093cc23024f049c1c1c66b15c5004e1b88013802633b21b8ccdf06e30d14670401380260dc61b5837180360dc666d837199ba0dc66628371998e0dc61b8838398da0e0e646838382da0e0e65e838199560e065a48cac82db05b46514371998e0dc6662837198c60dc65a18c6480370dac00dc01b18e50dae1b5837186d231721b5c36b06e30d0c626436b86ce0dae1b88c3c802704ac009436782560d9e1b58c2a825704ac1b3c341182d04ae1b3812b867e04ae1b1812b980204ae601812b97f204ae5fd812b97d604ae5eb812b97a204ae58d8bd28027004c095c36b02570dc4095c01b02570da4095c3430257330c095c16d0257328c095ccc1025732b4095ccab025730ac095cc3d02573134095cc5d025731cc095cc8d025731b4095cc6f0257318c095cc650257316c095cc4b025730ec095cc2902573084095cc23025704ac1c0c66d15c505b600d816d86ce05b61a0816d86d605b61b8816d868605b61b4816d803e05b60b6838186ca)) (q (ReplayFast.packedGroup 6 0x1e4e0688b028f2315740e6478f8f462ba23c6caf50f1b20f43c6c5d911450bbe1778aec8f172b8c3c5c06f0f1717643c5c6230f1302c4570476195d61d863f2876084731cfc11cc23915d11dd67ba877589de3dda3b7c1870edf06842a0476d8f0a2b9a3b5cf971f311d9e276852a8ec721643b1c8530bc51d8639c85368b8b062c2e2c5c515cd1d76580875d8c921d76394875d95da1d763ff82ee8d731ce435c42b5856a2baa3adc03b064d1d563a187558e7a1d563aa8ae88e5702cc39541a78356069e0d38b028eaf122c107475595d61d5616b875584720ad23a9c1ad0ea706f419d4751890e0cea3a7cae50e9f062c109474b95ca1d2e23e82128e531ca4580462798f2189e3138c7a8e8f000c1964119898a046608c84c08daf2b9436bc6d704251cae02681008b2b16545704729948a1c8a393cb010e4f13dc391433986660ce658c83388e4b0d040394723958e2c02390cae70e43062c13247179caa1c5e4278e568e0b20f4570461f8c3e1c16312832c8dff1bbc37fc1e515d51bf64508af48df72b0c58046f38c461bce0608ae08de32b8c378c0af0d63045c0a342d985b21ac2374caf70dd32b7c36fc8c512f51b5e57286d7963e083a361c7eb0d871fbc361caeb0d87089457446c188fa1b0623d86c188fe1b0622687128d7f1ccc17946bd95d21af63d286bd97121e72132c26515cd02ee05d86bd81aa040a35dcae70d7702ac2094115822a1aee08d83268d732ba435cc7e50d731ea43d2455d836a15760d4833a8517157457f40bb851602ee08080bb967602ea35bc2250d6f08e43c246b590ee1ad64408b0485b30b6435ac7ed15d51ace57b86b3927a1ace4a7897e85c31aac57b42d185a20b8617086b395da1ac63f88ae8828301d40a040a9819602a6054810a8247249c091c9230a490486090812382460c9a127caf7049f25fc127c24f12f508d63fb82358fde08d65748235835208d611a828e8d5f1fac418414395c6050e0a186af967e051234dcae10d37167c34dcb770b2d13de27b869b94aa2ba2146cae9051b08e4146435386a62bd2347c68f15c51a661dd83268d2f035434bc0cb0d2f0c9c34bc3bb0a5110fe181843e8d2b01bc34ac06b0d2b01c434ac5a515e9172e2e58ae88a8702a405dc0bb064d14fe29f85438a862c0229fca990a7f2bfc29fc53f15d5052e0a58ae28d271a94571467d95d219f6019867d8e8a19f611c8aea8517040c145cb15020d00ce1458ae880632ba4018c033006300c4145467785662baa33ac55915fd19ce5728673831a082a335c7330cd72b94334c18d0415198e037866380da198e2e08af48ca70f94329c3e10ca72bdc329c97b0c9b230457a464b8e6620da324cb010c932b44324ca450c931fbc563464595ca19160c6864580d616ba320c2fb06a518be487862f920a0cb2315cae30c571a2c315cb790d1118a65728629841618a610a862980b218a60af833a8c470504571462195ca1886240820a8c33072c30cc18f0971183605a860d814e0c9a251c29b094709f4251c4a30c1b17cc58045fd95d217f639c85fd8ff61e92198c33115e517e657185f98d1617e65c0868e8bef27e42fbc9f7067917d657b85f592f617d64be85f5928a17d64a9832c85130a2457445f3940217ce501833c8be32bfc2af45ef918a17be46484c08bdb2bb42f6cadf0bdb1ccc41545538aa62bfa2f5caf70bd725ec2f5cbb7130517a605b85e981721e120e7c6cd039d179e57f85608bcb111c0e645e38e5a178e3988b048bc32b842f0c5d50bc320f42ca45df8ac2177e5b2855e84b302dc12cc2590bbf1b343c245db86de13022ebc9c70399174657485d185c20a1a2ddcaff0b7711ec2ddc3d90b7517160c585c48b9f11f426045cd85a2173616085cd8a6e172e39c8aea8b8b06342e2c1910b8b2b842e2c6150ef5170e2a084c88b832b942e0c9ef0b831ccc38945bf830616fe0cc85408b7b2b942dec9e70b7b1b9438a410f839a043e08785bd88620cea2ddcaff0b7714cc2b145af88fa082a2d4c92507830f045794287850e2ba22d3cae10b4f2c8401445638ac62bfa014c02915c1169657185a5928e16963528684862b2bd418acaf3062b20fc18a459d8b3a3bba2d1c59d1de1164e2c98f3a8b432b8c2d0c93f0b431954344459d9dd216761a78eea8b273cd42c9c3551e6d164616085918592090a2c7caff0b1f14f42af45858e7a1e122c0cae50b0311d42c0c47f0b030cec2c0c7150b030d54268c6e509a115fe576857f959e15fe580857f85920bca2bcc2c90af32ba42bcc2c90af30b042bcc2d10af32bac2bcc7390f45137e26f8f028aef137c78245759eaa15d62518f568ae31f942b8c7eb0ae31fb42b8cae90ae32c042b8c4ed050d15b612f8ae68ad714cc2ae455b95da156e567855b9602156e16082f28aaf1aa42abc6a30215154e56b85539602154e23e85538a6a158220ac0070829154623e85588a9f2b8c2a7c6590a9f2504344454581b60c9a2a0c4990a83124419d45398fd620ca29bc7dd15d5147e302851f8c360cb2147c28f15d114764a5851d95fe14761f18af48a370d341cd451595ce097a0e7c447039d0cde19b8af28a272bfc288c47b0ab9048e32b812382462baa287c55915fd142657685098d4a142656e882a8a0f2bdc283c6a50a0f2b74283c9470a0f22ec4bd45058cba) (q (ReplayFast.packedGroup 6 0xd0a1d5c3c5075730dc1d5c3af07572ff41d643a787560e9e1d38bd491eb206c57947f78fee2b8a2c0c4690b0117d622d85f4821f043c0ea48d991b22b923c5c5dd0f151bce2ee86f28aa3154457f47c78f8e2b9a161c2c1058510fe003843e8cc701ac33146af8d5e2bb2479c2eb15d915fe56e857e91e313f4576455b95ba156a25fc4bf15cd0e26462838891df11244e5407980de01e20a4c14915c5098e1318ae6842b085457245af8b5e2b922d3c5a7005d0ade15b8aea85630ac4575457b8af62c023f0c7e115d520c64188aec8e371c6c57247198e322b9238ac71515c920d641a8aec905f20bc576482d905a2bb23ecc7d915d51f6e3ed8aea86670ccc57948ed95822c02475cabf16011a2e3458ae2804f009c570479f8f3e2ba23efc7df15d51dfe3bf8ae68f3b1e7457447a78f4e2ba23d2c7a515d11e863d08ae88f071e0c57347818f022b9a343c68715c523a64c18af691cf25fc57b48e5930a2bda471c98115ed0e7e277839e9167000445948a5914a2bd2436c005127517ee00185fa868b21b4579415b868a056a2bec57d16010abe1578aea8b07160c58048a391462bd2453c8a715e921ce4398af291c3001c4d145978b2e2b82130c26115cd084e1098ae48423084457248df842a2b92105c20b15c90bce1798aec91bb0bac57642f185e22bb22b0c56115fd1c7638e8ae48d131a2457146858d0a2b8a346c68d15c5167e2cf8ae08b37166c5704145828a2b8a3bdc77b15cd051e0a38ae287370d341cd435986b22bd2438c97b15ed00b60168ae0804b0094570486f90e22bca435c86b15e521a64378af289ef21a4579431f863e13da46dc9c115e510660f484188e9b08ac3a6c74d15d123660ce820a82872b8c0a1c3e10285235e57688d78d4a20c244ec89d15e914fe0228100885314fc214c42915d5235606588d581aa0c9a469c34d11d90e1e5798387877a0e1e1b78387808a0e1a468c4ed0a5113de16987dc89df13bc27b48cf888e072a466c7390cf90cfe19f8bfe9197364c6ca48c99b26365a461cd931b3122e66f38dea9163379c6f648af9c1e384a456ce0f1c291f563ea8e2291571f5471248a99b26366a450cd931b39227e6f38dee9137379c6f848999bce37ca44bce0f1c2d22567078e189127383c70d48818faa389a43ec7d51c511f4e3e98ee490f71f4c77347d18fa23c3243bc7d11e1d1f3e3e78f328f9b1f347a147cb8f963d2a43acd931b3d218e3ea8e2a8f931f247c5401b8036348a430cf6d1ee51dd63ba8f7a8027004c69d46eb8e661302370c6eb0dc31b8419e480395ce200e40188618ef6218630e832c90b3060442cc1950675215e05288578136041a429caff10a714d4429c47d0ac1214657f885187be214629a855e90870134421c04f10d12106572884180ea2106245820a85670454159411b95c6046e1ed811b8236051a419c04315c1031657380c5818a104a415c6d310571b1c19e481b92362bda406c6d715c1202e058810090072b9c401c7831007070c3bd48018f6e0baa379cae30de701bc379c5d90de51ffe0da81cc8ffb01bc3fec0750d091fee05f8326841f083c57244f189e214ba3fbcaf70fef25fc3f8c6850fe31a243f8c2750a3d1fb60e587ed832a12e23f1c2bb05e50b0e15d82c385861f8e58087e395d21f8e5228ac48fbb07c419e47d78e7617ca3c2cb010efb14d457547138ad21c4e580871385961c9a378c1c30a6d07660e381d983b214da354c1630b9f02cc08045998a2a166602a8412879f02bc19343a98e721e1201bc037064d0e1632783858caa0cb21c1c59915c10b2e16583838ffe2ba21b8c4510a450526063814981b605221b2cae706cb1e141b2cb990ef90d8e57383638f5a0d8e3c283638ef60d8e39d8363946a17da015cae100570094015cb1100550d063898ae4823f1a9408fc6a905d5039646180e59182173a06fcae301bf1bc406fc14700e7047c193401f803e326a009c0130037037c00dc3630037049400dc0bd00370da400dc343003701dc00dc07300370d0400dc33f00372ffc00dcbf90037006c072ccfd01cb33bc072c3cb01cb039463c436386c60d96093836580360d9667e8365870a326a1b1c01b06c733fc1b1c3d706c733f41b1c38319a5007e1b1801f803e0d961e58c9c86c70d941b1c33f06c72ffc1b1c34106c701cc1b1c07706c70d0c1b1c36906c702f41b1c01f18fd0cfe19f836386c60dc61d3837197820dc65df837187520dc65e8837196262f4a00dc3710037006c1e7c3cd079f32b41e7ccab079f0f3c3ebccc50faf2d2466347d58faa1f5e57587d78fae1f7657687dd9c3e1f761618e1c8fab1f543eecb010fbb387c3eec7fd1c391f5e70f87d785b238723eace1f0fab0b4470e47d39dbe1f4e1a68ee08fa32bfc3e8c7d10fa72b8c3e9cf070fa70f9478447d19e121f4628e8f068f9f3cb43e7c0071e5d1f3679f87cd88923cf23e5cf450f9700247a347c98f921f2e57587cb95fe1f2e7c387cb88523e123e4cf870f9314fc7c247759eea1dd67bb87758eea13de27b8b008f8f089413147c586761f162a087c58862130a12fc25f15cd17fe2ff832c8f83150420d475780ea1d5a3dcc1b90f7306c458147a39caa1e8e41f8e568f37399c3cdce690f3721843cdc85716091e660ea879983961e5621e855c8f27010c0e540cf819e) (ReplayFast.packedGroup 6 0x131c571494997f225260278bfa9277368449dc2391b4524e67ab893986ce3d5243cce9710f33a5443cc88510f321e4582493392662bda3c2c7e90f0b1fd43c241b79a5206de0db8d26909f2b84427c06f109f01d4427c595109f213c57a447392a611ca49bc3490be524d609c833a8c832bd4320c0710c810476656811d823a32aa442ce97110b221474a493391c624ce5d6842a8c83190457a49318d562bda497c6c5125f1b3c2fb4483838e120a496c55d050d24ae570892b870624ae5be859e925329143c746b58d6a1e32493c61f124f29343c7471180de1c42492c83d09ed0aa60a382a98552098a48fc9bd123d248e1138266923f270c19e4611844e09922ffc6110bfd246e4808394922b28d448ac9c3122b20ec4704913885a244e21c833a91471654451c8a31227165c489c5ab122705e4582490f89e6149247ccf5711f317cc7aa44ad80de12b603a84ad80d612b23dcc33d0f731d043dcc6dd0fbd12b62ca84ad907a2bd2254c5d90b81110e052828e886f110c21bc43706750c6e2cb831b909e0c6a252ca35094b26fc252431b8d360c6e2cf831b809e0cc2181c213060723e40e942ff89520bfe18982ff863612b20dcc2ff073506c61818414834f069c0d8c7b90675019603281b1834e06c619d81b1837206c60d884bc91f72bac47dc42911f7240447d490d82c2132247bcaeb11ef10643ef4097812e0c9a43fce9710ff21fc74a48cb9cf2232e73a88cb919623da485c41911f523de74688f79d1223de75188f79d3e23de45588f7915223de76988f79da223de47b890b915e242e79183fc920713d429249018fca24063f7878491ff14c447fc53b11fb2c0447ec7eb15d51c46388820a8fcf1fcc3f3c7e70f0923ee39c87de91f3016447cc33b11f310c447cc14f099121d65158875945e13da430c55d03a5201629a8805960220162fb8722815b02b4402c0c3064d1fde27a85288fc701343eac44b03951f4e57987d38b5a1f4e43787d382e20e0a293c3b50a4d1f2e0b887cb82f2178a17cc8a505f30be444e47c988561f2612a83968e4b17bc333c37715e511b6572846d892611b623682128b47396c73543c99cb639c21abc3c906ad16066dc88748aef36e443043ab8756369a2a6cd411aad0eb66a08d5c86d3346c69643439a3634ca092c34306d102f605e81258e4a04963338125875a04962d181258aee0496092854c8a97093c3fb43e988fa1602092c54b024b04941f443d3923a2bda092c12507a50cfe3f18aec80ef0cfc03b43cb867e0f2a00fc33f003d1dd619f87c8817b0cfc05e4725867e1f52333c33f0fa50eb619f83ac8b470cfc3e54577867e1dd22a6c33f0e49152e19f85a287d30cfc1f443d3867e0f4a2a4c33f0aed049619f8124895720144e643f792c625821bfc9630ccd0b9e173837e86370fdc18d437d89560df218cc4ab0631151e2a6854a848b15242a341278a92091200fc01f024d1f2600f8cb487970f2c3e445778aee32c203bc07719611f2603b8cb6824b01dc09243ff8f923e421b0cf5b06c10ff61ff8f5287f70ff41fd48f787fa3c6a0b6cea902d922b675488ac91973a9c45648c99cfa3a42450ce7d1d25002e0058e64912b228473243f9912a0fe244fc895113d224e449889e8fa336c46e4459d9b62372a095cd6702550f5e6b387d08027004c6a743cd879a0f5a093c1270b3901de03b8c968aef01dc2bb48c39f2a3e621d3cbd1074d22e65e983a689bf2f4426f48b197a6137a1fdc3fb1e3922be1fd8f1680ef01dc63f401f80ee007a3e4cf830f910d867b1836087ff3c941ff43fd9dae0ff20b6cebd02d922b675d816c88073ae420148ab9d6e100a200ceb5080122a675984008017391400548a19c86002a1afce3f06bd0d7671d835c86b738dc1ad43579c660d5a1fcce0d07f1227e70583f887e338241f8489b9c0e0fc21f3ce0507cd226670183e687a338041e848979bfe0f421e4cdfb079122566f288989127378c44c48819bc2226a43ecddf113521ee6ee889e90ef376c44f48759bb222c2431cdd7116102f605e88b890c3374c45c40bd9baa02f605e8db68fab36ec05ec0bd1b491f4e05e8da8825735fc09547d19b0204aa1e3cd7d078d1f3e6bd83c6878b35e41e247cd9aee0f121d7cd73075d0eb63e683ac875735bc1d640bd817a0eaa3e6cd71017b02f46aa47cb9ab202f605e8d3e8eeb350c05ec0bd1a551c9669780bd817a34622d1c0bd1a390fb667d83ec87d733e41f543e98b460fa21b4ccf507d102f605e83688b4702f467b43d799aa0f5a2ceccd307ad0f5666883d48b27333c1ea43d38b260f4a1a1cccb07a502f61a180bc8b2733341a1c343195d04961a18cb2803f049400f43cb8796007a1a1c343192915de64c8343868631f219fc33f0e4910167ce8404874f2efc1d344df97820e9a1b0c77506c30d8443043ff8f960ffe3e683ff8b260ffe79587ce87fb0ff443b43fb87f61f421fec3fd0aed0fee1fd84de87fb0ff477d43fb87f63be21fec3fd0b450fee1fd859c87fb3b7443d43fb9db61f4a1fcc89310c50fc644a887c87cf225c44043d1915a22aa1e4c8af0fa904ae0958874878f0ffc45043c587fa22a21d7c3fb11850eb61fc88c88757232c1d5cd6d07e10da667983e6817b33241e8407780ee02f21a1c343079101de03b836886870eac1e3407780ee)))) (q (q (ReplayFast.packedGroup 6 0x1d76355838a801b00345814713898a1c4e5ae84c88b23120c29b438b8e4a130218bc921062f246418bc5230627111457942938fb60a4e0f087de848b0774122c1e70a6d049e57f812788fe049e093824594c6091657f8245824e091617a82458596091623f82458166091622382458992091612282938a560a4e09c82938ae60a4e58082938a1e0a4e2b0829387c20a4e214829382c20a4e389829395ea0a4e42c829385ca0a4e501829393e60a4a122caff048b11fc122c447048b1324122c127048b0bd4122c2cb048b02cc122c50f048b1584122c3e1048b0f6c122c3df048b10a4122c56f048b0584122caf5048b2c04122c9f3048b279c122c24506272ba4189c75d0627280c189c93706270654149c56d052709a4149c2970f71091616582458166091615d8245871609164eb8245864e09163dc8245845209161aa824590b209a2093c2f5024f0b2c093caff024f11fc093c0b3024f2b94093ca6b024f2664093c18b024f2bd4093cae1024f084c093c293024f2ebc093c9eb024f2764093c515024f179c093caf3024f09a4093c50f024f10a4093c4db024f0a74093c83d024f2d44093c07b024f0f6c093c3df024f2bdc093c7df024f2784093caeb024f1064093c97d024f1054093c9bb024f0c4c093c317024f049c122c2450b230e842c8c5690b231644543c52b150f00e4543c421150f210c085429395ca0a4e57f829388fe0a4e0c5829384160a4e033829384260a4e535829385ea0a4e059829393b20a4e223829395e60a4e134829389820a4e264829389260a4e1498a8788b22a1e0448a878bce2a1e2878a8788522a1e2b78a8787b62a1e1bc8a8787420dee2a3837a94fb29f45754a8190ae2a061da852494fb13443ef4a758daa1e92537c181124529ae5728a6b83162102531c9ef14c5299e214871294cb000c532c94d0c5d298e2878a5b87c22bd2165c2d1059529661ed8a5987be235252bc65d0a6d295614f814694a7210c0e64a5188ae2bca0a0c3e10281293e27983908e4b2bdc392c72510e1292657b8a49916e29264ac88e4948f0ef41b84a3d8ba628f63648340947309542bc49e1888227820f1c1e3041d28ce0ee845c945f2bdc517c8e7145f2ea44714a2d8d0a28b60df868894532b8c514c5d3145318ac514c685145309d44d349dd8d0a277634489dd837e277613a862e823304644eec4c513bb10e44ee4a2795c6289e2e98a278c2a1a12512c157126918460c286108bb711142ed4a1f9d9a287e22c8eca870f2bcc1c3c445070d24de49b83669437078c15a4a198bfa265250ace69142b2d6c733430d9caa0c361868e56931b2bb44c6c2c905e1195e65686578cae32aa1f9c89707e7356c1f9c86307e726346de43ef87e60fbe1f7832681af31e406bc0d718f5283641d889c94173a5c505cb611d29281e23988e6940b2c04502c33d140b17dc502ca510e4527fe57389ff832615b24f8caf513e317644e549ed9caa27b64238e56908b211447040a395e6028e22880a3809a028e08180a381460cd6199833596b20cd24f2caf713cb11cc4f2c62f11c9278e02189e3831a00924f0c4350675277e57389df831615b24ecc04d13b11ee63dc8aea8dc339bc74246838d06188a20bc4170dc127760b3833a93b70ef457949d9877a04024ebc38b13af0c9c35d49d591aa042a4e9c8d5020d27463fc89cf948a1e9227fcae909ff235427fc03309ff13fc1934129866204a6094833a939b2bcc4e5caf5139722ec4d146bb84521aea4cccae5133301ac46c461795ee185e4d386178c2e26624e4c6c915c1271e3ec86e093830d3c19647d986aa21620cbc1970fb3064c3ecc7d9068126de2d68b04936b112c2ed49b383261e4a4d8c04d13630ecc080495d9e2225764ae8f1286b30ecc395415d82ba0d62380c7010d1126be57189af816e26be05c89af8d0a1f662e98ae08e031c043ec49ad88e6134a165c2cb16011b5636c86d4935711240e949a98166188a4d3c603134f185c196458d8b1a1a6a4cfc99f0659269669489a58ea6349a241c275090510de0268437886e072a36ac6d50679268e41e889c934318ac4d0c68913432b844d0c06f0ce5267e239899f9486134a4cecaf7133b22ec4cec91710e1266e483899b92220e124ccc90712e108ae1158999844a14da4cbcae3132f0cb44cbc385132f180c347499585822baa4c9c06f132717544c9c62115e9264657b8991922e1b7a4c7c107131f2c9c085465995ce19665718659922219664838659865a196628f86598f0219660f0868a8ca31964328c651065912062408af4931b0ebc6d5498b9caa262e17e8e5683cb354c0f2c1e51aa1262605b8684930b070c4c2498784ea0cb24c2c1bb0f1d0e4e5748393949a0e4e12b879e851b0e4c146c28d15d5260e5718983822a051a265c4cb1307182c57149818a8226061b3864892ff063c4bfc17f12ff15744bfc437039925f6377897d8dda0cf217bc2f707350ce619c8af28c832bd4320c36f0c8125ee51b897b928625ee42588d292ef2bdc4bbc473126525d6304868492e71474342497195ee25c623988e292d72c044b5c2d10af5258e12b83968f232c5c3c8c1990f211e560ea87958f2a072a4b0c44b15e5255e02789578302255e0ca89578aba043a4a8cae312a30e142fc494b95ee252e46087c8898f182c263c60f098f) (ReplayFast.packedGroup 6 0x2bd2585c9ff15c12c265758b078fca2c1e3f58b0795d22c1e2768b008ea311c43a84afd8bba2b92562cab1158b10b4562c439158b0cec562c541158b11ac2624ab189862ac62608ab188ee1502555c6211557083c555c053023128b623f84c0932f135434449638376258e4b1842a871f01641c749458b4225165718945934e25164cb8945928a1a124f6caf713db1a244f6ca2d1589252655888e48d631ac457148cb9602232e57f88cb8a62232e20d88cb82ae15822afc2d10abf0b24418446f95fe11be298846f88de158a2a4c8c515ed066e2af8afe80af237c02bc057041504ae4f6812b9556232a05ec19b017b252405e4013802604aa1ebc01307ad01de4a48076879725241e543ed929215221a1c19b0685007e00f83ec8eeb25243ba43fb95560fea1b4c19b06d10ff64f683fc915f2aac4574afb8336347a57cc19b1a41006e00d8d38911f223c573405782be015e03d833a805b015c0164119823213022dcc5b9119d2bc657a8af18baa272a577c3bf11e92b3657f8acd88d22b3647f85609597010c4674ac9816e2b2630a856c958f064c3f14ac590e22b161278ac591ce2b164888986926b058449a401180222c0a561c4450a452ade21484e288c7118c5744ab595c62ad61c2868a94bb02cc0a348bf917a22fe45f84c094b72bdc52dc8bb11d11f5602387d48e072b94381c0710ce519b6371866d8db62c12036c06d0cdb0f84311459180de16462ec859194b6188a0e4cae1039325340e4c953039317fc0e4c59f039316540e4c6470393212c0e4c1c908e515fe46a81048ab7175434244af960212be52288ec871f059c257437386e60e3e2ad8aea86e72ad41b9cae306e72b741b9caed06e70bcc1b9c11f06e716441b9c57f06e72ba41b9cab506e72b8c1b9cadd06e72bb41b9cacf06e72c041b9c373071f2b9c1c7c7ad071f0e3c336c5c50cdb1854336cae10cdb010c467437395fe0dce23e8373956a0dce571837386e619b628e850e86e7062c1b9cadd06e72bb41b9cacf06e72c041b9c2c106e70b2c1b9c59106e715fc1b9cae906e72ad41b9cae306e72bfc1b9c47d06e72ecc1b9cad906e729741b9c7ad06e71ce41b9cac306e72bd41b9c66d06e72adc1b9c64106e70dcc474466d80de19b6388866d841619b63c3866d8e0619b633687e0956f1eb455bcae3156f1a1455bc5a1156f1a2455bc61b156f147c55bc483156d2b0e2bf8ac395d22b0e52e8ac38f5a2b0e0c58ac395ba2b0e5768ac3956a2b0e5718ac395fe2b0e23e8ac3959e2b0e5808ac397662b0e5608ac38d0a2b0e2d08ac38a3e2b0e5268ac38af22b0e12b8ac3957e23a2560c06f158317741054a5d95fe297656e8a5d95da29760c58a5d959e29765808a5d858229761658a5d88fa297655a8a5c810f021c2c14abf91762afe4b080e4957b27c45704a71893229c621884c894bb2a7c52ec56d14bb099452ec0b714bb08c452ec68514bb1f7c52ec06f14bb1c0c10545918afe16465748591956a1646571859195fe164623e859195ba16465768591959e164658085919766164656c859194ba164653885918a1e16462b08591953e164642985918a3a1646298859185e6164608f85918ade164626485918e26164626285918862164621e859195e6164622c8591952a164619d859191d216462c88abd95ce2af62b68abd84ca2af603d8abd935e1d2a2c8c2cb0b232bac2c8c7390b2328dc2c8c5910af12ad656e8ab5956a237255cc61f15730cb455bca4d0af12ad656e8ab582c62bb2441ce971107220c74a4ab38ac22ace298833a956309b44524aaf95da2abe0b188dc955b12fc57441b1887606c254ac17f152b063c19d47819072234a3a6cae70e9b2b8c3a6caff0e9b1e043a6c77b0e9b1ce43a6c7110e9b2bac3a6c6850e9b14d43a6c51d0515190623d8481888e130222ac3e108ab115457b43b786e20ede1db8a94879b11ec2ac438189021902118c23107031d3457540138036004e69e8012803f252400fc01f0703331c1c0ccc507030e041e64a0b9d56282e5058eac95573bcc555caab155b2bcc556cef5077d2aae7798aab90363bd24f6cf4f13db11fc7a6401b8036066e4f6819b95c2066e68b819b833634524f6c9ed15572b94555cd1715571b4468a49ed9a2a27b60c88d16879b1dd41e6498b931627b64f68af28d0701bc3414aa983a62aa659581d48ebb1d74554c12715532bfc554c3e50a1d2a9e3f58836954b2d7c2954aa395fe2a8e2148aa387c20a2a54fcaff153f10a42b04a9d93e62a6223fc47f15fd2a6e4f38a9995162bd254ac3b1064d2a4672a8a91860a395a547c1a308290ace1598aea86ef0ddc43840178c46005e00b8146951b0ef42914a8b95fe2a2e1f0850e951307bc5754a8785962a1e2b7872894d71f9441b47c182021f0608587c1813a162e01c832689bf1f0458043a789be0e9e2c583a6924715341d5488f818215b2444cae111130bec01243d3830a248a189c88f062722242cd41c18b3607060e08594824f049c189c31307a71d741e9c3d314d7275c46e4a6395ee298e355887093af2bfc4ebc50f13af24c4329475d88fe2bfa1e9caf707a724741e9c92107a724641e9c52307a711445794313824e0c4e57f831388fe0c4e46e831395ee0c4e28783138d560c4e1e983138eba0c4e22b831287a70f4c18b475d95ee)) (q (ReplayFast.packedGroup 6 0x2dee5608b7b8baa2dee0c98ae095f32be45744b7988522de629e8b798a6e23f629988fd8a7a23f25b9cb7316f32b945bcc47516f32dd45bcc18116f321645bcc10f16f30d545bcc9cf16f312b45804b7584d22dd60ea8b7596e2072a5b9c48716e7062c5b9c26916e7072c5b9c1d516e304c45b8c05b06752d7623f8b5d88fa0d02382c04f0e0b010c382c7050b292be6319878e953b1aac57b43118622134a06cc32701b3235406cc0d90bc5138657184e195fe13861ed84e1828e138606d84e095370f8454dc3e515370f7c54dc45515372bd454dc8e5153711cc54dc00315370c9c54dc09d1537013c54dc043153724ac54dca9b15c1273e0de89cf836a273a54dc3e51537115454dc8e51537292454dc58708e50bde02182f6877302cc1dcc98f077300e41ac42f78e0a210a05fc3b9017f02fc17bc3dd05ed16462e98590824f049c54dc16911b916a648b85a98b522a6e5798a9b809a040a33dc67b0c4512b657f84ad956e12b627181498a6a29f2093c127029302cc0a4cae302931a9457b41278292049e36681279052049e0b481279536049e571812795fe049e0a08127824e12b608084ad831612b60e58520824f2bfc093c47d024f2bdc093c777024f010c093cae1024f1de4093c04f024f143c093c3e5024f049c256c04d095b2bcc256c9f1095b12b454ec18b04152a6e3528af68da3122c57a414995fe05263668149904a05260b481498eee05263b281498ee20526368814986820526037814995f2052654d8149953a05265708149808605260858149813a05260a48b5d8d4a2bda59ec0cd0bc5052657181498c4605260a5814982922cf61ef8b3c953b2a745724af981662be62f48af995c62be64bd8ae09537209454dc77715372bfc54dc6d115370d0454dcae5153705a454dca9b15f32b8454ec97b0b212a6e4128a9b8eee2a6e57f8a9b8d9a2a6e3688a9b86822a6e0378a9b95ca2a6e0b48a9b8ac22a6e2718a9b96ca2a6e57a8a9b8bba2a6e5718a9b82962a6e1ef8a9b87b62a6e02189dd8216277604e8b3c8da311fc368c8290da305a4368c50f0da31b444eecae313bb0f9409346d18d4a2bda366c6ab15ed1a9e57186a78a3a2ad200dc01b1a99007e00f8af8834b1b440d2cae1034b0694353c6cd15cd0f961f28afe8c2f059430bcae30c2f1a9c30bc16915d90c6e301861680cb0c6c570405d80ba01922c8c59115c50c5e48e8316832f062c0cb496592ca27723e9c7d315c129be1d48ae68bc3010c2f04a3d96ba2b8a2d1c0b30b4527d639989b488a7114c57349298e6624a21f1ca6f15cd01b60368ae2879b0f8c1e643d387a62b9a0d8c475036127a64f48a9a93a327d454e46118c222b9a4d7c0b3135d264e4e88ae892f728f4572484f80d6213a3e5c91112f512a62e98992840308043e5447789522b921cdc0bf07350c2e23b830a964f2c9c576471183221c42252c6d309492dbe0b5856096db08e415a4b6b95d62dae1608b6b8a6a0ad25b4c29d0ac12d9e279833a96c322ec5b0caf316c3111407249e591762792201ce8508073a1c201c4031d01253e3f584108bc3013c2f0c04d0bc31784579486995d221a63f2894e84a321a4128c25109ed253e39c825c89af253c26b4b5d8c2a2d762ea868496b7063457047a3861a1e8e3d18af496b32bdc5accaf516a71a945a9c94710e112560c5849496a32bb45a8c6ab169f2bb45a7c7e510612d365768b4d8d562d363dd840a96971ebc41b4411960210461688410943f2bb450fc7af143f1fbc41849c995ae27265808766925b3684496c2311b450276080809d813a042a1cdc3bb07351e9e4968ae889130974244c4890f4d168e57385a3816e168e05885a393921dea235c49108d711ac26244039cfe100e50a85a288033a84200c4030803100450f4b4989422c0a1a2c34516932e9c4354b47887a105250fcb15143f287c5a3ced107f5273e4e78ae88de306fc3784073822e01ca5a2c55d03ad2d0e2018b4387f62d0e7688401915210062008b4394163a6a494c44b0985178e4948ae88b13000c19345878b12161e2c385e295df2bbc2914b418ba62d065728b418316264a59ec035064d2b0e1de8ac296772b9459dcb2d0e2909763d2825d84ba1e9a0b7c4f702df05bc439414f82a6053e0a7841a9673235459cc3b30205163e57f858f87b6163a57dcae315f7188c57dc14b15f70f7c08a409b8a46026e04d852a94bb2b8c52ec16314b9048665681219956048632b812182422baa491c33b124710b4491c4e90a550f4644b83d187a2248e6fb89238aee248e1fe892287d70fac57d430b88720c2a547c163151f05a4344430b86162a3a457c4390a550ff66a983fd8dce35421fdced307f70fec1fec8af07f9217e42f8e68966f0e1c5704b358bb62bca42fc85f1ccd2cce4838b3392220cb2598c91715ed223e573888f8326223a4c5c1630eb90c36186898b93162b821fecf2307f92cbe6948b2f8daa349a596c6cd165b1b24596c8330395202e021880a8f2716fc3c94b2989461ee2593c2c905e524ee6d0893b9b4624ee49d8b278e8a2baa0f9c6e703e707cc5754b2595d22c963d38b25973e1e82590c9350a552c7e45d8b0c963b122c2874b1b888e148a58acf5f162b15d41b0485b9cd2216e42d8e6696272ba4589c7390f4d2c4615d82f4961f159c2b04b0d88f6) (q (ReplayFast.packedGroup 6 0x1dc404ac765012b037c04acb89012b2e4404ac9c9012b2bd404acaff012b111c04ac52b012b025409ec193027b2b8409ecaf7027b251c09ecad7027b27c409ecb01027b11fc09ec4e9027b158409ec53110b102565c88095812a04f6580813d95ae2bda04acaff012b1dc404ac447012b14ac04ac4ef012b1d9404ac4e9012b13b404acae9012b025409ec50f027b138c09ec469027b11d409ec901027b0cec09ec7a5027b06b40e9409595fe02563b880958eee02563bc809581be02565b98095971202565c88095888e0256295809589da02563b28095903602564e4809595ea02562ee809589de025604d80958a3a025604a813d94b604f6342813d8d2204f609e851787b6145e1348517864e145e117851795d6145e2de8517960e145e3c785178906145e51d851693932bfc4e4c447139314ac4e4c4ef139311ec4e4c50f139315844e4ca8b13932bdc4e4c51d13932b5c4e4c9c9172f289c5cbcb01172f2ba45cbcae1172f14c45cbc901172f064c5cbc043172f0c2c5cbc7a5172f1d4c0ea4b9595ca2e562ee85c09727240415a4b9196e62e465c48b9181be2e4640d8b9195fe2e4657b8b9197222e4e4388b93963e2e4e22385ee97232bdc5c8c51d1723251c5c8caf517232bfc5c8c47b0a1d2e3657b8b8d90e22e3658f838a97132dcc5c4c3bd15e52e162288b85809a072a28bc4ef0a2f145c5c2cb07170b13b45c2c1d314eb29d45744b73888e148a09fc51d027f04fc3424b259d022c9650a8e7e93531d4c59240df81be26a657a89a993522dce5718b5d95fe2d7623d8a8a953b2b0c5794a9b95ca2a6e0c58620939b11fc54549c788fe2a7a4d4c9a9138f1a9457b49a98c2e23724c1c61713072054495c2cb05e11c16579870582de1c16439870590aa19b22dbc0d30b6f010c2dbc7050b6f025408045b5888e26ca1dcc5b5077316dc1dccaf3077311440e541278bb2138206fcaff01bf185c06fc12701bf1de406fc77701bf1d9406fc77101bf037c1dcc5610773143c1dcc0c707732bdc1dcc983077326a41dcc6a507732b8c1dcc3e107730f7c1dcc0b307730ee4495c9c712572b94495c18b125709a4495c92b139b1f044e6c06f09c1271e5c189c789c2271e22389c78216271e04e89c78a56271e46a89c7864e271e27789c795d2271e06689c792021e3a4d4c61711b9260e30b89838d56237206fcaf701bf2bfc06fc47d01bd0d46193835187b6138a06fc47f01bf049c06fc77901bf1ddc06fc0df06a30d441dc4705808627720b4c4eb0a5105960a5816595c6059657d8165864e059608b853681bf049c06fcaff01bf1de406fc77701bf1d9406fcab701bf037c0b2c16502d31a940b4cae302d3185c4d4416595da05960b488dc81bf01bc06fc34101bf1c1406fc6a501bf169406fc80f01bf111c06fc16501bf148c06fc09b01bf02cc06fc3bb01bf260c06fc0df0a6d0ee657f83b98772271e0c589c7938e273654e89cd8d4a273649589cd95c6273603789cd8c2e273605989cd87b627361ef89cd89c227363e08268938f2bb44e3c16911b924ae57f892b953a24ae352892b95c624ae30b892b816624ae1ed892b87be24ae0a5892b84d224ae01d892b864e215e42b892b876a14a21dccaff07732b941dcc3b9125724ac4e3ca9d138f1a944e3cae3138f185c4e3c0b3138f0f6c4e3c3e5138f0f7c4e3c14b138f27644e3c9dd138f2bcc4e3c043157924ae576892b82d223721dcc3b90e0b2bb4382c16911b90ee603783b9953a0ee62d283b9888e0ee609b83b981660ee61f283b993660ee64ec83b9939a2b82093c779024f1ddc093ca35024f2bfc093c12707732bb41dcca9d0773185c1dccaf707731a941dccae3077302cc1dcc70507732bd41dcc3b91257138c495c56112570f6c495c3df125711fc495c92b138f01bc4e3c12f138f13844e3c7c1138f09a44e3c203138f06044e3cae5138f1c544e3c3e9138f11a44e3c9c7055d24ae571892b816624ae0a5870f87be1c3e1ed870f93ba1c3e021870f89c21c3e570870f8bb21c3e23e8ae48e0b2b8c382caff0e0b11ec54543b9824e0ee657683b995ee0ee635283b995c60ee605983b995fe0ee630b83b9946a0ee63bc83b98eee0ee63b283b98ee20ee61dc870582b21c162aa87058c461c16037870589c21c165ae8705901e2dca270c04d09c31c1457943b995ee0ee609383b995da0ee654e83b98d4a0ee657183b981660ee630b83b988420ee657f83b98d5a0ee634f83b9971e0ee651b83b98ef20ee63bb83b98eca0ee63b883b98a1e0ee627083b987ca0ee61ef83b987721c3e1ca870f92021c3e3f3870f95d21c3e46a870f82161c3e4c7870f809e1c3e021870f95e61c3e495870f95c21c3e22a870f8e0a1c3e41e870f91ca1c3e0ba870f90de1c3e3e9870f840e2c121dccaf707731a941dccae307730f7c1dcc69f07732e3c1dcc6170773203c1dcc3b90e1f2b94387c7330e1f1c3c54dcaf31537013454dc44b15371c4c3f6c1610fd91c3e1ef870f87721c3e572870f8e661c3e214870f81661c3e57b870f95361c3e580870f8a621c3e29a870f94e21c3e3ef870f90b21c3e37b870f84d21c3e38287c0877302cc1dcc18b077309a41dcc3b90e1f2bcc387c7c10e1f1c14387c06f0e1f1c3c1054b818a6a1ca25bfcb0116ff2ba45bfc5e316ff29145bfc48309a5) (ReplayFast.packedGroup 6 0xcd619a8af287af13441ebc85d0cd9004e00d801387ae004e3d1801395d6004e009892d87fa35aa3d1c01b0f470f5c3d1c0130f4707946b4401b803e006e69e801a8e2f24ec38bc92d15cd0c363d1830d95e60c3618687178e2e2bd21ebcd6307ad2f563658bd5946a1dea5e9c1cb17a708344f0481b94f2206e40d8528962b2bdc58ac953072d007e00f8a9199e22a4630b8cee8e2f1c5c548ca9115c10436086832688033a24200ce6f08033a94200ce85080305b420048b9962a0ffa177c2cb05df1f94177431d86420c7618e872291632bac458c73911630e1429b40199172006600c88b097a33c445e8c4d71e252f3e3308aea979b1f345e6c3c5179735a45e5c1e51ab5285673c8a159d1a28567478a159cfe285650a8e72963b2c7457f419f89162a2a0c2c185033f067c5e5c33b179715045e5c42d0991136e57f84db89b62b925e4c469179311d419d44db89b62f262388560812f3b3404bc4591d9500c6018809694d313bc534ca450a491b4645d8af28c531164240435388fe2a7a1a2c5d5068b1b4457241a589de069622481a594d214aa0aec15d06a506460c881a5834a2b92098c04d0263013c1a240fd826203f610580fd81fa18a25e3c9e108292cee5728b3b8e0e2cee37a8b3b8e122cea5e2c0df106d2f0e4e28bc3809a2bca5e0c73311b92efe5738bbf817227fa454ce6f115322a45dfce8b1d3d2ef629a8560977711245ddca770a452ee65718bb98162188a325c7eb0c952ed624884c88783206c1e04a19859228625d9c733106d2ec656b8b00899f1ea4267490d95fe2436234890d921a0a2a1f9caeb07e737d41f9c3fd07e52af65718abd928e2af22e5c2c70b970afc2e54ab985922ae655c8ae8829310a40a4440995ee102630b840988122ec64608870975f2bdc5d7cacf12ed2eae48b8af296ab108457b428f89221572144cae905130a3c144cb5505110046298801188d20a2a007cae1001f00bc007c00f00211a9e01a8676870325441c0c6a7070103ee58080fb81f62ea629884de86472bac191c7e506471ce4191c76106470c8c3f04ba793e6245257ecafd15e92c660178b199632009a183c341060f0c1c38e446d87b62772181cae5060711b4181c47d06052e8e23e8712973f2c7c2f74b9d8aba2aa259ec2f51061036646a80d9967a0362392c72509c52e6e4608af69733010c080432f82c61032195c32f06570cac01246df8dbe1d4a5cbc615172f010c57042e98c2e0ba61748830868b0d145794b918d4a2bda5a4c49f16912e2611783268ccf010c333c04d0ccd2af62ee86848ccf2af4579445988b2199a03acae500eb01d43104b6388a214925a0c04d0209027e2a0809f89be027e04f857c879f03141e74ab192422bda4e4c5ed15c9241655889058a8224165b184c88a3b2c0428ec4d30a3b2eec47543e58a3a0f961f28ae28eef06041e6c22d04d100ae1e6802b8d2200ae576802b81be00ae3bc802b8eee00ae01589058442241657f89058a1e24162b0890595de241628e890588a2241657b890595e6241648289c99036272648c89c9935e27264e48b4195162d063548b418bc22bd24e4ca2713932ad44e4cae113932bac4e4c193139314ec4e4c269139308b44f0402b81be00ae3bc802b8eee00ae01589c9808627262f089c995c2272657a89c98a1e272654589c98a3a289a4b9c16311b900ae0158afe8dbf002436a402b8056143a17dc6df15ed00ae348802b879a00ae06f802b8ef200ae28e802b95ee00ae01582fb8ac20bee17d897395a625ce5808973888e25ce20387258ad214aa17dc447139100ae57b802b90e200ae01582fb89020bee22387248057194c015c8c100572314015c6850057289c015caf500572bcc015c06f00572b84015c3d900570bec015c193005700ac1db4765839a1d960ea8765830227821e6caff079b29cc1e6ca79079b037c1e6c779079b111c1e6c765079b2bd41e6c47b079b25cc1e6c3cd16832d045c4c87117132bdc5c4cae1171317bc1c347658d221d96576876595fe1d96203876585961d96223876594e61d96530876594f21d9606f87658ef21d963bb87658eca2e263b88b898bba2e262f08b89919e2e262f28b89832a2e265b98b8988d22e262878b8993922e2628e8b898ca61a125b9c55d16e71d4c3d249c9899227263f685608d23037c348c7790d231ddc348c7650d231dc4348c0950d232984348c691139327245b9c19316e72b845b9c5d316e72dcc5c4c97317132bd45c4c5e11713111c5c4caff171317945c4cb89172311a45c8c4c9172305842b04b89832a2e2642c8b898aba2e263a98b8989722e260a98b8995d22e263d28b898fde2e264808b8996022e26168841a92e72bfc4b9c47b12e52dce0c98b7395c22dce2e98b7383162dce06f8b738ef22dce3bb8b738e662dce5ca8b73832e2dce57a8b7388fe25ca4e4c9c9119d296e22381ca9393037c4e4caff13931a444e4c77913931ddc4e4c043139317844e4cae113932bd44e4c5d3139311ec4b9c50f12e72a2c4b9469181be1a463bc869195ca1a460c58690812b037c04ac779012b02544e4cae51393062c348cae50d232bfc348c47d0d23082c28bc50f027f01bc09f40959722025604a851795fe145e57b851795ae145e56f85179602145e223851788fa145e29585178bce04f62b384c8812b))))) (q (q (q (ReplayFast.packedGroup 6 0x96e309825b8c02096e170825b849e096e1f2825b8732096e312825b84ba096e2bc825b85aa096e12d84cb8996173657285cd89de173657f85cd834a17364c685cd89c6173643985cd95e6173641d81488997058c265424f849e173647484038592100e574840384ea100a127caf7049f0cb4127c24f0b9b242447442e1970e0b8648c82e192420b8631b82e195e60b865b182e189de15e2127c2c9049f2ba4127c32d049f187c51c416595ee0596010816582ca093e49d824f85c2093e12785cd8c2e173635588dc84db2bdc136c93d04db2394136c26d0df90b8630982e18c020b8658082e18c7a1fea0b2caf702cb23040b2c02102cb2e1c0b2c60b02cb184c0b2c60102cb02dc0b2c16505c32c04170c2d105c30b842e6c2c10b9b0b242e6caeb0b9b2ba42e6c7390b9b093c2e6c6170b9b18ec2e6c6350b9b188c2e6c14b0b9b1e3c2e6c3e50b9b23942e6c2550b9b0cb42e6c661080709cc2e6424f8582093e575824f8592093e574824f8e72093e168824f95ee093e460824f970e093e309824f8c02093e12784038732100e48484038c4a100a127c2c9049f2ba4127c9c9049f239c127c24f0e2f261c2e642e195da0b8617088308807252c3c743f38e2e0fca186c30d08050fae54883ea87a31c5c1e84125952204921e4c30d07911f46186889487571c5c1d5401380261f4638b87d08b3b1c5c2cec0130b39234638b8daa8d7f0c3472f401b8036358a00fc01f1a6d1ace00d8d648c7f1c5c6d6457b8e2e36ba263c30d1cc112de1868e628967007c69a416595ee05964608165816e059648d81658ff605961f281658c2e188a010caf700430594010c93b0043131c010c63f00430084259c4b3096f2b7c17944b395ca12ce5c384b38c2612ce30084b395fe12ce35f84b397b212ce46884b3960212ce29a84b395d612ce535840680432bdc010c165004318fc010cae900430084259cadf05e5008657b802192760086263802195ca00864f7802180de008646080218c1e008657080218c260086300802195fe008635f802197b2008646880218d66008658080218a62008627680218af600861a08021896e0086259802183220086552802190c20086010841497b3185c5ecc93105e124ee49d8aec91a32bdc468cad30ff5059605b81658c1605960b288d18c46234657b88d191a22f6656f8bd982c62bb25ebc18317af066419d48d1816e234630588d182ca234631188d18c2e234657b88d18c7e23465c388d18c26234630088d18ff6234658088d195fe234629a88d195d623464688bd782c62d42468c63f11a31804468c61311a302dc468c60b11a30594468c62311a3185c468c7fb11a32c04468c60f11a32b84468cb8711a32ba4468c16311a12a960c888ce91a3185c468caf711a317b4468caff11a32b94468c53111a30634468c04317a5059657b816582ca234656f82f2802b060c00ac015005d05961f2816595ee0596460816591a20596574816582ca2a9630b8aa5862e21c2468cbd711a3058c468498d954a14a20b4c5350ec1059630081658c2605961f2816595ee059646081659236059658081658c16059605b816585e20596355816594c6059657f816582ca05a648e8169924205a2468caf711a323444c6cadf05e123461f288d195ee234646088d18c26234630088d19236234658088d1931a234653188d1923a234649088d097af0f945ebcaf717af23045ebc61317af18045ebcaed17af1aac5ebcadf17af298c5ebc7fb17af24745ebc92117af2c044684bcf995a2f3e08e8bce968713a45a1c4330a591ace57b86b38d662d0e26b8b43865a2d0e484842a82cb2bec0b2c62302cb2bac0b2c3e502cb0f7c0b2c3db02cb1f940b2c73902cb27240b247fb95ee1fee46087fb8ff61b3a592c90907311fee1cc87fb921225da31fcaf70c7f180431fc63f0ff70e643fdc9090ff70f943fdc2f30ff72b7c3fdc6ab0ff7184c3fdc7fb164b24cc592c4d7164b0a2c592c4b30af9281e0c681ca9393239c4e4c24f139309cc196463f85e618fe56f863f918218fe31f8a6292771aac49dcb871277131c4e4491b88e6246e367891b8c762392455c91911572484455c37115e51b3e3678af69153014c454c05505691fee57b87fb95a625da367cad3140d1b1648d8aec815702ac3fd43fb95d20fee3d88b7e82571b3c095c6c50679025e04b812b9cf204ae73a812b9d1e04ae751812b915604ae0b6812b87f604ae09588a99da222a659288a890f7111c26440bd8aba02f22ebc2250baf2b9c2ebc0b304cd16065e185d6888712ec19643cf879e104a1d3c2d910590d1e1128346817b110c1c8400b8026002e00f800b8036002e186800b9522002e38b800b9ac6002e3e7800b9b5e002e6e2800b8eea002e2c9800b87d6002e69b800b9a92002e6af800b8f9a002e6d6800b9b82002e440800b9136002e1af800b9cc6002e698800b9a8a002e6ad800b875e002e6d5800b9b7a002e43d800b9132002e1ae800b9cc2002e50a800b8fa2002e44f800b801602f646480bd95c202f603b80bd824a02f61b480bd8a9a02f61d580bd8b0202f644b80bd86b602f672f80bd9cea02f674480bd9d4a02f60b680bd8f4602f674280bd9cde02f61e480bd8f3602f61ab80bd874e02f2496ce6f125b3a143d1c0970f452176352885d95be20da3d1cea11685) (ReplayFast.packedGroup 6 0x64014c4c100531324014c459005300a4023cb01008f16fc0e5402995ee00a6239802992ee00a659288e68033183c00ccae100332bb400cc00f0033010c00ccb8700332bdc00cc6ab003320c400ccaff003311a400cc47500332bb400cc89500332ba400cca1f0033240400cc9091601003e57b800f95da003e57f800f8042003e307800f95c2003e5c3800f8c26003e56b800f9602003e0078019803200a607680298052011e3f28047851e2ba2014c60f00532b84014c04700532bb4014cadd00532b5c014cb0100532e1c014c0b700531304014c4c900530a3c014c491005316fc014cae9005310fc014c1d100531ce4014c5410053017c014cb73005300a407dc4ef01f70ca429640ed95c203b633480ed95da03b657b80ed95ba03b656b80ed960203b657980ed917603b60d580ed824603b616c80ed8fca03b658380ed95d203b607d80ed8a4a03b607687a682472b84091caed02472bdc091cad702472c04091c6ab024720d4091c12302932ba40a4caf3029324640a4c8bb029319a40a4c50f02932a7c0a4ca8b029315840a4c3e5029314d40a4c8fb029323a40a4c6f902931bdc0a4ca0d029106ae57b81ab95e606ae48c81ab95da06ae56e81ab95ae06ae58081ab8d5606ae00381ab8a1e06ae54f81ab8ac206ae1f281ab91d206ae0a481ab960e14aa0a4c53502932bb40a4c12302932ba40a4c73902931d840a4c1490357120c16a4019801e0066576801995ee006656b80199602006657f801995d6006629a8560801f2bb4007caf7001f2b74007c6ab001f2bfc007c60f001f2b84007cb87001f003c00cc1ab003311a400cc47500332bb400cc811003106ae23481ab88ea06ae57081ab912a06ae57481ab8e7206ae2e681ab8a5606ae2778b7280332bb400cc83500331f9400cc89515d1003e010800f95fe003e234800f88ea003e576800f95ee003e56b800f9602003e716800f8c1e003e570800f8c16003e309800f8c02003e05b800f95d6003e29a800f801e006616c80198c6a00660c18019803206ae02381ab91720752007c60b001f2bac007caff001f2bb4007caf7001f2b5c007cb01001f14d4007c021001f11f4007cae5001f11a4007c475001f2b74007c6ab001f184c007c601001f38b4007c60f001f2e1c007c0b7001f20d4007c019001f06ac007c929001f1164007c375001f0db4007cae1001f011c007c469001f11d4007c895001f2c04007c535001f2bdc007c0b7001f138c007c851001f0f94007c3db001f003c16dc4d705b723a416dcab105b718dc16dcb4305b714b416dcbd705b713bc16dc1d105b71d4c3cf400f9602003e570800f8afa003e2c1800f85ba003e16d800f89d2003e275800f97ae003e193800f83a2003e02e800e83572b840d5c04703572bac0d5c4b10357127c0d5c4a1035716fc0d5c541035724840d5c1d103570b740d5c1ab07db017c1f6c4bd04b500666fb801988d2006623a801995d600666638019823a0066570801995ee006656e8019912a00666e6801995d20066313801995ae00667c68019880a00663b580199efe00661ff80198d56006657980199232006657b801995e6006645d80199602006629a801988f60066755801988d2006623a8019934a006623e80199ad200665e880199e3e0066271801987ca0066474801989ae006600c83ed97920fb62a0861e803334f400cc4b30033352400cc6b300331f3c00cc57b0033167400cc7750033164c00cc3eb003334c400ccd450033358400ccbcd003318fc00ccdc70033227c00cc7d1003321f400cc89b00330d7c00cc4b7003339fc00cc8c9003300641f6c3ed08030494200c36908030eb4200c3af08032344200cdc3080321dc200c89908030d74200c4c708031004493c6bf124f0d6c493c897124f218c493cdbd124f1ddc6d9428f89920a3e2df828f82460a3e21f828e8cd32b94334c06b0cd124863e289219152248645c81d092371b2c5d343c988ea0f2658083c997920f2627d84de861b0f24186ce8b061b0c3448dcea51241006600c8ae08aeb2ba42bac927065910065798401942a10067af84018aea10061b084019cea100604b84018802246a490c16d0f4510565d28834861f2e0c38e41238992048e2df81238982048e22c812395e6048e2768123851e048e0e58123882a048e295812382460c3e027830f861e248653f84f6923721fc196490b800e0cea484caed12130b64484c475121311a4484c89512132ba4484c7e51213287c484c6351213060c484c1d51173016445cc05b056919a63348ae4912b1e44430428f8b9a0a3e14784c885ab1e3c16ac2d51625216e45c876a8ff70d74263479b95e61e6e73f879b8f361fea200caf3080339fc200c85b080121a6656886980e632aa3fdce891259132e1ae84cb9b7a132e26384cb90c6132e73c84cb912e132e45084cb86b6132a3b1c3af11a11c5e3b1886e8c7b2bac31ec7e51215149627685248c771d4c434463589be18d6274833a8c4b0d6c35f461f89d2160a2e6c1d30b9b2c5c2f244cb8d7e025a12ecbcf1955096e58c8ae082df01ac105416582de2c12010caf700430594010cadf0043008412dc61711b9008657b802182ca008656f802195da0086010825b95a6096e580825b8592096e574825b8582096e575825b8e72096e165825b95b2096e460825b970e)) (q (ReplayFast.packedGroup 6 0xc361f5830d9a620c366a5830d9abe0c363e6830d8c7e0c366e0830d90ee0c3644c830d86ba0c36263830d9cf20c36450830d9a8a0c366ad830d875e0c36468830d9b7a0c36431830d912e0c361ad830d8d7e0c3673a830d812e0c36747830d861a0d5e1ab83698aee0da61d583698a9a0da61b4862d824a18b603b862d98f218b663d862d8c5a21e631888788eaf279457b408d811a227a1a3c34715cd1b462398af6818f031c368c0db14b90e6657b839987820e661de83998da2239211ec23d07331bc41ccc7570733290c1cc40bf817e2bca0ddc1bb1233070c3d0490983be084a0b7cae502df064c0b7489f876a274a435c86b15ed22561ca8895971620ba435c91905f5211624a8ae48fab164c1f5479590e61e565bb886a8ed7270c4224391832a0e4642c83918aba0e4627d83908cbf06fc32fc1c30fc1196e573865b84c6196e361883087e72bcc1f9cdf507e712cc1f9cd4907e71acc1f9caeb07e70ff41f9cd5f07e70f1c1f9c57b07e737141f9c87d07e7226c1f9c35f07e712dc1f9c3cb07e7164c1f9c3eb07e734c41f9cd4507e7356c1f9c3c507e718fc1f9cdc107e721dc1f9c89907e70d741f9c4c707e728541f9c01307e7224c1f9c7d107e739fc1f9c8c907e70fcc32dc35b0cb71afc32dce750cb70c3432dce890cb70d5c32dcea50cb715dc32dc16d0cb70eac32dc54d0cb70da432dc1250cb701dc32dccad0cb732ac32dc65f0cb7196c3cd475796021d5e37889ac82e311540b846f78dee2b82385c7b1169d1bde02686f7809e1bde5e186f7924a2bca358cadf15ed19ae399866b95ca19ae035866a8caf2bb432bc7b7072909b61368af48b17162c159463580d618d231bc53b143518d65728635831a18d602186358c4e18d607e81d48c4f010c503461f8c2e187e0b188308c271d5c57243f7839a0fde0e583f7831e15721f7c3f707df0fbc4af400b9cfe002e579800b9926002e69e800b81ae002e0db800a8197263c065c0cb136118060b18aec8a4f2bb4293c7ef0a4f1ea441841ef83de0cea142c28502090c4e27a8526836700fc0d9c1b3039905e622a852c82e32b840b8c3e502e30f840b8c3db02e30f7c0b8c45702e314b40b8c9f102e32bd40b8c8d502e31ab40b8c83d02e3042c0b8c8a502e3013c0b8c31302e305e40b8c20502e321bc0b8c171160914b61f288e4808f010c02345258962148a28dc473145d034601f80d181a2042a01ac98f006b00d44d844b1876a12c61dd811487ab2e641eac04307ab0eec4ee41378e162cea07ccb150855005600a80f98a1e03e657680f995ee03e656e80f995ae03e658080f987aa03e657f80f9888e03e629580f98a4603e627480f981f204de5e481378bca04de0288a5a802b2bb400acaf7002b2b7400ac3d5002b2b5c00acaff002b02dc00ac3e1002b0f6c00ac3df002b04dc00a443f8c32132200acb01002b2bfc00ac447002b005421fcae5087f11f421fcbb5087f29c421fca9504150056223801595fe005621f801587ca0056223801588fe005633380158136005629580158a460056193801589d200561de801597920056579801593e2005600a8ae087ab2bfc1eac3d5096311f4258440189da14aa1eacaed07ab2bdc1eacadd07ab2b5c1eac40107ab2c041eac44707ab146c1ea4087810e130a1eac00f07ab02dc1eaca8107ab2bfc1eac4e307ab148c1eac42907ab14cc1eac53507ab0eec1eac32707ab0f543b0451b95d2146e276852a88032bb4200caf708032b74200c00f080302dc200caff08030f84200cae508032b5c200cb0108031004258caed09632bdc258cadd0963111c258cad709632c0421fc561087f14ac21fc567099110061f2840193b210065798401888e100623f840188d210064f884018cce1006295840195c21006274840197ae233a1f6c78b06810f5633886b086eb069c0e943298aba075218bcbc90b850c3e1f5830f8b260c3e1ea830f998e0c3e32b807685c311ec2b142dd824a0da216dc61705b71aac46e42b18cc20ac64e08072851f0c2428d400f801e0a3e57a8b5c84b72db4575424f95da093e355824f95ae287a0e2c1c515d908de3558020838b1aac2f6414995d605260a482b28357096c5794047841a011e3ca8047821e011e0e2879080432b5c553400f801e00860b180218042011e57b804791ba011e35581aa8043003c010c0470043008411bc237049f2bdc127cb87049f184c127c601049f2374127c447049f093c147c93d051f2ae4392424f95ee093e355824f970e093e309824f8c02093e147824f849e0ac648e82e0851f183c147cae1051f1164147c8bb051f130c147caf3051f16fc3ea423785ea003a0d5cb0103572bdc0d5c613035718040d5c8dd035703b418b4149846e0c9a091cb01024711d4091c4690c6903b60768af6808f003c023c163008d03ee15880fb80f619da076cad712ed011e46e80478042011e00780478c1e011e5708047970e011e30980478c02011e02380ed960203b617a80ed888e03b657b80ed8d5603b61f280ed862e03b612780ed88b203b645d80ed898603b657980ed8b7e2e12023caf7008f1aac023c3e5008f2b5c023c971062d003e007844680530c3c38d401995ca006623e8668801f2bb4007caf7001f1aac007c021001f183c007cae1001f184c007c601001f003c00cc0430033) (q (ReplayFast.packedGroup 6 0x1062108041808201f64c5807d868201f641280799242143a020cae70083062c020cae50083058c020c0b30083064c020cae100831644020c19100831704020caf500830f84287400195ce0006059800195fe00060008041877e01062108041922e010630b804195e601063858041809a01065a0804195d201061f1804194b201062878041889601063ff8bc880032b9c000c0b300032bfc000c0cb00032ba4000c7b100031c2c000c7e500030e54000c61700031a94000c69f00031ab4000c6db00030644000c1930003062c000c18100030654000cae100032b94000c59100031ccc000c72d00032494000c47f00032f24000c469000311ec000c3e90003171c000c43100030004020c4c300831f14020c367008312e4020c4af008325a4333400195c2000657a8001909a000630b800188b2000644e800187ca00063118001802e00060a38001803a000603c800180fa00061738001800201060268041931e01061b68041839a010602081a680031164000caf300030de4000c9c3000300040b249258e6624962238925899224964c08a9e8db72b9c36dc0b30a29032e57380cb8166032e57f80cb87c6032e49280cb8322032e0c980cb8316032e57080cb95ca032e06586db88fe1b6e5e486db88d21b6e23d86db836a1b6e57a86db821e1b6e2ec86db809a1b6e33386db87d21b6e57986db975a1b6e426892681972b9c065c9250197062c065cae50197032c36dc6db125b1ccc496caff125b143c490c3e51233115c48c46db95ce1b6e0c586db95ca1b6e0c986db95c21b6e0c886db95fe1b6e05986db87c61b6e41786db8fd61b6e58086db8db6248623f8921868224862ec892196ba2bd236dcae70db7065436dc50f0db70f9436dc6530db721c436dc4591241032e57380cb924a032e0c580cb95ca032e0c980cb95c2032e0c880cb95fe032e05980cb87c6032e30b80cb8d3e032e2c880cb8db6032e065892d88fe24b65e4892d88d224b623d892d87d224b60da892d95ea24b6426892d821e24b6026892d8cce24b6579892d975a249e4e1884281972bfc065cae7019702cc065c1910197064c065c18b01972b94065cae101971644065c72d0197143c065c3db0197032c493c17115e51b6e57386db95fe1b6e49286db83161b6e57286db83261b6e57086db81661b6e30b86db8b221b6e35286db83221b6e38e86db86821b6e36d892788fe249e493892d819624b61ed892d828e24a606d828a924f2b9c493caff124f062c493cae5124f064c493cae1124f02cc493c617124f1644493c69f124f0644493caf3124f05c4287456b87b615aa3ecc47f0fb32b9c3ecc18b0fb32b943ecc5610fb327443ecc5310fb31f64268492595ce249605985148def010c37b49218a82131248ccaf31233112c1c548f588b217aa099cae702672b94099c18b026704cc4ef48558d5621563dd883087af0f5c42ac85509a123463558b4a916f016c0e9485b90b62c02456c3bd115b111429148a3839224ca265cdc10997356c265c89b099721dc265c76309970d7c265c8990995227e0b182f4874f0aec1d3415782ae12e244ac1631621220e5ab82ae884b058c212482d95de20b243ccae710f30654229482d8a5620b63fc882d871620b651284c28ff3116443843bf877e23d2212c2c105e908565728215884a08523e7c6990a5d1ace1dd85288c7f112431fca770a550f1e35983c68037006c31f457b8d6618fa00fc01f1a9512ce00f8d48868712cc6a44125824a0d0a1e3c3c70af518fe3e7857a878b0f1431f47cd8f9a18fa3e5cae30f9701cc0a3465b8cb62bb23d7c2fb171918d631a8ae487230e4457443cf879e2b9a3c8c0e7178d027e04f8b008c972b5432545a9923a16a23b8cb5315ed18b63168ae68b1b2b5c2c6422d845a2b9a0a1c5d302851c2e3858aec8e1b2f5457347098ee22f12371c96d12c90de622c837885d3225457641b185b20ba20d1c1a303611aee35d8ae68283050457145d78c3a1f2a2acc3e50ab10ee62eb8ae681fb1ccc07ec04f01fb0ee407ec1cb01fb075407ecae101fb01ac07e46bf9d1a1afe50a8e808d07185c341c16310590c465808311948a0c4618884ae86af0d5c57344b7846212de36185e286b723e41adc33d06b70d6c1b0435f86be12da099c1330415015e1058057890e015a106c20d0d072f4c341c9e10f2118b63d583a88b1b1aac2c6c7af0b19164e57485938aba164e527833a88bf2b9422fc45f0b25171e57285c78b8e18b637187148b27171c38c458d8fde20da0fdc95b03f725640fdcb0503f707ec0ff457791462b8211bc733046d139658084e58ff21ca21f9cd3d07e7324c1f9cd6907e72b941f9cae907e7373c1f9c0d707e706dc1f9408f811e139602684e5819613960538b38898f02d446a422d830208b6116826682db22b40b6c16d098f282c75142b595ee0ad64ac82b5916e10aa0a1c06f028717640a1c14315e9024638680918e12024657080918b0e1a6a047c08f0123024415ac0b51361057e2c68ae0817b2ba405ec2b5017b0acc05ec15f01790bb657682ed8f521392172c2e505db0bb432443eb8962052a1d7c06f02950da649e836992860cb21aec3e50d050d6e441809686af062c229430d80360c363e7830d8af60c366e2830d80260c3643e830d87f20c363e8830d89660c363ba830d8b26) (ReplayFast.packedGroup 6 0x15dc127c84d08bd093611e824d8002093648e824d95fe093632984e2847b0b6c000423786ae2b920e2c12b038b2bac0e2c001038b01040e2caff038b093c0e2cb01038b14d40e2c001038b01040e2c24f038b138c0e2caff038b2b9c0e2c001038b24740e2c041038b1ecc0e2caed038b1aac0e2c1c5046f17b411bc457046f2bcc11bc44b046f0f9411bc871046f116411bcb01046f248411bc4c3046f11d411bc541046f060422941c586ae2b92095c00102570104095c7b302572d44095c16302570004095c04102571ecc095c1c502572d44095cae702572bfc095c2db025704ac11bc75d046f0bbc11bc2f5046f223c11bcae1046f2d7411bcaf5046f176411bc91d046f02cc11bc453046f098c11bc191046f060411bc195046f08c411bc299046f09c411bc079046f11a411bc3e9046f2f2411bc84d046f10c411bc22d046f227411bc3e5046f24f411bc943046f251c11bc4e3046f15d411bc147046f10a452b422d95ea08b622c822d975a08b6261822d8cce12e2095c00102570104095c7b302570714095c2db025704ac55741c595ca0d5a0d3c3e5034f0f8437e412b8e6629aa075cae501d71644075cbc10681010602080eb95da03ae0b188dc818b1764062c12b0e31010657480418002010657f804195ce010602080c5818a03ae57580eb8a7603ae07581a78302069e0ca81a7834e071616c81c5857621520d3cae9034f2b9c0d3c2250b2503ae1dc8ae8818b2ba4062c001018b1aac062c7bb018b2b9c062c453018b062c062cae5018b03ac062c55f018b2c04062c0c5034f0b640d3c855034f06c40d3c75d034f2bfc0d3c041034f0a8c0d3c193034f2b840d3c195034f06040d3c191034f10a40d3c91d034f02cc0d3c591034f2d740d3c079034f0fa40d3caf5034f05640d3c84d034f255c0d3c165034f16540d3c23d0ccd03ae00080eb8d5603ae3dd80eb95ce03ae22980eb95fe03ae02080eb832a03ae0c080eb95d203ae05980eb913e03ae42a80eb8cb603ae47f80eb960203ae42c80eb8aba03ae0b280eb89f603ae07585d0818b2b9c062caff018b0004062c041018b114c062c18b018b2b94062c193018b2b84062c191018b1eec062c6ab018b1ccc062c1c5018b08dc062c477018b20dc062cb01018b2bd4062c2cb018b23fc062c9cd018b0e44062c24d00f90106573804188a601060c5804195ca01060c9804195c201060c880418082031600080c58f76031635580c595d2031648e80c595fe031606281a78abe069e58081a780f2069e23d81a788d2069e57a81a792ae069e2ec81a7839224ca062c001018b1aac062c7bb018b2474062cae7018b062c062cae5018b064c062cae1018b0604062c191018b2bfc062c0c5034f0f240d3c47b034f11a40d3caf5034f255c0d3c5d9114503164908564817b102c05ec837017b0b2c44f4041800201063dd80418d560106573804195d2010648e804195fe01063298041808202f60c580bd832a02f657280bd8e6602f60d380bd95d602f611280bd874e02f62b280bd818a02f20d3c18b034f2b940d3c733034f06040d3c64b034f102c0d3c837034f0b2c0d3c3c90ac901f6572807d868201f6197859080832b9c020c0b30a29000657f800180020106020807d8c2e01f60b1807d80fa069e57681a795ce069e0ca81a78166069e57581a7845a069e20981a7868e069e11781a795d2069e3d881a78362069e30f81a78cb6069e48081a79602069e04f81a790a20d420b2c55d021d01f6573807d81661452020c8dd00832b9c020c0b300830004020caeb00832bfc020c04100fb01f40b2c19102cb064c0b2c18b02cb06540b2cae102cb2b940b2c98b02cb16440b2c2f502cb0d040b2cb1102cb2ba40b2c165034f11ec0d3c413034f0a5c0d3c0cb09c50596116892480fb2b9c03ec0b30a29010657380418166010657f8041800201065758041808201f60c5807d95ca01f603e816588fe059623d8165868e059657481658f62059620981658196059627181658552059614b8165920205963528b3c81970f94065c3db01970f7c065c6670f8101f6000807d95d601f6573807d816601f6020807d831601f6572807d832a01f6116807d80fa032e0658165924a2ba2065c00101972bac1a3407d800201f6575807d95fe01f61a3807d95d201f63d8807d8d8a1582020cae7008302cc28a400180020106576804182c62372000cae7000302cc000caff00030004020c16300831084020c6db00830644020c1930083062c020c18100830654020cae100832b94020c5910083010403ecae900fb1ec403ec7e500fb262c03ec34100fb249403ec46900fb11ec03ecbc900fb0fa403ecaf500fb10c403ec84d00fb01f4065c2a50197104c065c23101972764065ca6101972bcc065cb7301972c7c529407d95ce01f64c5807d82c601f6059807d8ed601f657989d880832b9c020caff00831b6c020c18b00832b94020c0010083058c020c0b30083064c020cae100831644020c19500830604020c1910083010403ec47f00fb0d0403ec81300fb137403ec89500fb2c0403ec46900fb11ec03ecbc900fb157403ecaf500fb10c403ec1cd00fb199c03ec4e100fb0f9403ec23d156d0106573804195fe010636d8041831601065728041800201060b18041816601060c9804195c201062c880418322)))) (q (q (ReplayFast.packedGroup 6 0x61e0c381a183420cea22fc19108bf062c3b644538c1a274a104c06f041308241a043a98f520ea2218c86b15e5109635c8ae888231b2423b440588ca2ba21f9c19103950f8e3ca8af2879f2c1c4a743c9938a0f264ec8af2877308e457543b78e8e0c9a020c0410b150ec654a82128003000457b43a795ea0e9e2ec89a287230c943ef409795e6025e50a809782da025e73f80979cea025e04b83919d120e4644283919d4a1e6a1b6cb5d15e90d5e33887ca86a32adc26943478a820d1e262834788d21f1218bcb01062f14d418bc2d707910c3655b84d285cf1594154c2a7042509c642d8404849f230c20241e783ce0e0a09eca4b12f904d62db814a815f0d2448f400d83a600360e5800d8106003201dc90b12f90006000803b807602be58080af95ae02be57680af82c6237201dcae700772bfc01dc0af007704d401dc03b027b11d409ec469027b111c09ec09b027b14ac09ec133027b0f3c09ec4e9027b0a8c09ec859116d00ee000803b95be00ea09ac001026b2b7409acaed026b058c46e413387b604ce29984e2815f0004057c0af02672c04099cad302672b5c099cacf0267143c099c56102672b9c099c135026721ec099c44702670654099c181164102be57380af95fe02be00080af8a1e02be2b080af826602be29880af95e602be057813d889604f6538813d8e2604f642c813d8ace04f609a813d95ba14aa057c133015f2bcc057caff015f2b9c057c561015f14c4057c56b015f0004057cad9015f1144057c3b7015f14ac057c0af027b13a409ec8590ad904ce573813395fe04ce00081338a1e04ce54581338ac204ce1f281338a6204ce099813d94e204f642c813d826a04f656e813d888e04f609e852a826b237409ac1350ad904ce57a8133800204ce56f813391ba04ce44781338266093e570824f93de27c2126c3bf0ff100ee4b98aec80170efc005cb5f14a10006573800195fe0006000800b911e002e570800b801600ee059803b86ae00ee43c803b88a600ee2cc803b95ca00ee0c8803b807609360fd824d849e0936223824d95ea0936416824d95de0936295824d8a460936499824d8bb209364a1824d846e09361f2824d854609361de824d921a09365e4824d96020936579824d82a60936239824d907a09363b2824d809e07020fdcbc103f71ccc300403b95ce00ee57f803b800200ee229803b832200ee1ab803b95ca00ee059803b882600ee447803b95c200ee005803b888e00ee577803b813600ee291803b877a00ee1dd803b95e600ee22b803b849a00ee1a0803b8bb200ee0a1803b95ea00ee01d81fb8a8a07ea126c47f0a1d036e4e680db93de2bd2050c0db014302840a2423d8c4608f60a5823d87b608f61ef875a8017185c005cae700172bfc005c00100173dfc005c4050017223c005cae100170d5c005cae5001708f4005c8dd00171a94005c69f00171ab4005c0b3001721e4005c4530017331c005c9d90017098c005c59900171644005c19100170934005cf8d001709c4005cbc100171cb4005c44700172094005cf5f001714ac005c09b0017148c005ce2d001724e4005c3bb00173c7c005c86900170a8c005cb010017230c005c95d00170ffc005c36100170aa4005cdb5001735a4005cd3d00171dd4005c7d5001712cc005c57b00173714005cae100172b94005ceab00172bd4005cae7001702cc005c5910017324c005caeb001737d4005c3fd001716f4005cd5f00171f34005cdc100172204005c89b00170d7c005c00b05cf0fcc173cdcd05cf0c34173cb2f05cf2694173c9f305cf032c48642a389d20c5a138cae704e32bfc138c00104e3223c138cae104e30d5c138cae504e3185c138c0b304e32374138c6a504e321e4138c59904e31644138c45304e30644138c24d04e3098c138c2710547111c151c52b0547026c151c52305470eec151c2a305cf2bac154c11b17110a8e27782a3888e0a8e0c882a386820a8e58382a38e3a0a8e23f82a386a60a8e3ec82a389920a8e1b3872284e3170457a424d95ca0936127824d97820932127c447049f07ec127c52b049f24d4247424d939a0d0211ec617047b1aac46e423787ca143a0e4c9d1039327a419e41c58de607161ef81c58bba071603781c58de607160a581c587b61d6a095c8870257223443840c5876213c2050c06f068101e65748079960201e64c9807989ca01e63a485f280830284020c0a5082100065578001838a00060b1800196ba00060e2800182560006575800196220006573800195fe00060e28001911e00065708001846e000657a80018bb200060008041808201e63d98079923a01e60958079847a01e60628079839201e65808079948a01e622380798fde01e6059807988a601e61318079832201e60ca8079846201e625b807980f2093635e824d8c720936234824d8ea6093627081cc83f70f840fdc47b0ac907262128aea818b2abc062c041018b2bfc062c12b018b2bac062c24d018b14d4062cb01018b2914062c429018b08f4062c237018b223c062cae1018b0004062c7b3018b2474062c733018b2404062c649018b275c062c51d018b27e4062c9f7018b27f4062c9fb018b24bc062c47f018b254c062c94d018b256c062c5ff018b11f4062c47b018b284c062caf5018b1764062c1c9018b03140fdc5b103f716ac0fdc1fb049f) (ReplayFast.packedGroup 6 0x2bec3ef44b195fe12c629184b18ed6143a189c4b106270ed435e4097812e0c4e16c831395ee0c4e57f83138a1e0c4e54583138ac20c4e57a831392020c4e47f831395d20c4e52c8313862615c656b8571960215c627685718ba215c62958571806615c602d891286272bfc189c90106272ba4189ca59062723fc189c7e706271e14189c57106272bac189caff06270f6c189c3e506272bdc189c0010627111c189c52306270c4c3d1c3bf0f470ef43d1c60d0f472bcc3d1c4550f47115c3d1ca630f471dc43d1c6170f472bec3d1c57b0f4701bc3cacae10f2b1b240b8457185b215c658385718ae21e56295879580661e5602d8912812f025c3cac80f0f2b20443cacae502391dae1f2876b877e1dae005838a812f2bfc04bc0970ed724042b0456b825a274a04bc56b012f2b9404bcaeb012f2bdc04bc553012f025c3b5c80902390fae1df83eb876a0fae1dd83eb8b1217d208ecaff023b111c08ec1ef023b148c08ec3e5023b0efc08ec6530715025e57280978ad6025e575809795ee025e2a980979c5a025e6e780979bee025e6b5809783ca025e00d80978b3a025e44980978fa2025e08e80978eea025e574809781ae025e19780978816025e35580978d4a025e6498097998e025e03b80978faa025e0928097803e025e6af80978f9a025e6e3809790fa025e44d809786be025e69e8097836e025e6a2809785ba025e6ad80978a9a025e3b180978756025e6e180979b7e025e43b809790c6025e44c8097912e025e3fd80978c4a025e73c80979142025e57b80978d5a025e35280978d3e025e57280978aa6025e7bf80979f1a025e57f8097959a025e4568097888e025e0f780978c32025e429809796ba025e33480978ac2025e78f809795e6025e291809787ca025e07a80979602025e127809795ea025e755809795c2025e3f3809788aa025e41e8097877e025e1cc809787d6025e4ae809787fe025e42180979576025e0378097812e1dae7ab876b93961dae1b0876b943a3d7a3adc5290e8f13d4229456b95d215ae16c856b95fe15ae3f5856b960e15ae580856b8ad61d1e34b87478ba21d1e019874780b61d1e465874793c214aa2decae50b7b11ec2decaf50b7b11a42dec47f0b7b1cc42dec0470b7b2b842dec6c90b7b17642dec7150b7b16f43a3c7470eb72bcc3adc91b0e311d26572874988f61d2657a874988d21d2623f87498e621d263db87498fd21d263f2874995d21d26023874995c21d2636487498bb21d262de87498e2a1d263de87498f061d2651a87498e321d1e0268747889618e238ccaf30e33245c38ccb1f09ff1b7427fcaf309ff0f5c27fc91f07c502d6223852e814f029c05ac0b509fd166e22c859b918a1302263c917098f2714263c8c5108500c616c803195d200c65838031898e00c61dd8031876a00c601889d481db111c076c52301db0ef4076caf301db0efc076caf501db11fc076c76701db011c076c63901db2c04076cae101db013c076c66701db1764076c78d01db20f4076c94301db0704076c59b01db21bc076c0ed0e331a7c1004705888e1d9a370cb3f168119b6306810a8b5b2bcc2d6cae50b5b00a42d6c83d0b5b17642d6c6dd0b5b0d042d6c5010b5b27cc2d6c7050b5b0f5c2d6c2c50b5b21bc2d6c5ad0cdb19b4370ca490dc32564370c88b11651b6e47886db8fca1b6e5c788348a732b5c29c46c595d21b1626886c594961092263c101098f131c08146bd8c1a051a2b1caff0ac711a42b1423b95d208ee19d823b8aba08ea2b1c5310ac5129e25382f68d732c0435cc7270d73280459446998cae1a66583852e8cf701bc33d457589e615d232dc12f041d192e21a864b8882162a0b4c42902d311cc0b4c48302d305a45804639839618e60e686398226157230cc44707ed18060c981d68b6316c43bf45ff88ea17fe2ae85e48bdb06440e545b18e7a11ca157c059055d16ae1f285ab87c216ae32688e688872c04221c73b08871cf4221c5f70885162e572858b952a109a2c2c3a90b0b1ce4250c0df0f0d0a262c88ae0847708ec1444415882a102a1fac42917010d6e3d3835b846a2d9a0d9c8f903670d840d9ca15036739d40d9ce8903673a940d9c16d03670d6c0d9c1b30f4500a60148ae485bf0ea457541ef95fe07be23e850e83c707cc0f741b390be1b820d0c84710dd056e0f181a0804706cc011c4c900471304011c08900471284011c02302b70b7c5814111816e0446059877a821b247c17b40238992008e26080238112008e5da80238942008e30c80239606008e1fa8022807f1cf401fc6070ed9008e01f802381d2008e011810d82b60436088810c8af7010c2bdc0a90af71a6440545778ea615de00386d483432b940d0ca950341124e26484938272124a2baca9510c1124e57284938416124e107849389262a5229fc3bd0a7d008e26080238992008e0118b488acb296457f43cd88fa2bfa0c4c1890799151623e8afe89871164260431796020c5e18b85c282af13040abc4c302af044c0ab451d808614764d9851d887a2dd228acb07083513ee29a88fa88f326cc23cc37508f3233c23cc12715c10dd60c883758d920dd641988ce801b0dd4006c00d08f311e426444f1930a1612272c73d15d111962938b0088472764211c4230935085639d82158d8e1db20d0cae50343082c0d0c4790429)) (q (ReplayFast.packedGroup 6 0x4050caeb01430284176cadf05db2b5c176c01505db2c04176c47d05db11ec176c47505db11a4176cae505db2bd4176c2ed061f2ba4187c375061f0ea4187c479061f060449142ed95ee0bb605082ed95ae0bb658082ed89da14aa050caeb014302840fcc00103f32bfc0fcc00b03f32ba40fcc7e503f32bdc0fcc7a903f320c40fcc69f03f30e540fcc73903f311fc0fcc52b03f3148c0fcc4ef03f30efc0fcc3bd03f32bcc0fccb1f03f32d740fcc47d03f311d40fcc46903f32bd40fccae503f32cec0fccb7303f316140fcc5e503f317340fcc98503f3013c0fcc66703f32b840fcc36903f3171c0fcc83d0e2d06ce23881b387ee06ce43081b381ea06ce101862281432bac050c379014303b4050c82f0143185c050c52301430ef4050ce7f014338b4050cdf501432bac050c0d701430004050caf701430474050c379014307fc050cc9301430f2c050c30f01432bfc050c00b014334f4050c4b3014306dc050cd3101433514050cd6101430f1c050c59d01431d9c050cb01014303b4050c2ed0143373c050c89301431f44050c3bb014321a4050c077014320bc050c6a50143331c050c2dd01430eb4050c3c50143371c050c87d0143226c050c35f01432324050c6ad01431a7c050caf301432c7c050cf8d01433dfc050c24f01430ffc050c95d01430efc050c52b014313cc050cf1f014302840d9cf5f03672d740d9c47d03672f240d9caf503673aac0d9cae5036735a40d9c34903670ff40d9c763036715340d9cdc303670eac0d9c877036736fc0d9c8990367218c0d9c7fb0367225c0d9c625036706cc0fcc27d03f31b2c0fcc50103f316b40fcc78b03f32b840fcc3db0af5028657b80a195d602861bc80a18002028607680a1905e028635280a183fe028607680a18a56028608e80a18016028623f80a195ee028657f80a1800202861bd80a195ca028659680a183f2028610480a189c6028631180a181421832076c00b01db2bfc076caf701db148c076c3bd01db2bcc076cb1f01db14ac076c00101db0dec076cae501db2cec076cb5d01db11a4076437b890e0dee238857486f32c1c29542e988f62d62144c3bf0513194c3b541ff8f6a07fe355883083f32bfc0fcc3e503f30f6c0fcc3e103f329640fcc60d03f32bd40fcc10b03f327bc333417584ea14da08ec3b51205002e57b800b8016047656f811d95ae04762b0811d9602047608e81758ace05d622384c8823b111c29540e98d5610c204bc7430bf5002e04b800b95ee002e57f800b8002002e287800b9516002e2b0800b953e002e1ed800b801603a657480e98f5203a61ca80e98c3e03a646b80e981d20476399811d888e0476264811d89820476295811d81360476456811d82c2047609c811d811204762b3811d8c1a04761cf811d8a1a0476285811d86fa04762a3811d86f204761d0811d803a2bea074caf701d3025c074c00101d3002c074cae901d31ea4074c83101d31ab4074c69f01d30e54074c8d701d3187c074ca8b01d32bd4074caff01d3143c074c3df01d30f6c074c3e501d32a7c074c56101d32b94074c11d01d32c04074c63501d32b84074c17501d314ec074c64b01d314ac074c52301d3026c074c72701d30ef4074c39901d31834074c32701d32bec074caf301d32534074c00301d301bc074c75701d3272c074c1f901d32824074c0e9087d05d6574817595d605d63b0817591f605d60bd817582ea07fe27781ff888e14aa0bacae902eb1ce40bac7a902eb07fc0bac42502eb05cc3c7411d95ca0476574811d8ac2047657f811d8002047629a811d8a62047627d811d95d6047608e817593c205d60bf8908823b2b9408ecae9023b14ac08ec4ef023b13a408ec425023b2a5408ec1d3023b084c08ec6ff0aed002e545800b95ea002e57f800b8a1e002e1ef800b87b6002e1f2800b953e002e2b0800b812e002e57b800b8002002e52c800b82ea002e005811d8e660476396811d888e0476264811d826e0476291811d81360476258811d915a04760b0811d877e0476306811d8c2e0476355811d8d3e0476579811d808e047614481708017025c005ca9f0017143c005c3e500172bfc005c3db00170f7c005ca8b00172bd4005ca59001705d4005caf700172b94005c00b023b13bc08ec4f5023b13b408ec723023b134c08ec60d023b0c9c08ecb01023b000c08ec473023b07e408ec819023907e600081f98c6a07e657081f98c3a07e642581f983f20ba657b82e98c3e0ba641882e98d560ba635682e992da0ba64b782e9931e0ba608582e991a60ba657982e985ee0ba615282e9941e0ba616282e991de0ba639a82e989561cda0d2c3a1034b0dec1bc400b9516002e57a800b95fe002e287800b87b6002e1f2800b95ee002e294800b931a002e295800b877e002e1da800b8732002e579800b8892002e00581a58c1a06964b781a58c2e069635581a585ee042a0bacaf702eb2bfc0bac00102eb0e540bac82f02eb0ba40bac61702eb1a7c0bac6a502eb1ab40bac75b02eb023c0bac3bf02eb0ed40bac39902eb2bcc0bac60d02eb15ec0bac32702eb25bc0bac10b02eb2b840bac00302eb013c0bac2f702eb20f40bac44902eb06940bac76702eb2c040bac47302eb18740bac78102eb1da40bac75902eb1f4c0bac38302eb13840bac1750ae301bc2b8c1ff0ae3) (q (ReplayFast.packedGroup 6 0x2bcc0d9caf703670f040d9c82103672bfc0d9c43303672c7c0d9c1b308631dc4218c47b15e906ce41081b3903e06ce3d481b395d206ce21881b395fe06ce21981b388fe06ce1f281b3903a06ce57181b382c606ce21f81b395ea06ce0d984a795ca129e3c584a7965a0d020d9cae30367058c0d9c487036510462088ae4887f2d745714433904210ce40f8433886210ce1f2850e88630ef4218caf308632bdc218c3c1086321c4218cb9f15fd105e57b841795e6105e1de841788a2105e1f28417903e105e4108417948e105e297841781ba105e54284178f62105e57384178002105e5df841791c6105e5748417892a105e570841789da105e57284179602105e4a98a2887d70eac560409795ee025e35280978782025e21480978bea025e1f580978c0a025e29e809791fa025e5758097848a025e0ec80978c9e025a1fec04d07fb2bcc1fec04307fb2b841fec83d07fb0be41fec8a507fb247c1fec279094d0e7e574839f888e0e7e3b3839f873e0ff656e8af687ef11f41fbc47b15f90eae2ee83ab8baa0eae5ad8ae4874306041d0c19507430594574439f964e2ba21cccae307330cb41ccc93f15690e3e2238766819b03343cf438388fa0e0e3608ae486fb29c442c437b95ee0dee460877086f306741bcc0710c410d6e57f835b9202138a08ec11302390c4e248831388d2132217ec2fd15c50c3e31b8aea85ff11f4154c2a90ac10bf61c2899685db2bfc176c90105db2f242b042e980022b8a157c05b13c10a6e519868e8513220c15b423f95c208fe254868483ff2be408341f98aba07e61c781f982d6106a0f9caf303e7165c0f9c59f03e70bf40f9c04f066105d657181758baa25d20a4c4470981048e16c8514823b07cc20b41138dce2a2207dce790d7d03d622381d2818b10cc06240ed95da03b634e80ed8fea20ba06ec7b70143114454640499602012613e8049852a012614d804995a62812019caf3006723141f14031800200c600580318f6e20c2011c02300632bdc018c00b00632b74018caff00630004018c50f00632a2c018c56100632a7c018c3e500630f6c018c3df00632964018caf5006300cc018c61700631aac018c80f006300c4024c3bf00930ef4024c51900930ed4024c39900930c9c024c60d009325bc024c0030093042c024c04f00931bdc024c4c900930124050c57b15c1012657980498bae012641e804988e6012643780499602012612980498a6a01262b78049865a01265758049919a05d2019c3df00670f6c019c3e500670a24019c52f006713b4019c4f500672c04019c3270067000c019c03300932534024cb330093194c1c5403387ca00ce47380338b56130a011caf70047002c011cadd00470004011c7b700472bfc011cb4d00471424011c6570047102c011c32f00470b64011c69f0047143c011c5610047008c019c3db00670f7c019ca5900672404019c7e700672b94019c03100670efc019c3bd00671464019c3b500672bcc019c03300931834024c23d0093042c024c06f0093010c3ca40318e8e14ba011c00b00472bdc011cadd00470004011c65700470b64011c7b700470cbc011cb4d00472bfc011c50f00472a2c011c56100470f6c011c3df00472964011caf500472404011c8ff0047023c011c5a900472bcc011c1790047008c018caeb006314d4018cb0100630d6c018cabb00630374018c18f00631e44018c83f006300c4024c46100931324024c6270093074c024c0830093022417f4031898e1862011caf70047002c011cadd00472bfc011c50f00470004011c7b700470cbc011ca59004716a4011cb4d00470f6c011c08f00472bcc011c17900471154011c65700471584011c90100472a2c011caf500470f7c011c2d900471424011c7eb00472c1c011c699004700c4011cb01004700cc011c3b500470124011c0f500471bdc011c23d00470184011400b8016111a00acb710065002e050800b81da002e57b800b95ae002e56f800b8002002e00a800b95fe002e00580fb88ea03ee23480fb88fa03ee57280fb960203ee29a80fb88f603ee23f80fb90a203ee09980fb89c603ee04d80fb8a5603ee29180fb924603ee19380fb87ca03ee29280fb89da03ee1de80fb847e03ee57480fb95e603ee4f880fb95c203ee4d980fb86ea03ee2e680fb87520aba076c00101db03b407dcae901f71ea407dc0a101f7002c07dc47f01f72bdc07dcaff01f707e407dc09b01f714ac07dc52301f7149407dc4ef01f70efc07dc3bd01f72bcc07dcb1f01f70ba407dc0fb0227187c089c23502270f94089c3db02270f84089c17902271834089caf502272bec089c06f02272274089c26d0227272c089c83b022720e4089cae102271214089c04302270734089c1cb0227044c36f40fb801603ee57f80fb85b203ee48080fb8fde03ee07d812281db0474076c0a101db002c076c47f01db2bdc076caff01db0004076c52301db03b40a4c14903ff07fc176c82f05db185c176c6a505db11f4176cae505db08d4176c3e505db0f6c176c3e105db2964176c6670cd908d657f823589c608d629e83128293002c0a4caff0293148c0a4c76702932c040a4c52b029313cc0a4c3bb029302840a4c11d02930b640a4c379029308d40a4c4e302930f6c0a4423591fa08d646a8235846a2f22050c00b01432bdc050caff0143) (ReplayFast.packedGroup 6 0x9de57b82778d4a09de571827784ee0d862c8836182860d862ec8361825a0d8657a836188f6143a13bc36104ef2b9c13bc61704ef206413bcaff04ef2bdc13bc6a504ef2b8c13bc82504ef1aac13bc19104ef1ccc13bcaf304ef2c0413bc82304ef203c13bc38f04ef116413bc36f04ef2bd413bc5d704ef0f1c13bc1a904ef2ba413bca4504ef00fc13bc47304ef239413bc4d304ef2ccc13bc27707971bf41a9403f807e2b9a0d4c44b035301340d4c08f035307340d4c3db035306d40d4c1a907972f2428743c78d4a0f1e57183c788960f1e02683c787ca0f1e4b483c7921a0f1e1d683c795d20f1e31c8022875b2c041d6ca45075b134c55b438f8e660e3e579838f809a0e3e225838f82ae0d863f18af2835b20640d6caff035b2b9c0d6cb01035b2ba40d6ca45035b208c0d6c80f035b1ccc0d6c5e3035b1e7c0d6c73d035b06b41b0c1bd06c32f241b0caf706c32c041b0ca4506c3112c1b0c9b506c313241b0caf506c3175c1b0c47306c323b41b0c31106c3125c2bb40f595ce03d60c080f584c203d602d80f486bf29ec04b43458306296a1a1c3e50a1d0b8657682e180160b8656e8af682ef1edc04b416d82ee05b2127c99f160108ee4a9823b92de28a20bbc5d3068905b6037816d8ba6082a090ccad024319446554097812e2bfa07dc5b3136d03b657b80ed95c603b64a380ed917603b62ee854a81bb2a5c29b4097812e03762238522812f3dfc04bc417012f2b8c04bc38f012f2b9c04bc7b5012f03bc04bce2d012f1ea404bcdcf012f36cc04bcd3d012f2ba404bc1b7012f0d0c04bccc5012f324c04bc0d7012f0f2c04bc7d5012f34c404bcd45012f358404bc3c7012f371404bc87d012f037404bcd69012f1f3404bcdc1012f21dc04bc3f1012f0d7c04bc23b012f2bdc04bc433012f004c04bc3f9012f1f4404bc3bd012f39fc04bc8c9012f0ed404bc3bb012f048404bc077012f0b7404bc3ad012f1d8c04bcdbd012f218c04bc3e7012f1fec04bcae5012f0f4404bc625012f111c04bc0fb012f39d404bce89012f3a9404bc16d012f1a9404bc3c1012f093c04bcb01012f03b404bc09702ef21c40bbc77102ef0f940bbc2e115e903b657180ed95ee03b635280ed88b603b657980ed88b203b646280ed963e03b646380ed917603b637580ed9ebe03b657a80ed81da05de41781778fe605de57b817792ba05de57981779e3e05de57181779f1a05de1ff8177889e05de517817792a605de55d81778a3e05de7ab81778d1605de342817786c205de0bb879a84770e3c11dcae704771ea411dcae90477111c3b340dd895203761c780dd95ce037606e823b95e608ee11d84a78f52129e20b84a795c6129e1e084a795ee129e35284a78866129e22384a7894e1eba254c4470a450f6656a83d987ca0f661ee83d8894f0f940cd423b871e08ee573823b8f5208ee11d84a7894e2c0211dcae9047713b411dc533047714c411dc23f04771d9c11dc52904771a5c11dc441047710d411dc3bb047708ec19344a7894e12a656b8af6812f0e3c04bcae7012f105c04bcae3012d129e1c784a795ce129e06e84a795e6129e57b84a7894e12a622c84a9888e12a64628460894f0e3c253cae7094f105c253cae3094f025c253c4470a4510ce56b8433873e2c02138cadf04e32b5c138438f871e10ce3d4843395ee10ce20b843395c610ce352843395fe10ce21884338866129e56f84a795ae129e58084a7888e129e29584a789d210fe189843f90b210fe0d9856c8867105c219cae308672bdc219c43108672bfc219c0a108672bcc219c6a50867111c219c4330f5d10c657f843187ca10c64a384318a1e10c623d8af4871f2ba41c7caff071f0e3c218caf70863105c218cae3086310c421fc3e5087f251c21fc50f087f11ec57a443195ee10c620b843195c610c63528431888e10c621984318a4610c63d789da882f03bc005438f95ee0e3e56b838f871e2c0211fc3b50fed06ce57181b3816e06ce05c823e82eb0f940bac42909c503be0d980ef95ee03be00080ef95c603be41080ef95fe03be22380ef886603be077817595d205d63d881758a4605d61de8175882e05d65798175963e05d63b8843e81df06cc077cae701df2bfc077c82101df2074077c81f01df111c077c43301df0004077cae301df2efc077c17501df2b84077c41701df10c4077c5f101df0564077c4a701df277c077c18b01df121c077c0ef1689129e23f84a78002129e57184a795ce129e57284a7832e129e31c84a781de15b2218c47f08632bdc218c3e508632d94218c87108631ebc218caf508632bcc218c5d508630394218c04d086317b41a04417888e105e2198417882e143a0bac1b302eb2bfc0bac82102eb111c0bac43302eb2bdc0bac00102eb2b8c0bac1750863143c218c5f108630564218c431094f2bcc253cb1f094f1dc421fc47b15e910c602685fe82eb06cc0bacbbf02eb2b840bacaff02eb20840bac81f02eb111c0bac43302eb2bdc0bac00102eb2b8c0bac3e502eb21c40bac41702eb2c7c0bacb6502eb2bcc0bacaf502eb01340bac3bd02eb05d4218c5d508632624080441787ca105e40f84179042105e218841688672a14577443185f610c631488708367111c0d9c7b7036706cc29143d987b210c657b8431945e10c6374843194ca0c9a0d9c3bd0367)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac048c3250e31004602e801195fe0046008809195e6024658f850e80231164008caff00231ccc008c06d00230174008c0110123112c048c6eb012328b4048c47b012311d4116405d8d4a0176571805d80960176036805d8e66017657f805d904a0176005805d8d3e0176411805d87c2017602e809186260246048820188b208063758201945a080623a822c81231a94048cae301232094048c00b0123208c048c0910403241c100c2550a590246352809195c6024641280918016024653680918096024657080918d4a0246571809195fe02461f0809195ea02462ec8091800202464128091801602462eb809187b602461f280918d92024634f80918d56024603680919032024641180918c2e02462968091810e02465798091811e0246574809181220806196820184da069a048c00301230d6401f408795c2021e57a80878bb2021e41e808793e2021e45280879292021e1028087865a021e303809080bb2b8402ecaff00bb0f8402ecaf500bb176402ec00100bb175c02ec3e500bb1b2402ec44900bb112c02ecaf300bb245c02ec8bb00bb20f402ec17900bb0f8c02ec8a500bb252402ec25500bb080402ec32d00bb181c34d404b888e012e352804b95c6012e000804b86ea012e4d9804b904a012e352804b95c6012e005804b82be012e574804b9496012e57f804b80da012e000804b9032012e0e4804b89c6012e352804b95c6012e57f804b80da012e399804b8626012e412804b9032012e000804b8016012e30b804b8162012e0af804b95d2012e525804b9366012e0e4804b8ac2012e23a804b89de012e522804b810e012e099804b8086012e355804b87be012e11a804b8306012e2df804b89be012e2c1804b809601760e6805d95c6017602e824f93ba052a11ac0430395072627c81c989f6072657581c9897e072651a84d0834f2bfc0d3c47f034f1be40d3c4fb0ac1021e24f808682bf1a940afc6ab02bf185c1e3406d904a01b630b806d8e6601b6580806d95ee01b6352806d8d5601b6571806d801601b6223806d82be01b6021806d816201b603681a7948a069e57481a7808e069e08581a78aca2432036caf700db1a94036cae300db0004036c27700db057c036c61700db02c4036c44700db26cc036c6ab00db0f1c036c37500db2ba4036c81900db203c036c38f00db2094036c6a500db2b8c036caff00db185c036c06d034f2bd40d3c8bb034f00040d3c00b034f246c0d3c6ab034f20640d3c823034f203c0d3c1a7039301bc0e4c67b0393052c0e4c3db07a9069e57181a795fe069e48b81a78002069e58081a7834e072651b81c988e607260bc8350834f2b8c0d3caff034f00040d3cb01034f1e0c0d3c1c1034f133c0d3c73b034f07240d3c80b034f2bac0d3c33d034f08d40d3c31d034d070652081c1937a2a4a0afcae102bf111c0afcaf702bf1a940afcae302bf2bfc0afc27702bf20940afc00b02bf245c0afcb0102bf208c0afc80f02bf1ccc0afc1ad02bf057c0e0c355038326f40e0cb5d03832e7c0e0caf503830bdc0e0ca5b038317940e0c05103832f240e0c023038313240e0ca9f03832ba40e0ca030e5106b62ec836c82bf2bdc0afc6a502bf2b8c0afcaff02bf1aac0afc61702bf057c0d6c1a9035b057c0d6caf7035b1a940d6cae3035b00040d6cae1035b1b240d6caff035b09dc0d6c825035b002c0d6c917035b2c040d6c823035b203c0d6cae9035b06b40e0c867038321940e0c30d03830704127c61d049f11cc127c179075906b641281ad95ee06b635281ad95c606b600581ad960206b657481ad948a06b602681ad888e06b657f81ad84ee06b648b81ad800206b634f81ad8d5606b640c81ad904606b640781ad8c2e06b639681ad8e6206b654981ad877a06b62f281ad81be06b651a81ad96ba06b65cf81ad820606b60d6824f88ce093e318824e861b219c186c8650b29057e57b815f8d4a057e571815f888e057e13b815f904a057e005815f8d3e057e40c815f9046057e407815f8e5a057e398815f82be0c36580830d95d20c36522830d95c20c3657f830d922e0c36000830d96ba0c365cf830d95ea0c3648d830d8bae0c361e5830d8c0e0c36239830d82f20c321e5cae107972bd41e5c83d079700041e5c6c9079713841e5c7d30797093c1e5c4670399093e57a824f867a093e0e486b482bf2bdc0afc6a502bf2b8c0afc00102bf2b840afc6c902bf111c0afcaff02bf09dc0afc82502bf002c0afc91702bf1a7c0afc6ab02bf2c040afc82302bf203c0afc61702bf1cb40afcb5d02bf2e7c0afcaf502bf246c0afc5d702bf20f40afc24f02bf13840afc1cd02bf072c0afc05102bf06d40afcbc902bf0d0c0afc50f02bf0be40afc17902bf0cf40afc15f08e5093e000824f95c2093e57a824f8bae093e364824f95fe093e48b824f816e093e303824f82e2093e287824f89c6093e23f824f8852093e4f8824f927a093a1e3cae3078f2bfc1e3c043078f011c1e3c0b1078f11a41e3c10b078f2964287436185f20cf213bcaf704ef2bcc13bc27706c32b841b0c6a506c32b8c1b0c0b106c10e3e574838f89e22b9a1b0c61706c31aac4ec427795e609de02682778c2e09de13b836195ee0d8635283618d560d8657183618b9e0ef213bc82504ef09dc1b0c00b06c32b8c1b0c6a515ed09de30b827795fe) (ReplayFast.packedGroup 6 0x55c05ac22d016b2c0405ac15f016b209c05ac1e3016b112c05ac0b5046b2b9c11acb2d046b1f8c11ac1f3046b2bd411ac087046b116411acaf7046b080411ac907046b244411ac163046b108411ac0b7046b096411ac89f046b0ea411ac73d046b2bac11ac369046b11cc11ac9c9058508b60af822d904e08b6399822d83c608b6225822d816a08b6573822d965a08b60f9822d95ea08b6026822d810e08b6057822d88b208b657b822d840208b60b1822d884208b605b822d913e08b61d4899484032b8c100c5dd0401057e57b815f810e057e05a815f95ce057e0af822d960208b60f1822d809a08b6225822d839a08b63f1822d95ba08b6418822d969e08b6575822d89f208b616c822d80a208b60a782ec83e7078c0f9c73303e70dbc0f9c44b03e7013405741dd95ee077657181dd95c207764f681dd8402077649f81dd95ea077619681dd934e07761b781dd8d1e07760ee81f283631ccc0d8cac703632b840d8c7e30363112c0d8c04d0363021c0d8c0af036311640d8c36f03632bd40d8caf7036317640d8cadd036308040d8c72b03631aa40d8c1b1045b187c116caff045b0004116c195045b0734116cacd045b1574116c859045b12e4116cae9045b054c116c15f045b240420d420195ee08065718201928e27b205ac733016b078c05ac7e3016b060405ac04d016b112c05ac1cd016b0f0405ac0b50403054c100caff04032164100cbc904031c4c100c1610ac1078e57981e395ee078e48b81e3888e2bba0d3cad70a4d057e5688526826f2b9c09bc3750ef5043657b810d8782043648e8b1a819b1eec04b405f8b4e017e02f81d480db1ccc036c06d068d02be0ab81ca810f004457b406d887a01b623a86ea80bb2b9c02ec19504c100d657a803585f20432008c06d00232064008c8250023185c008c6a500231aac008c69f00232b8c008c0010023002c008caff0023004401ac0b3006b037c01acb5d006b108c01acaf5006b16d401acaf3006b2b8401ac8bb006b164401ac091006b0f9401ac137006b272c01ac1a715d1004603680118d4a0046571801195fe004641280118016004600080118d56004640c80118c2e004601a801187b60046008805d816e0176058805d825a0176386805d95c20176364805d835a01763b6805d80ba021e48b808795e6021e047808795d2021e39c8087834e021e39f808795d6021e14480878a6a021e42980878ac2021e38a808788ea047202ec6a500bb2b8c02ecaff00bb00d402ec3e100bb2bd402ec00100bb004402ec0b100bb2b8402ec6c900bb02dc02ec73300bb209402ec81900bb168c02ec1ad00bb138402ec3db00bb183402ec34f00bb002c02eca3700bb0f9402ec06d00bb1a7c02ec6ab00bb208c02ec61700bb111c02ec31300bb0174043c08f010f18e4043caf3010f17bc043c08702f10176352805d95c6017657f805d80da017640c805d8022017605b805d80020176058805d95c20176364805d8eda01760d6805d806a01761ed805d8c1a0176096805d87c201761f2805d95d2017639c805d834e017639f805d95d60176144805d93e2017629a805d90a60176579805d8e2a01760b8805d818a078a008c6a500232b8c008caff002300d4008c3db00230f7c008c3e100232bd4008c3e50023004402ec06d00bb1ccc02ec82500bb002c02ec00100bb1aac02ec81900bb203c02ec61700bb04dc02ec05d015f2bac057c535015f057c057c447015f2764057caf3015f22ec057c91b015f05c4057c0cd015f199c057c2f7015f11fc057c9e7015f02bc2e140cd95d203362f280cd813a033608580cd8dbe0336066832682e32bfc0b8c4750ac1057e412815f8d4a057e571815f8016057e30b842080bb00d402ec05d026f1a9409bcae3026f2bfc09bc3db026f209409bc00b026f000409bc69f026f1aac09bc823026f185c09bc72d026f057c09bc08f026f108409bcae1026f2bcc09bc6c9026f16440b8405d8d4a0176571805d904a0176005805d8c2e0176210805d8d4a0176571805d80020176574805d80220176212805d95fe017601a805d87c2017657a805d87ca0176036805d8e660176412805d8016017640c805d888e0176189805d8096017609b805d839201762b0805d834e017623a805d8cce01763a981cc80971b64025c2e300970b3c025c131039900d6008803580da00d6352803595c600d657f8035904a00d60058035800200d634f80358d5600d640c8035901e00d630b803596ba00d6287803583de00d6271803595ea00d627c8035885200d657580358b7a00d6574803589f600d63b080358e7200d637a80358eda00d63c18035839200d61c78035816e00d61258035828e00d63308035966600d61968035884a00d657c803585c600d616780358262042a008c617002301b4008c6a500231aac008c82500232b8c008caff00230174008c011006b00d4025c0010097012c100cae104031b24100c00b04032064100c1330403138c100c08f04032ba4100ca4b039100d657f803595c600d60598035828e00d6099803480230044100c82504031a94100cae3040301b4100c05d0403012c100cae10403002c100c69f01232bcc048c00101231b24048caff01231cc4048cb5d012306b4048c50f012307bc048c4e301232bd4048c47f012313e4048c91b01231e34048c7150123)) (q (ReplayFast.packedGroup 6 0x3e4086c199021b180c174405d95fe0176089805d818e017657b805d816a0176043805d8e6601763d8805d82ee0176403805d95d20176000805d95c6017602e810d821a04c609881a987ca06a633781a9845606a621481a9928e06a657a81a988f60a2a086caf7021b2b74086c001021b2b8c086cb01021b02dc086c267021b064c086cae1021b180c086c0f903c5017605b805d8226017657f805d82ee0176063805d8f620176574805d821a0176000805d95c60176403805d95ee017656e805d816a0176043805d8e660176036805d88b20176438805d840201761f2805d8cde017657a805d88f60176538805d85160176214805d8a620176115805d80ba0cea098c73302632bdc098caff0263021c098c0c702632b74098c0b5026321c40f1411395fe044e57b81138e66044e223811381e6044e098811388f6044e0898af48263021c098caf70263031c098cadd026302d4098c87102630f94287411395ee044e063811395ba044e05a8113810e044e215811395ce044e0cc81139602044e3998113888e044e189811382ee044e23e811388ea044e0dd8113872e044e4aa8113822604c657481318b7a04c62af81318aba04c6575813183a604c627c813191520c5a089caf70227031c089cadd022702d4089c087022710ac089c1bb02270e5c089c25302271f24089cae7022721c4089c3e50227258c089c19902272c04089c7330227111c089c313022705dc089c11302630dd4098c1c909c5044e23e811388fe044e0638113816a044e1aa81138096044e5e481138386044e57081138d92044e2ec81138e2a044e089813183e604c631c8131809a04c60d4813083e705dc0f9c7a103e710940f9c79f03e71cfc0f9c2d91725070e021834483772b9c0ddc19903772c040ddc7330377111c0ddc313037705dc0ddc0c7037702d40ddc60703772b840ddc043037718e40ddcae90377070c0ddca4b0377012c0dd41c395ce070e04381c395ee070e06381c395ba070e05a81c390e2070e39981c388fa070e0cc81c39602070e22381c38626070e30381c395c2070e02181c38c72070e57481c3838607ce1f281f382ee07ce0f9823396761e0a0f9cae703e705dc0f9c77303e7072427141dd95c6077630a81dd95c207765cb81dd8e66077657b81dd818e077656e81dd810e07760ee81f388b207ce10081f395ea07ce3c9848e81e71164079419982ee066657b8199818e066656e8199816a066604381998e660666223819983c606662f5819981f206664b1819987ca06660e181998c0e06665708199808606662e6819994b606661a18199921a06660cc81f38c7226a20f1c44703c71164079cb9f01e7107c05740c7818e03ce57b80f381e6078e58081e395ae078e22381e3816a078e04381e395fe078e05081e38a46078e04d81e395e6078e1dd81e3973e078e3d781e381f2078e1f281e38006078e0e181e3837e078e19381e396f2138a063caf7018f03cc063cb01018f2b5c063c447018f025c063c0b5018f021c063caff018f0284063c523018f026c063caf3018f0eec063cb9f018f1ebc063c3c3018f0f94063c953018f078c063c50f018f138c063c47b018f2bd4063cabd018f1dc4063c369018f002c063c0c70b11078e1f281e395ce078e09b81e386ea078e11981e38eda078e23981e38006078e3a181e3864e078e57581e38a7a138a079c0f303c72bfc0f1c44703c72bdc0f1c0b503c7021c0f1c76703c702840f1c52b03c72ba40f1caf303c713a40f1c1e303e72b840f9c1f3046b0dd411acb9f046b08d4127c3a9049f2bac127c535049f138c127c3e5049f21c4127ca27049f209c17042358e6608d6223823583e608d62748235810e08d6189823590b208d623c823595ea08d6247823588f608d62b38235851608b61f2822d87c2289a0f9caf703e7021c0f9c73303e700040f9cae303e72af40f9c5d303e72bd40f9c68503e7123c0f9caff03e70f940f9c56703e711ec14540f38e6603ce22380f3816e03ce07981f38a5607ce07a81f383e608b61518afe83e72b9c0f9c0b703e706542b640f395ee03ce05a80f3810e03ce0f980f395c203ce02180f383c603ce52d80f381e203ce079822d8332248a0f9c0b703e7111c0f9c61503e7183c0f9cae303e7002c0f9caff03e7209c0f9c16303e70bd40f9c9d903e72bcc0f9c4570e49078e39981e3888e078e02181e38b9a078e3c981e394b6078e02881e38992078e5e48afe83bb1ccc05741a9937a2bca0afc94102bf2b840afc4d502bf269c14d41578992055e3f6828a821b0604086c22704cd02d605a810d812e0436086815795ea055e57f815788f6055e4fa815795e6055e48b8af6821b02d4086c177021b0004086c097021b2e84086cae7021b021c086c733021b2bdc086cae3021b1774086c3c1021b245c086c907021b2444086caf3021b0134086c44b021b1f8c086cac7021b02bc086c191021b11640ee40b5878202d60f180b5889602d629180b58e6602d60f180b5889602d602680b5821a02d61e080b583e602d657a80b58fc602d605a815795d2055e0ab815f810e057e22c815f95ee057e56e815f8402057e026815f8896057e0e6815f836a057e3f1815f80a2057e57f815f9792057e0d4815f967e057e5a0815f94b2143a05ac733016b078c05ac7e3016b112c05ac04d016b) (q (ReplayFast.packedGroup 6 0xc60368031816200c60bb803180ba00c63b68031806201fe16c807f8e9201fe575807f847201fe27c807f90a201fe159807f89c601fe33b807f84b601fe1ce807f813e01fe22b807f825e01fe03f80f397ae06aa018c001006305dc018c03101e7187c079c89f01e71374079c2c101e70b7c574406d816201b6079806d88d20242032c04700cb2c04032c73300cb0004032caff00cb05dc032c05d00cb2bdc032c0c700cb2b74032c0b500cb021c032c6c900cb2d74032c1ad00cb2bd4032c4e100cb24cc032c5d700cb0244032c47f00cb11d4032c46900cb0194036c4d700db03d4036c0b300db2dd4036c18100db2164036c10f00db0594036c06d01f3150407cc1bd01f3054c07cc45901f325ac07cc39301f309b419640f5800203d636480f58e6603d60bb80f595fe03d602e80f5835a03d604380f5816a03d657b80f5818e03d656e80f5808e03d658080f5812203d623e80f588fe03d638a80f588ea03d638680f58eda03d608e80f581ea03e657580f9847203e627c80f996d603e612d80f985b200c207ac00101eb05dc07ac76d01eb0ea407ac7bd01eb2ba407ac03101eb157c44f40658002019636480658e6601960bb806595fe019602e8065835a01960438065816a019657b8065818e019656e8065808e019658080658122019623e806588fe019638a806588ea019603280f58e1a03d63b680f5823a03d63a180f58efa1d52048caf70123143c048c343123101960598065808e019658080658002019657f806582ee019602e80658d9201965ae806595ea01960d6806589c2019657b8065818e019656e8065816a0196043806588ea0196234806596ea01960c0806590b201961d0806580da01961aa80658e7a019622c80658f0e01964388065946a01961f2806586b612b2023caf7008f031c023cadd008f02d4023c087008f2bfc023c0f5008f0194023caf3008f115c023c047012302cc048cb5d0123138c048caf5012324cc048c99d0123254c048c50f01230564048c0f3012302441b440f383261472048caf70123021c048c0c701232b74048c0b5012303d4048c09101e72d74079caf501e724cc079c95b01e70194079caf301e70ad4079c05d01e72b84079c6c901e7161c07940478122011e07a804780ba011e02380f9808603e657080f98d9203e60d680f989c203e65ae8af4808f011c22340f395c203ce0d6869a808f0244023caff008f2bdc023c0c7008f2b74023c0b5008f03d4023c087008f0194023caf3008f115c023c177008f0174023cb2d008f072c023c1cd008f1db4023c77b008f28dc023c04701e72b84079c11301e72ebc079cb5d15e9011e048804795fe011e57b8047818e011e56e8047816a011e07a8047810e011e032804795e6011e22b80478e66011e0798047921a011e2158047808e03e6272847280cb03d4032c09100cb2bfc032c08700cb2bdc032c17700cb0174032c0c700cb2b74032c0b500cb1ccc032c04d00cb112c032cb2d00cb0434032c76d00cb1dec032ca3700cb019407cc0af01f303cc07cc37701f310ac07cc3e501f311cc07cc90d01f31cf407c4065818e0196048806580ba01960bb8065810e019657b80658e6601962258065965a019605a806595fe019607a80658fc6019608680658ef6019651b8065809a019656e806595c201960d68065826201961f28065845a01961ed806590e20196471806586ee01964b8806595ea019645a806592b6019600180658b0e01961d980648263112c098c1cd026305dc098c11302632ebc098cb5d15e9044e0288113807e044e5748113836a044e5e4850e821b112c086c04d021b0734086c7e3021b05dc086caf7021b2b74086c195021b02bc086c0f3021b2d74086c377021b10ac086caf5021b0f94086c93d021b250c086c343021b2434086c639021b1d4c086cae9021b1fbc086ca45090903d604380f580ba03d607a810d8d0a043657b810d957a043657f810d95ea043623d844e81f3011c57440f5810e03d602e80f595ee03d655e80f5812203d657f80f595ea03d623d80f595c603d62e980f595c203d605a80f5818e03d638380f582ee03d607a80f9946e03e62ac80f982ee03e657b80f995ba03e647180f98d1603e64a980f992e203e655a80f9890603e60f080f995d603e63b680f98bd203e60c980f984d203e635b84b681eb017407ac77b01eb111c4d9409195fe0246043809180ba024657b80918002024655e809195ea0246571809188f602465df809195c202462e9809186861a1202ecaff00bb044c02ecaf700bb031c02ecadd00bb02d402ec08700bb1ccc02ec05d0123111c048c9b301232b84048c0f901232c04048c0f3012310ac048c87101230f94048c0f501230004048c00f0123181c048c39701232554048c091021b0ef40d840f5810e03d657b80f5818e03d656e80f5816a03d639980f595fe03d622380f5822603d607c80f5960203d607980f590e203d61f280f5885603d613580f5862603d64d980f595c203d605b80f595c603d610080f583ba03d64d380f595ea03d612980f588f603d64da80f594e203d60ab80f586fa03d657980f581ea043619d810d809e04360d0836a81f3044c07ccaf701f3111c07cc9b301f32b8407ccaff01f31ccc07cc0f301f32bfc07ccaf701f3031c07ccadd01f302d407cc08701f3) (ReplayFast.packedGroup 6 0x12e0258075832201d64678075888e01d6575807595d201d6000807582c601d646e807585ea01d60778075809a01d61ba8075808601d6579807595ca01d603a815995c2056623e815995ea05663698159907a05660ec815982b209f645f88428213012c084c10904fb058c46e410995d20426000810995d60426084827d84fe09f614a827d86ea07660c881d995d6076600081d995ca07663a581d988fa07664be81d991f61582084cae902130004084c1d9021309f4084ca4b0213042421241d98002076621781d9905607663228ae082130644084c6d50213074c223404b8322012e000804b95d2012e575804b8e72012e576804b95ee012e3f2804b8352012e005804b8562012e170804b872a012e57f804b8062012e420804b95ca012e57a804b88fa012e334804b8426012e388804b95c2012e363804b8da6012e11b804b953e012e31e804b8ec2012e3ef804b968e012e084804b8dde012e4be804b9496012e16a804b884a012e02581d994ea07660ec82cf92f2096612c81d0856b2b7c57b42b395fe0ace1f082b388de0ace18482b3864e0ace4f0809a85630b84158c70b001500de0178037813a00de01b810a85471f94495429b809a0a6e5d586f685130f84144c64d15ed04360868277871a2bca096c12d15fd056e0ad8ae484db06a436d426b82ee1612115c22b15d909861d48ae683e707cc57641dd8352077208ec21b02390976576825d819a0976355840a84b72bfc12dc429074904b6096870e81970f84065425987fa2bd2127c6e509fd06ce05981b281e701ac07940ad815a2b8a11dc967047508f605b8356847308f4571405780ae2b92091c7eb024508d61bc8ae484672b7457b422b806214e210ac21515cd082648e88aa826704cc57f41f395ba21520eec03114d5073e0718790839305dc5d941c3883a00020dec65d056106ee30b867a812711fc104408d812602320b7c03102dd06c62678ae6835b2ef457f41ab85c21032005c00b15d9047610e811c83531ec404b41a19742025a0ccc8c115ed0656576819582ee13f20c0c3bd0a4505661678159859a17f20a1c1430f11055e16581578fd60bca01dc1e900750516000814595c605165df814593be05165708145816e05160b686848263112424a41218c2e04861df81218c86040208ec25d023b0484571400f8c16003e0078ae2822b175c57a4113888a044e22c80c3944228b2056cafb015b030c056c0ad02270454089c3db02890436058853e81f32bdc07cc9170f5d03d657680f585920bca01dc1df007503ce03780f380e203ce17e8af4818f2bfc063c47d018f145c2d740b580721a9a04fcadd15ed021e2dc84f680ff29bc032c61515cd01765388ab2808f00c4023c05d008f20dc023c04700cb2b7457b40478062011e02e8047906e011e57f804780ca011e22380478a56011e57b804795be011e56b80478866011e580804780fe011e0238087977a021e575808786ea0ea2023c031008f0174023c835008f0194023c837008f111c023c52b008f2bdc023cadf008f2b5c023cb01008f01fc023caff008f0c4c023c433008f13bc023c47f008f11ec023c475008f2bd4023cabd008f011c043c725010f15e4043ca19010f0f94043c797010f1d4c043c667010f073c3b6407f95fe01fe223807f862601fe274807f90b201fe03f808788f6021e23c8af480ff2c3c43d406595fe019657b806595ce0196018806580ba01960008065906e019655e806595be019656b806595ea01965808065888e019623d806594e20196227843e80bf06443cc405d8062017602e805f882a017e580805f8816017e16c805f808e017e571805f873e017e57f805f9202017e57b805f8862017e2b0805f87ee1a1202ec2d900bb011c02ecaff00bb205c02ecaf700bb2af402ecaf500bb11ec02ecae300bb111c02ec44f00bb1a1402ec5d300bb2b8402ec38700bb1ebc02ec91715dd011e0188047913e011e170840a8063021c018c05d00632bdc018c031008f2af4023caf5008f011c02fc47b15fd011e032804795ce011e043804780ba011e57b80478062011e55e804795ea011e023805f9602017e063805f95ba017e05a805f8e66017e03f805f8686017e1be805f95ee017e55e805f95ea017e571805f90e2017e342805f8716017e4d7805f88b2017e2e9805f887a017e3e2805f95c2017e021805e80ff2bdc03fcadd00ff11ac03fc45900ff21c403fc3e50ac50196023806596020196399806595fe0196032807f8626111a032c06500ff1ccc03fc08700ff2bdc03fc05d00ff00c403fcaff00ff011c03fcb0100ff2af403fcaf500ff11ec03fca7100ff2f5c03fcae100ff0d0c5134065810e019657b806580ba0196018806595fe019655e806595ea019623d806580ca01fe021807f95c201fe2278a2680db05dc036c55d0c7501960e5844680632bdc018c0c700632b74018c0b50063021c018c73300632bfc018c09100630004018caff006311a4018c47500630194018cae10063010c018c04700632c04018caf70063031c018cadd006302d4018c087006300c4036c19100db1bd4036c32900db2ba4036c4fb00db138c036c45700db1f8c5794031800200c657f80318e6600c6234803188ea00c623e8031810e00c605a803195ee00c6063803195ba00c60238031960200c6032803195c2)))) (q (q (ReplayFast.packedGroup 6 0x2bac043ca4b010f021c21240c18022030656d80c18076030600080c195d6030626880c18d8a03064dc8087863e021e5cd8a3080bb2bfc02ec00100bb00ec02ecae900bb1eb402ec01100bb012c02ecaeb00bb2b9402ec0db00bb134402eca4b00bb26e402ecbc100bb237402ecadb00bb0174043c0b3010f01f4570405d81820176000805d8f5a01763f2805d95b60176021805d8e1201760ee805d82422a4a01dcae90077000401dc7ad0077004401dcaff0077012c01dcaeb00771ce401dca350077237401dcadb007706c401dc05d00771e1c01dc109007702cc01dc1dd0077036c01dc031007719e401dc03b010f01f4043c341010f2b84043c06f010f04d40dd407995fe01e61f08b1c80bb2b9402ec00100bb28d402ecae900bb1eb402ec04b00bb2bac02ec73900bb1e1c02ec03b00bb185402ec63515c100ee000803b946a00ee574803b8f5a00ee025803b95d600ee088803b836200ee008803b937e00ee57f803b828200ee57a803b894a00ee4f5803b95c200ee48a803b91c200ee331803b95e600ee182803b809a1362008caff0023012c008c00100232ba4008caeb00231ce4008c07900232bb4008caf700230564008c7e5002306a4008c00b00230ac4008c2e100230e54008c01100772b9401dc47d007700ec02ec1b100bb05bc02eca9f00bb2b8402ec7df00bb14dc02ec61d00bb2dfc02ec16900bb077c02ec08700bb001c02e408795fe021e03c808795da021e57b808795d6021e170808795d2021e0d480878fca021e1ca80878562021e00880878076021e02580878362021e572808788fa021e0008087953e021e00580878e72021e0b480878fbe021e09e808682d32b940b4c47d0e9d021e574808795d6021e03c808795da021e3f280878002021e39c808795fe021e17080878352021e1ca808795ee021e15880878022021e572808788fa021e02580878076021e0d88087953e021e3ef80878a6e021e0bd808783ee021e0ac808782de021e57080878c3a021e37880878ac2021e0f7808791ae021e05b80878282021e57a80878d3e021e35680878016021e21280878f1e021e0b9808782d2021e5828087916a021e210852c80772ba401dc07900772bb401dc1a900772bac01dc2e10077000401dcaf700771f9401dc8d700772bfc01dc04b0077056401dc0b700770e5401dc2b10077004401dcae50077050401dc47d0077002c01dc7390077092c01dca350077156401dca9f0077158401dc50f00771bc401dc7df007714dc01dc3fb00770f7c01dc1bd007714c401dc14b007701bc01dca7100772a5401dc213007723dc01dc03b010f1bbc043c6ed010f10f4043ca4b010f1304043ca75010f116412c4079800201e603c808782ee237203ccae900f32bac03ccaff00f30a8c03cc079010f2d74043c0870467092c119c0010467003c119c0b704671ce4119c89f04672374119c295046700c4119cae504671914119c47d046707bc119cae104672a7c119c56104670f7c119c3db046709f4119c615046708cc167c14b03490a565ae829595ea0a560258295852a0b3e0f782cf8a1e0b3e57282cf88fe0fb214acaff052b000414ac087052b003c14ac89f052b2ba414acaeb052b0a8c14ac079052b2d7414ac24b052b02dc14ac04b052b1ce414ac3df052b0f6c14ac27d052b09fc14aca9f052b158414ac537052b19c414ac14b052b0694119c233148d09fe23f827f88fa09fe1c1827f875e0d0213ecaf704fb0f6c13ec3df04fb0f9413ec8dd04fb2bac13ec00104fb06f413ec9dd04fb1d8413eca9f04fb0d4c13ec47d04fb199c5724079800201e60438079801e01e605b807995fe01e6025807980f209f623f827d88fa09f623d827d95ca09f646e827d806209f6360827d812609f61a0827d95ee09f60a5827d8c4609f61ae827d8cce09f6069827d87be277203cc00100f3021c03cc00f00f302dc03ccaff00f32ba403ccaeb00f31ce403cc07904fb0a8c13ec2f504fb143c13ecb5d04fb2a7c13ec56104fb2b0c13ec85704fb0f7c13ec3db04fb14dc13ec07304fb19c413ec14b034b21ec0d2c481034b15bc0d2c161034b02240d2c01d034901e60008079810e01e60078079816e01e657f8079809601e6574807995d601e639c807985de01e644f807991ba01e60d88079813e01e63ae807996ba01e62878079953e01e62b0807995ea01e61ef807987b601e63ef8079846601e65798079888e01e648a807980f21322119c7130467263c119c56f0467036458040798ade01e65438079863e01e2043c08711b90766250876c810f012c043c001010f2ba4043caeb010f1ce4043c0ef010f0984043c26b010f1e1c043c1d9010f011c043caff010f2d74043caf5010f2b94043c47d010f0bd4043caf7010f1584043c999010f08cc043cad7010f2b84043cac3010f2c04043cb61010f2bcc043c569010f14c4043c81b010f20f4043c63f010f061404341d995fe07665ae81d995ea076657481d995d607663f281d981de076600081d98e72076659e81d983ba076657281d988fa07662ac81d995ee076654f81d98ac2076629b81d983b209f622384b083b326740ecca3703b32bcc0eccb7f03b315bc5d1415980020566576815984d60ac2084c7ab0213003c3c34075801e18b2025caff00970424025c4470097012c03ac3bf0a45) (ReplayFast.packedGroup 6 0x1b6043806d95ea01b65cd806d809601b6000806d95d201b6575806d8e7201b6005806d854601b601c806d90ae01b6060806d849601b6479806d948e01b6579806d822201b6084806d87ca01b62ac806d82ea01b6340806d828e01b6243806d88e201b629b806d8c4601b6282806d80e601b6101806d80da045e1dd811783aa045e5dd8117809e0942084cae902132bac084c011021300ec084c00b02132bfc084c8f302130ad4084c0270213092c084c85702130a8c084c08702132bd4084cb9b02130004084c7390213042408bc8a5022f227408bc47f022f27ac08bc9c7022f143c08bcaf7022f0e8c08bc7df022f14dc08bc6f1022f0f7c08bca3f022f05f408bc671022f09e408bc073022f0dfc08bc32d022f18bc08bc665022f25542964111907a044641f811195c2044603589e282132ba4084caff0213009c084c24b0213021c084c06f021319fc084c623021309f40a5410786420e42060c00101831ce4060c0390183215c060c76d0183030404ac09511b9030600080c18e7203063b680c183b2030601c8079810e01e657a807995fe01e646e8079831601e615a807984d201e60ee8079847201e626d807980de01e627080798eca01e615781ca807302dc01cc0b30ed9009e02580278002009e574802795d6009e39c80278f06009e574802795d6009e025802780f2009e57f80278076009e00880278002009e39c80278386009e060802790ae009e00580278f0e009e1518027804e00e62f88039885200e629b80398ce200e611e8039828e00e61a680398d6600e61dd80398a0a00e627781fe804f2bac013caff004f0a8c013c001004f2bd4013cb9b004f1ce4013c3e5004f0f7c013c3db004f2bdc013c327004f00e4013c107004f1854013c67f004f19c4013cae1004f14dc013c19d004f14fc013c353004f09a4013caf3004f2274013c03d004f20fc013410795fe041e11c8107831609a201cc06f007301ac01ccae1007300e4083c18b04d100e657a80398072041e3e08107931e041e0838109809e04265798109877e04264e58109907a04263ae8109942e13da060c0010183012c060cae901832bac060c739021100ee008803b809600ee574803b95d600ee01d80c180ba030603c80c195ea030608880c195d2030602580c18262030601d80c18022030609580c195fe03060cc80c1800203063d680c195d6030639c80c1838603063c380c1821203063ef80c18fc2030632f80c18852030613d80c189c6030657b80c195b2030659980c18182045e10c8117822e04d6522813587922a4a095c00102572ba4095caeb02571ce4095c7ad0257178c095c78f02572934095c011025704c4095c03b0257012c095c7e102570004095caeb02571ce4095c7df022f2c0408bcaff022f066408bc001022f1eb408bcaeb022f1ce408bc1c3022f10a408bc27b022f1e1c08bc65f022f19c408bc05d022f05d408bc353022f138c08bc32d022f050408bc3df022f088c08bc61d022f091c08bcaf7022f2b8408bc89d022f229c08bcad9022f01ac08bc12b022f0c8408bc52d022f052c08bc1eb022f096c08bc205022f045c09ac3ef154104c601d813195d204c600081318f5a04c6008813195fe04c6025813195d604c639c8131946e04c602e8131810e04c657a813191ba04c63f2813195b604c647d81318fbe04c63f08131833204c6271813184f604c606081318f1e04c6526813194be04c619681318ca604c60df826a81832bdc060c4830183071c060cb330a590176572805d81b601765e0871a80772ba401dc00100771eb401dc01100772bfc01dc04b00772bac01dc739007700ec02ec05d01830304098cae502631344098c76d0263292c098c9b9026302dc098c8dd02632b6c098c425026300c4098c0db02630774098c31f02630d04098c1bb02630a2451840c180ba030657480c18096030657580c1818204c60d888dc81832ba4060caeb01830444060c01101830304098cadb11b904463f2811185462bb2060caeb01830004060cae901831ce4060c04b01831eb4060c03b01830174060ca370183021c060caf501830304088ca4d0223292c088ca5f02230d94088c01102232bac088c0b702230664088c8dd02230444098c1bf026319c4098c32d02631984098c275026314b40a341118002044657f811195d2044657581118e7204463b081118646044655b8111867a0446296811183e20446139848881832bac060c00101832ba4060c7390183012c060c01101831eb4060c05d01832bfc060c78f01830304088c8dd02230444098c761026311f454f41118002044605b8111810e044657a81118332044651b8111890604460f7811196aa14b2060c26111b9021e0cf8afe80bb0174043c011010f2374043c18b010f01e4043caf5010f0664043cae9010f2bac043c7e5010f021c060caf7018307cc060c29b0183173c060c5210395021e57f808780ba021e04380c18022030646e80c18166030656d80c1904a03060f780c195ee03062108652810f2374043c05d010f0044043c08701832714060c13115e5021e57f80878022021e02e808780f2021e57a808795d2021e57580878fca021e000808795b6021e3d68087872a021e3ae80878182021e01d8087810e04464be811188fa1d3a043c011010f2b6c043c03b010f2ba4043c001010f)) (q (ReplayFast.packedGroup 6 0xe5402bc83700af234402bc78300af108c02bc11f00af1cec02bcaf300af046c02bc91f00af0b9402bc30700af01f402bc02500af0f54570400995d200265808009948a002600080098f5a0026025800980ba00260368009952600262248009807a0026313800995c2002600480578062015e09b8057965a015e341805791a2015e01f80578f06015e21180578c3a015e23980578e76015e57980578622247a004cae900132c04004ca4500130004004c7ad0013012c004c05d001301b4004ca9300131124004c62700132b84004c00900af2bfc02bc47d00af132402bc03d00af004402bc07900af015c03ac61d00e901e6224807995d201e652280798f5a01e60038079893a01e624b8079940201e60268079952a01e6579807983a601e6233891e80eb2ba403acb0100eb291403ac00100eb1eb403ac4af00eb015c03ac98508e501b6574806d800201b63d6806d8c3e108202ecaff00bb00f402ecae900bb2c0402eca4500bb000402ec7ad00bb02dc02ecb3f00bb02c402ecae100bb168c02ecae500bb0174036ca9300db0efc036c91d00db241c036c91700db2444036c5a900db2bcc036c0e100db1144036c49b00db0fcc036c17f00db063c036c77f00db1cf4036cb3300db0014036c4bb00db1834036c36700db028c036cba300db2bd4036c4a508850176574805d800201763d6805d809601762d1805d95ca0176058805d95c2017605b805d95fe017601e805d96020176522805d80220176224805d8012017623e805d8992017602b805d94020176162805d800e017624e805d892e0176415805d809e01762c5805d82b6017654a805d909e073a02bcaff00af2b9402bc47d00af2c0402bcae900af000402bc7ad00af004402bc4af00af0fd402bc64900af05c402bcaa300af0c0c02bcaf500af064402bc5d70b610026224800995d200265808009948a00263d680098b0200264df8009937200265e18009938a002623380098396002657980098bee002619e800982fe00260c78009877a002625780098976002600480578676015e36f805782aa015e2428057866a0452025caed0097058c46e403d807a012e576804b82c6237201ecae9007b2c0401eca45007b000401ec7ad007b00f4025ca9300972ba4025c00100971eb4025c011009702cc025c04b00af112402bcaff00af26cc02bcae100af015c02ecae500bb1b2402ec39500bb01f44c540578892015e4d9805795c2015e00880578166015e3bb805795fe015e57480579602015e52280578002015e3d68057810e015e0c58057892a015e57a805784d2015e0e9805795e6015e45d80578e7e015e4e7805788ce015e48f80578ea2015e18e805785ca015e3c682a880972bfc025c03100972b94025c18b00970bfc134403d816600f648b803d884200f6579803d8d0600f6228803d80622112003c49d000f125c003c58b000f2a54003c007007b074401ec4670be500ee14d8af4805f01ac056402788fe009e5c18a9880230044013c617004f2ba4013caeb004f058c158401180020046008802782ee2372012c06f004b0534012c14b004b0f84226401180020046574801195d6004639c801180960046013801195ca004602e8011801e00460ec801180ea004602b801195e60046008802595fe009601d802581b600965e0802586820096037802580720096075802586ba0096570802583260096021802584d200960178025804a00f657b803d90d600f6040803d807a01b6569806d848601b6580806d849201b6099806d863201b6159806d95ea01b6379806d838a01b61ef806d813601b6220831480bb009c02ecae500bb2bfc02ec00100bb2bac02ec01100bb012c02ecae900bb1ce402ec0db00bb2f0402ec34100bb01bc02ec03900bb03ac02ecae100bb01b402ec67f00bb01743c3406d829601b6311806d81a60f5202ecaff00bb00ec02ec00100bb2bac02ec02700bb2b9402ec00b00bb004402ec04b00bb2ba402ec73900bb036c02ec05700bb2bcc02ec03900bb03ac02ecae100bb2f0402ec34100bb0d7402ec2a300bb0174036c6e500db1b74036c1d900db01b403cc22100f328ec03cc24100f30cf403cc9bb00f30b5403cc10d00f323a403cc4f700f321cc03cc1ed00f306bc1eb406d800201b6574806d95d601b639c806d804e01b6572806d809601b63b6806d83b201b657f806d807601b6005806d802201b606d806d80ae01b601c806d81d601b6570806d978201b61a0806d86ba01b642b806d80de01b6151806d80ba01b6372806d8dba01b60368079867a01e616a8079832601e6021807984d201e6085807995ee01e611c8079819601e63198079956e22c2036caf300db0004036c2b900db0a94036c04300db173c036c3bf00db0eec036c2fb00db1ba4036caf700db2b4c036c2f100db2314036cb0100db23a4036c87300db04cc036c40300db094c1db40578076291a013cae9004f2bac013c04b004f0004013c06d004f003c013c03b004f009c02bc01100af1ce402bc03900af076402bc00100af01d402bc00f00af056402bcaff00af0a8c02bc08700af2bd402bc09500af237402bc18b00af291c02bc2b500af01e402bcb4b00af09a402bcaf300af077402bc09b00af03f402bc11100af18d402bc43500af165402bc06f00ad01b6008806d807601b657f806d804e) (q (ReplayFast.packedGroup 6 0x34e14480d387b6034e1f280d38102034e03980d395ee034e0b180d381a6036e14d80db8b52036e4eb810281a72bdc069c16301a708fc069c37101a703a422940818092020623e8ae480e70f7c33a403f826a00fe025803f960200fe0b1803f807e01ce1df807395ee01ce569807380e6020604080d391ba275a040c049010311f45724073826a01ce0258073960201ce01f8073807601ce024807395ca01ce165807382c601ce31a807395c201ce23e807395d601ce57b807395a601ce1da8073877601ce0398081877e0206008808195ca020600080818102034e30680d3810e034e28780d3953e034e1a180d395ea034e09780d38fb6034e04680d38416034e10780d38c3a034e0a080d3831e106201fc03b007f004401fc135007f012c01fcb01007f058c01fc03f01a723cc069cad501a7034c06dcaf701b708244eb40d38102034e28780d387be15aa040c3db125100fe024803f88fa2b9201dc1350077012c01dc03b007f2bdc01fc3bf007f058c01fc049007f020401fc03f01a72b94069c3e101a7122c069c61301a70a74145403b8076034e09a80d38096034e58080d382c6034e02480d395ca034e47980d395aa034e15d80d395d2034e16580d38002034e23e80d3888e034e32280d394d2034e57080d381a6036e57a80db8bce036e07080db894a2c6a069c3e101a7144c069c29d0c2500ee000803b826a00ee15d803b95d200ee39d803b854200ee140803b82c600ee024803b95ca00ee040803b809600ee580803b859600ee069803b94ea00ee223803b839a00ee026803b95e600ee2a4803b8a4600ee043803b80762bda069c4ef01a72914294408181de2372012c1430049012606d804982c6012646e8049826a0126025804996020126077804996ba012657a804983320126040804980922bda040caf501032b54040c00101030dd4040c1fb010302c4040c5a3010300e4040cae101031764040c41101031c7c040c47d010307bc040c1f501031564040c3db0103034c040c3a701031834040c40f1775012609a8049859601260258049960201260b1804991ba012656a8049800201260e4804985b60126077804983f6012642e804996ba0126040804987ca0126333804982160126090804994b2012602480108103058c040c13501032374040c00101030dd4040cb5d01032bd4040c081028f188c0a3c147029f11f40a7c663029f0a2c0a7cae1029f0a7c0a7caeb029f058c0a7c8dd029f00040a7c411029f021c0a7c163029f23740a7c1fb029f00040a7c375029f17640a7c71f029f1b740a7c411029f11f40a7c199029f04d40a7c2cb029f012c0a7cb01029f2b540a7c1c9029f24c40a7c429029f03bc0a7c0d3029f28440a7ca67029f1c8c0a7c63f029f0b340a7c423029f236c26840d39462034e2fb80d3909a034e2ac889c809304d4024c04b007f058c01fc8dd007f04d401fcb01007f2bd401fc133007f053c01fc1af007f00fc024c47f009311f4024cae5009307ec024c341009311dc024c0d315c100fe580803f826a00fe0b1803f91ba00fe57a803f829e00fe0d7803f826600fe15d803f95d200fe165803f95a600fe460803f868600fe54f803f8ac200fe2f5803f91ca00fe024803f853e00fe14e803f807e06f64f781bd837a06fe57081bf874e06fe57981bf888a06fe0c081bf87ea06fe4ec81bf816e06fe0568362837b02c40dec663029500fe4a6803f92a600fe574803f95ea00fe460803f800200fe3a5803f8dae00fe107803f95c200fe037803f837a00fe06f803f807e06fe23981bf849606fe0a081bf909606fe10a8360837b2b940dec18b100506be09a81af800206be0c881af86ea06be57281af8e9606be23e8b68829f0aec0a7cae9029f2b4c0a7c14f035f0b6c0d7cae5035f194c0d7c47d0a1d067e25188ea82fb111c2cd417b8f9a05ee5e583c4811b02340bdc9d302f70c9c0bdc3bf02f701740bdc00302f71b44472417595ce05d60d9856c82e71b540ea4171905e05c6077883682df2bb40b7c2c105e505a61b9887082b72bfc0adc5350ac10566155865a82ab06a40aacae902ab08943904141909205020a7c0310b19053657f814d8b1e053629e814d95c605363608560828328ec469413d963a2bd209bc00f026f000409bcae3026f02dc09bc609161504d60b182f482671ac41bd41318d760c9a03fc19100ff063403fc18b00ff01fc570412b88b204ae57f812b8c2e04ae2ac8870822f156408bca37022f1a2c08bc48311c501b62ae806d95d201b616c806d920201b63f7806d917201b208acaed022b2b5c35741118096227a086c04f0f31042612e8af681fb012c17840eb8e8a0ee2070c4291009034e03780d395c6034e5dc80d38162034e2db802481971c74065c3070fb903061da80c189d614ba059c30901670f741cd40ad816602b634989ae8147027457d4095870e2bd2040c47701031704040cb9501032b84040c06f177101f6573807d801e1dea03ac5df15fd01b62ae806d867601b6574806d9202053a02ec3bd04ed015e58080578afa015e4b580578a6a2c22025c2c900970b04008403d95da00f601884e680130174004c04b00132bfc004c03d00132ba4004cb0100132914004c00100131eb4004c011001301b4004ca9300131124004c00900af2b9402bc03100af2cb402bc68300af) (ReplayFast.packedGroup 6 0x1260bb822a802f000400bc801002d007623f801d80320076580801d803a01265768049808201263f7804995d2008a00ec01d009303bc024c16311b9007600e8049809201f6574801788fe005e00c80179602005e57f80178002005e01d801790f6005e2408017888e005e04480178102005e575801782ae005e0848017813e005e018801782c6005e09a8017965a005e4c58017817a005e0428017858e005e00b807d946a01f6530807d953e01f64f4807d8e4601f625187b8802f006400bcb01002f2bfc00bc001002f168c00bc783002f01f400bc77b002f034400bc741002f276400bc679002f2bcc00bc01702230f84088ca5902232bdc088caf5022316a4088c9f30223279c088c1c1067904260b188dc80930064024cb0100930124084c2cb02131fbc179404988fe012600e8049809204260b180fd888e03f600c80fd800203f646e80fd813e03f659680fd931603f60d880fd95d603f604680fd80122bda024caff009300ec024c481009321ec024c62900930064024cb0100932914024c001009328d4024ca73009328dc024c559009329e4024c56100932a7c024caf700932394024c12b009317ac024c94d009311cc024c2f500932374024c81500931214024c73d00932a1c024c0810093128c53e401d80160076024801d95d2007604080fa802f005c00ec623003b007458140fb801603ee57f80fb807603ee00c80fb960203ee57580fb82ae03ee22380fb88fe03ee43d80fb800203ee57b80fb8a5603ee1a980fb93d203ee4e880fb89de03ee35c80fb8f7203ee5db819e8093002c024c04901f703bc07dc16311b90126005804988fe0126069804995fe012601d804982c6012646e80499052012609a804985960126223804990f6012600c80499602012600080498a56012602480fb86a603ee4e880fb850603ee3d280fb8fae1c8a069c00b01a72bdc053c019014f2c04053c163014f2374053cad7014f00c405e407395da01ce00c8073960201ce00080738fd6195a02fcaff00bf0f8402fcaf500bf0f6c02fc01900bf2c0402fc00100bf1aa402fc0df01a5012e4a9804b929a101201ccaff0073063c01cc487041500a64bf807280332bfc00cc019005314d4014c011005314cc014c00100532c9c014c177005303ec014c031005300e4014caf70053002c014c2e1005306ac014c109005300a4025c08f175500e6025889e80532bfc014c019005314d4014caeb00530044014cb2700530004014c177005303ec014c0310053027c014c32f005303f4014c533005314c4014c0bd00531374014c93100532bdc014c08f00531ab4014c69f00532bcc014c05f005300e4014c3e100532964014c45500532bd4014c1430053246c014c029014f093c570405f8d92017e419805e80732bfc01cc019007314d401cc01100732c9c01cc0fb00732bac01cc001007305dc01cc0310073027c01cc32f0073137401cc04100730b6401cc195007314cc01cc1110073029c01cc0eb007104460188111800204460bb811195ee04462848111865e044631181118126008a07ecaff01fb006407ec53501fb004407ecb2701fb11f407ec111004503ee57f80fb803203ee29a80fb802203ee59380fb95ca03ee23e80fb8222008e223802280672bcc019c917006728ac019c03301f7288c07dcaff01f7156407dc50f01f72a2c07dc9cb01f705e407dcaf501f72df407dc5c901f7081c07dc0fb10e9006600c80fd85a203f602580fd808203f657280fc80830004020caed008305dc020c2e1008103f657f80fd88fa1582035c0b100d701ac0a5404195da0106018839480330064020caed0083058c020c019008303f45764019913e006602080198242006600c8ae08083010408dc12102372b8408dc0b10237010c0a0404185c20106005804195ee01060a3804195d60106090804195c201060588041800201060bb804195fe01060a78041806201062848041835601061ca8041823601062718041800201060bb804195fe01061ef804194b201060208199807a2ba20a7c121029f006457041478242051e5708147828e053e00c814f913e053e57b814f95fe053e018814f84da053e574814f94b2138a0a3c89f028f04840a3cae1028702c40a1c0430287050400cc01915fd05061708141800205060bb81418062050608481418356042a097c04502090486090812f95ea04be2b080e995fe03a600080e988fe03a623e80e995ca03a636480e9806203a2090caff02430f8428840e98bb20d02073caff01cf10a4073c00101cf1d0c073c1d901cf1bc4073c60701cf0ab440640db95ee036e48e8a6281a70efc069c3b301a7000c5d7408d85760bd2040c163162101ce21b807381ce2e72024c4ef00932914295403f95ca00fe03586728077020401dc50f0077058c01dc049007723cc01dc1350077012c01dcb0100772bdc01dcad300770f8401dcaf5007700ec01fc011007f296401fc289007f0f6c01fc3e5007f020401fc073007f00fc046c001011b18d4046cae1011b034c046c3bf011b0ef4046c3b5011b04cc046ca63011b2bcc046c60d011b052c046c83d011b042c046c08d01b701bc06dc2f901b70bdc06dc61d01b7138406dc9bb1055034e01d80d382c6034e47980d3826a034e02580d39602034e57b80d395a6034e1f080d395ea034e00880d394b2))))) (q (q (q (ReplayFast.packedGroup 6 0x8641e8021917600861f2802180de008609d80218216008627080218d8e00d200ec017003b2bfc00eca59003b006400ecb01003b2bdc00ecacf003b0f8400ecaf5003b155400ec3db003b0f9400ec429003b003400ecae5003b000400ec03f003b2afc00ec89f003b058c00ec081003b2b8400ec2cb003b200400ec8dd003b16a400ecaeb003b175c00ec0db003b008400ec8e5003b023c00ec473003b2bcc00ec0e7003b1bc400ec245003b20f400ec191003b1c4400ec45d003b136c0864017801a005e572801795fe005e23e850e801b0064006cb01001b005c006caed001b0104006c7ef001b2ba4006c031001b0004006caf7001b003400ecacd003b2d7400ecaf5003b0074011cae100471b24011c5d9004703a4011c34100470d0c011c667004727c4011c02915e5007600b801d8082007657f801d95da0076566801d80320076580801d8fd60076575801d8fde0076574801d95ee007656b801d8062007612e801d800200760bb801d83560076005801d8a120076006801d80860076058801d813a0076051801d806e0076017801d80de0076287801d8682007623a801d83220ca200bc001002f007400bc00f002f005c011c16300472374011c6cd008d007600e802395e6008e57f8023802e008e00680238032008e580802382c6008e44f802391ba008e0128023816e008e5ae8023804600f657a803d95ee00f656b803d814e00f6352803d917600f601e8049802201262c780498092012e1f2804b87be012e296804b8cce012e04e804b8146012e193804b80de012e001804b913a012e123847280932954271403d804a00f605b803d82c600f646e803d806200f600b803d801a00f6053803d806e00f60f7803d837600f601e8340806f003401bcaff006f0f9401bc3e1006f296401bc66702150096000802596ba009657a8025804a00de021803795c200de3648126804b2bfc012cb5d004b2bd4012c017004b058c012c8dd004b011c012c031004b227c012c00d004b0004012c049004b2c6c012c447004b0dd4012c3bb004b0ed4012caf7004b2e44012c52b004b0764012c5cb004b00dc012c47d004b03a4012c093004b0d04012cae1004b2ee4012c025009702c4236403795fe00de01d803796ba00de44f803782c600de00e803795e600de00680378a1e00de11b80378ac200de240803790f600de1ed803793e200de0448037810a00de09c803782c200de3068037864e00de570803797ae00de0858037819200de25e803680930074024caf300932bfc024cb5d0093058c024c8dd0093005c024c047009320a4024c0310093227c024c2cb00930034024c01900932c04024c00100932bdc024c6a500930124025c50f009708dc025c3db00970f7c025c9f100972b84025c0b10097042c025c9dd00972964025c0d900970094025c06b00970024025c75f0681012600b804995fe01260b1804991ba0126023804995ee0126352804996ba012657a804980620126074804995c201260588049807a0126049804984fe01260968bb8807b00041ba4023877e008e58d8023922e2bda00ec017003b006400ecb01003b0074011c3bf0047008c01ec163007b227c01ec04d007b237401ecaf7007b202c01ec2cb007b040401ecad7007b029c01ecae1007b168c01ec96d007b028401ecb5d007b297c01ecaf5007b134c01ec0e9153d009e00c80279602009e0258000803b0074011c0010047003c011c0170047058c011c8dd00472bdc011c6ab008d0076523801d95fe00760b1801d91ba007600b801d95ee007600c801d9602007656b801d913e0076165801d80020076225801d965a0076026801d8046007600e802788b2009e14480ae80472bfc011c16300472374011c0310047227c011c2cb00470004011c44b00472cb4011caf700470134011c01700471f8c011c1cd00470144011c023004f06d4013cbc90a1d008e57f802391ba008e00c80239602008e56b80238002008e57480238012008e5228023875a008e51b80238e12012200ec04d003b058c00ec019003b2c0400ecaff003b000400ec3db003b14b400ec08f003b2ba400ec009003b291400eca37003b017c024401781de005e0b188dc801b005c006c00b001b003400ec0ef003b058c46e400d802e0036005800d801a00760b188dc801b003400ec017003b002c00ec82901a5003657b800d8002003600b800d8016003657f800d8076003623f800d90f60036240800d8046003646e800d86ea0036018800d85ea0036165800d906e003625a800d8112003600e800d80320036580800d8d4a00361a9800d8ac200364e8800d804e003607d800d829a003604d800d8a560036393800d82c2003614f800d857e0036306800d85a6003649b800d82960036065800d831e0036033800d80c20032011c0170047058c00540178002005e00b8023804600f6576803d95ee00f60bb803d95ba00f6018832e8047058c00bc47f002f006400bcb01002f2bfc00bc001002f005c011cae900471eb4011ca45004700f4011c02300fb237403ec7ef00fb00ec03ec62900fb03f403ec98b00fb28dc03ec55900fb29e403ec37500fb2bdc03ec8e500930e3c23940238032008e5808023959e2bda00bc01700470234011c47f00472bb401140178032005e58080178002005e5758017802e0126576804995ee) (ReplayFast.packedGroup 6 0xf94287402787ca143a012c027004b0094017caf3005f00cc017c02f088d00d6001803581de00d602380c680672b9c019c18b028900be000802f800600be313802f95c200be30a802f947a00be342802f95ea00be0b6802f82fe00be0c7802f95ee00be374802f8f5e00be4828bb0804f000c013c6a515ed00960018025804a009e3528af6804b0134012c44b004b0094013cae1004f06340e54025809a009622580258396009600180258002009602680258896009623e8025831600960c7802595ce009630a8025944e009651e80258d0a009657a802580de00961b78025841e0096266802582ce12e2011c1e90047077c48940218006008657580218c2a008657080218c36008630280218a3e00861c2802181e6008654b8021841600863ed802183d2061a00ec5690ac1006600080198d0a0066388877a802b23fc00ac8fd002b240400acae9002b235400ac015050d005e00180178002005e57b8017928e005e460854a802311f4264400d8006003657b800d88e600362fa800d91ce00364a3800d927e003657a800d8c5e0e1a005c17715cd00260ea8009839a002621a8a94800f0004662400395c6000657f80018002000e00180078076002a001c0010007002c001c89f0007000c003c011000f0034003cae5000f2bfc003c47d000f0004003c447000f1324003c561000f14ac003c53b000f0a74003c1390761000e0408003801a000e5728003913e000e000800395fe000e223800388fa000e0508003810e000e0f780038ac2000e54f80038a56000e1ed8003834a124a000caf70003008c000c0010007005c001c01d00070024001ca3700070064001cb0100072ba4001c7ef0007001c001c91700070084001cacf00072914001c7ad00072bfc001c02500070f6c001c3df000705e4001c457000711cc001c003004f1cf4013c463004f0c9c013c617004f040c1da4025801a00960f78ae480470004011c01700470074011c009004728dc011c01900472c04011cae900471fbc011c0070047245c011cacf00472914011c7ad00472bfc011c6ab0047009c011c45706a1001e00e800795e6001e00380238002008e00b80238012008e51a80238032008e580802395d2008e3f780238042008e5678023948a008e3d680238022008e006802395ca008e57f802388fa008e2b080238a76008e07080238692008e233810e800f0084003c019000f2c04003c017000f2ba4003ca45000f0004003c7ad000f0044003c00d000f2b94003caff000f11f4003c44b000f1c4c003ca9f000f0074003c7ef000f001c3244009803200265808009959e002657480098fde0022010c00d00432b94010caff0043008c010caf500430084012c459004b22ec012c8c1004b2bcc012cb2b08c1008e006802395ca008e57f802387c22c72010c021004701345794021803200865808021959e008657f8021922e0086010802388ae008e006802395ca07ba010c6170043005c010cae90043245c010c01900432c04010cacf00430034010cae500432bfc010c8dd00431fbc010c29b00430bdc010c47d00431124010c01700430044010cae900430034010cae500430064010cb0100432bfc010c00100431584010c4c9004301e41fa4017801a005e57280178032005e580801795fe005e0008017803a005e0bb801795a2005e011801787ca005e1f0801794b2005e57b801795ea005e0128017805e005e00b8021809a00860218021809e0086579802195c2008622a802188ae00860bc8021907a00862eb802181b6008630b802188e6008601080338c0e00ce1058033832200ce0f3845e802f2bfc00bc023002f0f8400bcaf5002f2bdc00bc00d002f2b9400bc017006700cc01ac459006b22ec01ac96108c100ce57f8033804600ce57b8033801a00ce00e8033805e00ce52c8033804a00ce1f28033803200ce580803395a200ce572803381b600ce2f580338c2e00ce0858033827600ce01c8033841e00ce105803380a600ce5b78164802f005c019c01d0067008c019c02f00672bfc019ca5900672bdc019c02500670f84019caf500670f6c019c3e500670064019cb0100672b44019c28900671cbc019c66b0067194c019c4090067036c019cae100671a7c019c08f006500be57f802f801a00be23e8ae480470034011cae500472bfc011c47d0a1d0076576801d82c6237200bc017003b003400ecae5003b2bfc00ec47d0ac1005e00c80179602005e57f80178002005e00b801d95ee0076567801d94b2007600e802395da008e039802382ee008e57580238a12008e0118025877e009648b8025923a00962d480258dc22bca011c01900472c04011caff00472bdc011cacf00470f84011caf500471554011c3e500470094011c023005f1aac017c9d70121009600c80259602009657b8025959e009657f80258c2e0096204809080472bfc011c55500470034011c159004714ec011ca5900470064011cb0100472bdc011cacf00470f84011caf500470f7c011c3db00472b94011c001004701ac011c08f00472b84011caf30047175c011c179004711cc011c00300470c9c011c0210047083c011c20b004700e4011c29d00470a9c011ca9500471574011c50305210086000802195fe00861f0802195ea008657b80218bae008600c802196020086567802182f2008623980218c0e)) (q (ReplayFast.packedGroup 6 0x37e0b180df8ef2037e06f816580ca05962ac816588f6059657b8165829e2bd203fc0a315c1000e03f80028003000411d416387ee000a0b0c00105f9057e000839881db000407641338266000a0acc5090005001e00382dc824b001c0924157800e1f520a7c001157905365cb8002827f04fc001414b8bc2000a0a3c001147905165bd8002823f047c0014143972a000a015c02b000505063488002827b00044f6413b8002251209ccac1000504de5648002826b000455a412d95e2000a095c0010e99049e18d80028243065c001411b80021c0208bc0010dc504464bd8002821f0004513410d80022682085c00112a104264cd8002820f000432c41038b8a000a07fc0010a9503f63fe800281f7047c00140f7800218aa077c6c1000503a600085f881cf00042d040e18aae000a06dc5090005036628f800281a700042a740d18a0e000a066c0010d15032e26a80028193000434340c78bba000a05ec45b000502c649f8002815f251c00140a78baa000a051c5d30005028630d800281371a8c00140938d4a000a048c6a10005023e3028002811b182400140898c2a000a03cc655000501ce327800280d70004344406580021a12030c0010d1901660088afe8073000c01cc18d0073062c01cc06515c100de57f8011800600460008011804a004657b801191e6004630b8011810a0046008803795ce00de4ef8037977e00de0c58037816e00de570803782da1a12008c003002300dc008c48b00230094008caf700230214008c01100730bcc01cc2cb007323cc01cc617007301d401cca9f0073016401ccae10073063401cc0710073018401cc21700730a7401ccaeb00731b9c01cc7df00731f6c01cc29300731ce401cc65500732ba401cc2c900732c0401cc06b007317ac01cc62f0073266c01c406b808601ae223806b80fa18a202cc00300b3000402cc07500b32c7402cc48b00b3185402cc08100b30164035ca9500d705b43424059800601660b58059827e083a01bc025006f2bdc01bc085006f23cc01bc617006f2bd401bc03700b3000402cc00300b3277c02ccbbf00b302dc02cc55b15c100de001803780d600de0468037804a00de57b803795ea00de55f8037810a00de008803791e600de30b8037811e00de579803788a200de0268037830200de1b98037922200de483803791ce00de0448037960200de239803780e600de1d58037806e016603c805983ae016602c875080e7000c039c60500e5023e035808f877e023e5988b1a8113000c044c00101130094044c2f301130b2c044c16f01130b24044c56901132bac044cae901131584044c73901130e14044c47101131d44044c7e101131a24044ca950113077c03c406b800601ae046806b804a01ae57b806b95ea01ae55f806b810a01ae008806b85e601ae165806b91e601ae30b806b8bd601ae438806b82d201ae474806b960201ae1cf806b814201ae0b7806b859201ae2b4806b95e601ae575806b8ac201ae23f806b88e201ae3a8806b95e201ae54a806b95c201ae5df806b808601ae39c806b811201ae03c806b83be01ae03587de811b0094046caf7011b0214046c8f3011b185c046c44700b9022657580898e72022657a808980a2022637e8089913a022612b808984aa02260838089907602260b9879c810f0efc043cb310a51021604280028023000c008caf700230214008c025002310d4008c8f30023185c008c01100bb2bdc02ec52b00bb14bc02ec37300bb03e44ed4011804a004621a801181e2004647980118c2e0046274801182a600460a8801182720046580801180220176044805d95ee0176569805d8bd601763d7805d88b2017602e8087810e2bca044caf701130efc044c5230113245c044caf3011301340044087809a0cca042c3e5010b251c09e40818002289a03ec05d071101e6001807980de01e62ee88de80e70004342406b88fa2a7a033c0010d090186245870280bf00042d24053804a0bca028c00100a31fc4001404b888e170a024c62f15390106000804190e2010610080419662010659a8af4807f064c01fc043119d00be5e88af680330064017caff005f00fc017cae5005d00fe001803f819a00fe350803f826e011a00cc01915fd00f600083808077000c01dc00100772b8401dcaf30077175401dca3d007720f401dc8bd007709440af403587ca11ba00cc019006b00ec01ac3bf006b00d458d4019800600660668019801e00663508019808e006657280198b8a006601280199062006623e8019888e0066467801981ee006607f8019807a006600c803f87ca143a01ec003007b14bc01ec269007b082c01ecb07007b04fc01ec2e715d500ee000803b800600ee350803b819a00ee007803b808e00ee572803b804a00ee418803b807600f623e803d8aa200f608b803d8ac200f6566803d827e00f6323803d920200f6105803d841e00f6027803d95d200f6029803d831e059201dc44700772b9401dc47d0077156401dc7af007302845794035923a2bda012c003004b00bc012c025006b185401acae1006b06345654025804a00d61df8035806a00e653c8b1a806b000c01ac039006b03bc01ac5c5006900e600180398d4a2bda01bc3eb000500be012802f877e00be58d802f95ce00be0c5802f804a00be3f1802f95e600be48b8af6804b11f4012c025005f) (q (ReplayFast.packedGroup 6 0x164c01ac035160100ee06f803b95d600ee027803b82b600ee2328592802f002400bcaf5002f11f400bc025002f005400bcae7002f05dc00bc03f002f20c400bc2d9002f037c00bc055002f005c01dc1d5007700ec02bc8ff00af013c02bc20b00af048c02bc3cf00af1f9402bcb0700af01c402bc06900af018c02bc08b00af020c02bc16700af2ba402bcae100af033c02bc08900af19f402b401780b6005e00a801795ce005e0a6801680b7005402dcae700b705dc02dc03f00b711f402dc02500b7037c02dc06f0415015600a805595ce01560bb8055807e015623e8055804a015606f8055888201560e58055829a015600b805580de082a00bc03f002f11f400bc065002f0f942874009802a00265738009807e002600480178882005e313801795c2005e0538016801311f4004c02500130054004cae7001305dc004c03f001320c4004c2d90013037c004c0550013002402dc8ff00b7013c02dc7e500b72c1c02dc28d00b7048c02dc16700b7015c02dc14d00b700e40ea405788be015e0cd8057827e084202ac47d00ab009402ac01500ab2b9c02ac17700ab00fc02ac83100ab0b6402ac0df00ab00ec02ac8ff00ab013c02ac05500af03a402bc7bf00af117c02bc19b00af04fc1054055802a0156573805580720156105805580de005a027c0f1009f2bac027c30f009f109c027c0eb009f00e422f403b804a00ee00a803b95ce00ee0bb803b807e00ee418803b8aba00ee574803b969e01b2004c0090077013c01dc14d0077010c01dc04d0077052c01dc03b00ab06444d5403f81262bda01bc187006f1d441054033906200ce3df80cc805700c4015cad700572c04015cadf00570054015cae700570224015cae100570dd4015c0ef0057111c015c7930991005657f80158056005604b8015950a005600a8033806200ce5728033831600ce24d803395e600ce068803395ea00ce0bb803395ee00ce0498033806600de23d803787ca143a015c02b006f005401bc031006f2b9401bcaf7006f024c01bcadf006f2b5c01bcaff006f2c0401bc47d006f179c01bc50f006f0d0c01bc531006f061401bc175006f084c01bc20b006f06cc01bc13f006f09a401bc089006f01ec01bcae1006f244c313401595ee00560498015806e0056572801595fe00560128015807e0056205801581b6005641a80158aa6005616c801595d6005623e8015960e00562f380158a56005645780158d66005201fc037007f2b9401fcaf7007f024c01fc177007f06a401fc1a1007f055401fcae9007f05c401fcaeb007f1fac01fc131160100de57f8037806e00fe0bb803f95ee00fe5df803f95c200fe051803f807e015605b8055815a015602f8055961a0d0a01fcaf7007f024c01fc1a1007f05c401fc1a9007f2ba401fc177007f097c01fc9df007f098c01fc7c7007f064401fc121007f1c7401fc231007f2bac01fc0ef007f0d4c01fc7c3007f0d0c08d403795ee00de0498037808e00de57b8037805600de56b8037960200de56e8037888e00de295803789d200de57f803795be00de189803790b200de09b8037807e2b82015caf70057024c015c02b006f05c401bc831006f00c401bcae5006f009457f402b95ee00ae049802b82ca00ae0158037815a00de01b805582ea0156209805580aa015e361805780b6015e57a805780e6015e5798057870e015e03f805680e72c04039caf700e7024c039c16500e701cc05cc3bf0173245c58d407390e201ce17d807388b22b1202dc02b00b72bdc02dc09300b7059402dc0c700b7015c02dcaf300b728bc02dc8bb00b7045c438405795ee015e049805782ca015e01b805782ea015e0c880578056015e01880579586015e2228057827a015e22c80578212015e0618340806f00ac01bc031006f2bdc01bc093006f059401bc375006f00dc02bc05700b72bd402dc0c700b703b402dc34100b703fc02dc11315e5015e57b80578126015e015805782ca015e040805795c2015e056805785b2015e1c380578616015e5178057808e015e22380578086015e0c98057811e015e05080578c02015e134805788e6015e26b805780b6015e58080578a82015e02b8afe806f2bdc01bc093006f00dc06f402b95ee00ae049802b82ca00ae572802b823200ae1e6802b805601ce03980b995ea02e611a80b995c202e604480b981fa2a6a039caf700e7024c039c145002d00ae57b802b95ca00ae1e6802b812600ae0b2802b805601ce57a8073828e01ce5708073833a01ce05c80738dae01ce09c807380e609a2015c02b02d32b940b4caf702d308d40b4c5db02d32b840b4caf302d303dc0b4c08902d328bc0b4c06502d303f40b4c27502d31c440b4caab02d31e1c0b4c45902d307840b4c62f10e10466572811995ee0466049811982ca04660c5817482132bdc084c09302130594084c18b02e901ce07f807380f601ce22c8118809301e4024c073009304240244165815e059657f816595ea059623d844e826304c40b2c16515fd04c627681318a5604c62978131818204c61df8131877a04c61dd813195e604c6068813195ea04c62dd813082cb11f40b2c56102cb18440b2c531122501d603a8af481bb2bac06ec07901b9050629d814183120cea06fcaed01bf00c4205402b8056037e0a08aec80572bfc015c02b01bf00dc572402b8056) (ReplayFast.packedGroup 6 0x1f44003c077000f3714003c125000f001c00fc87d003f007c039cd6100e705ec2654071843a01c610f8071819601c6572807188fa01c60298071857601c6575807180f20432031cae500c7086c031c21d00c7087c031c01500c711f4031c33f00c7018c038c07300e30584575406195fe018602f806180c201c65738071802a01c610e8071843e01c60658071843601c646e807181ea01c630b8071960201c657b807191821b3a030cae700c30054030caed00c32b94030c21d00c3087c030c0cb00c311f4030c8dd00c3014c030c33f00c303d4030c61700c32bac030cb0100c301e4030c07300c30184038c0b700e32bdc038c07100f70dcc03dcb6100f7104c03dcac300f717ac03dc26f00f7021c579407380de01ce053807280e32b9c038c01500e32bb4038c0f500e32c04038c33f00e32bac038ca9700e301e4038c05300e30b2c038c8dd00e3185c038c47d00e30874038c21f00e3032c038c21b00e32bdc038c47300e3239c038ca2f00e31bec038c86d00e31164038c0e500e32bcc038c88700e31314038c43b00e30184038c36700e302dc1e9406b812201c202fc06b00bf01ec02fcaed00bf017c041cae7002901ee57f807b80d601ee03c807b95d601ee012833e80d7031c035c21d00d7087c035c0cb00d72bdc035c06b00f7185c03dc09311b9001e6a38007836e001a033c21d00cf087c033c0cb00cf35ac033c0c700cf019c03dc07b0107017c041c06b0107024c57b405f82ee017e018805f80f2017e575805f95ee017e57f805f804a017e02d805e80f735ac03dc07b01072bac041caed01070aec179407b843a01ee10f807b843601ee036807b8c2e2372033c07b00cf2bb4033c0670107185c46e407b95ce0052033cae700cf35a4033cd6b00cf031c033c21d00cf087c033c0cb00cf086c033c06700f701b403dc0b700f72bac03dc22500f70aec03dc0d300f7099c03dc1fd056d01d657f807585e601d60188075807e01d6029807580ea01ee00a807b95ce01ee0bb807b906a01ee205807b805601ee1ba807a805700ac57b407b8eda01ee3df807b95ee01ee04280cc80eb0bcc03ac09315ed0096012803e803b028400ec403003b123400eca3901b1000600a800195da00060138001823e00064d78001800200765cf801d810600762cc801d80ea0072000c01500032bb4000c0270003047c000c9af00030124000c00100f72c0403dc2f300f72bcc03dc18100f70ef403dc52f00f713a403dc57300f726cc03dcae100f7043c03dc59900f72f2403dc4c900f7133403dcad906ed0126024807b80f6022e07b808b80d2022e04a8ae080030054000caed0003009c000c11f000326bc000c5eb00031164000cb9f00032bcc000c18100030ef4000cacf000314bc000c8e30003254c000c00101172b84045c38701170114045c38901170ce4045caf501171304045c1510117031c045cbc9011701442cc401d802a0076576801d823e0076013801d973e007603d801d8bd6007600e8b0080f70efc03dcb310a45007600a801d95da0076013801d823e0076179801d8f5e0076041801d80f6007656c801d803a14aa041c081010726cc570407b973e01ee03a807b899201ee573807b802a01ee576807b804e01ee179807b823e01ee165807b935e01ee209807b846201ee14c807b80f6020e58080838ade158203dca9f00f717ac03dc0490a6d01d623f807588f601d657a8075807601d6057807595c201d603a807b965a01ee4d98ae680eb058c03acaf500eb11fc03aca0d07d101ce46c8ae080e3003c074406d818e0582025c04b05e501a60638069815e01aa013c0af004f2c3401340638c2e237202fcaed00bf024c205400995ae002202dc03f0aa5015e223862680ab2bdc02ac91701a100de01b805583b6237a025c03f0097009457f4047828e2bd201fc03f0029010604f8038807f2b9401fcae7007f2bfc01fc039007f05dc01fcaf7007f024c01fc02b008d00ee57a803b815e04b201cc0390077024c57b4039801200e65728039806200e600a803995ce00e600b803988fe00e6088803995c200e601c803b95d200ee021803b88d2083201cc017007311fc01cc00900732b9401cc031007305c401cc901007300e401dc3410077031c03a4039802a00e65738039888e2cb201ac0d5006b235401ac543006b0eec01ac3dd051d00ce1de812e802f111c00bc009002f2b9400bc031002f05c400bc01700672ba4019c1dd00671fbc019caeb00672c040d64017802e00ce004803395ca00ce00a803395ce00ce29780338a5600ce1de803395e600ce076803381f200ce2278af4802f005400bcae7002f002400bcae5002f0dd400bc4f5002f13b400bcb01002f005c019c14300672bd4019c50f00670f64019c22d166d005e004801795ca005e260801788b2005e1a18017849a005e0208522801311f4004c02500130054004cae7001305dc004c03f001320c4004c2d90013037c004c009002f111c00bc627002f2b8400bc089002f005c019c20b006704fc2a8401782fe005e0c7801788be005e025801781d6005e58080178d5e00ea004c47d00130094004c01500132b9c004c177001300fc004c83100130b64004c009002f2bd400bc01700670644019c039006705fc019c18f00671db4019c0eb006700ec019c7e500671abc019c033006b)))) (q (q (ReplayFast.packedGroup 6 0x2bfc008c011004b02dc012c02500632b84018c03715e500b600b802d803e00b630b802d801600b610d802d843a00b610f802d801e00b60af8af68053005c014c01f0053185c014c00b0053086c014c21d0053087c014c029005b003c016c15f15ed00a65808029803e00a657b80298c2e00a6003802995ea00a60058029802e00a60588029802200a6570802995fe00a610e8029843600a610f802982be00a623d8029800a00a601a8029816e00a60a68029890200a60828029877e23d2012c21b004b087c012caf7004b02c428d4019802e006603a801995fe006616480199602006600c801f95ee007e005801f802e007e058801f8022007e570801f80f2007e00f8025800a00960218025817600960548025804a00a605b8029813a00a619383ba804b2bfc012c21d004b005c012c21b004b002c012c21f004b057c012c005004b01e4012c0b1004b007c012c011004b2b84012c043004b02ec012c007004b2bd4012c035004b0ed4012c54301c1004604480108033086c00cc21f00332bdc00cc473003302c400cc0310033009400cc017003301e400cc00700332bd400cc21d0033185c00cca8f0033004c00cc15f003303dc00cc8e300330064014c06f00532bcc014c0b700532b84014c3bf00530f74014c309005306e4014c04500532224014c02d005100960188025804a00f657b803d959e00f65938b008063002c018caed006305dc018c031007b056457b402995ea00a6579802986de00a619b802982ba04a200fc00f003f026c066401795d6005e00b801f805e2bfa00bcaed002f2bfc00bc039002f00fc00bcaf70aa5004e30b80139662005a005caff00172b9c005c00b00272b94009c03d00272bac009c079002700fc009caed0027001c009caf500270014009c47b0027013c009c029002708a4009c2270027004c00fcb01003f014400fc4ed003f03043e7401395ce004e005801395ca004e01e801395d6004e03c8013807e004e5768013800e004e57a801388f6004e02780138052004e11480138462004e002801381ba004e4c180138026007e570801f95ee007e00f80558166015611f832680a310e4028c42d00a30cec028cb0100a313b4028c2c91751013e1f2850e807b002c01ec03f067d00a65738029882600a61328029816e00a6591802980fe032200fcacf003f086c00fc21f003f11cc00fc0b1003f001c00fcaf5003f28bc00fc0bf00332bdc00ccacf0033086c00cc21f003311cc00cc0b1003301e400cc0050033087400cc0bd0033057c00cc0f7003328bc00cc3bf0033247400cc0b700332b8400ccaf3003301142bf401795ee005e56780bc802701e4009c0f7002702c457b40118146004a005cae700170054005c05915d9001e005800795ca001e003801195fe0042003caff000f2bdc003caed000f024c003c21d000f087c003c0cb000f0054003cae7000f05dc003c029000f01e4003c01b000f0454003c06b000f02dc003c007002f2b7c01c40079602001e57b80078126001e10e8007843e001e0658007802a001e5738007828e001e57080078016001e5728007800e005e23e8017802e006602a801995ba00665798019808a006600f8018802f024c00bcf7f002f3e3400bc271002d00a657b802995da00a6575802980b600e2005caf70017086c005c21d0017087c005c02900172bb4005c093001701b4005caeb0017016c005c0150017002c06f402995fe00a657b8029843600a610e8029843e00a6017802981f600a201bc035006500be012802f85760bca014c06d15d5004e03c80c8800f2bdc003c21d000f087c003c0cb000f004c003c029000f0aec003caeb000f01e4003c2c9000f2c04003ca97000f086c003c473000f21b4003c007005f2244017caff005f0094017c161005f185c46e4029843a00a610f8029819600a65768029807e00a600a802995ce00a657b8029812600a60a3802980ae2b82009caff00270874009c21f0027032c009c01300532bb4014c03f00530054014cae700532bdc014c0930053051c014cae100ad006600c810080270094179400780c2001e02f800795ca001e003801395d6004e009802995c2015a003c00700532c04014caff00530b5c014c2f3005300e4014caf700b5006630b8019960200660178019803200a60bb8029960200a62af802995ca00a610d8029843a00a610f8029831a00a60148037955200de071803788e200de027803781e600de0858037842200de05b8037850a07e2017c21d005f087c017c0cb005f185c017c147005f007c017c3bf0265007e572801f88fa007e389801f8932007e248801f8ede007e572801f88fa007e1df801f843a007e57b801f86e6007e00f802f871600be471802f816e00be195802f80de014200fc093003f2b9400fc21b003f087400fc03d003f1a5400fc03715d5006e10d801b843a04d2009c21d0027087c009c0cb002701e4009c0a700270224064400795ee001e00380138c2e004e04988dc800f3c7c003caf7000f017c003caff000f0184003c063000f36cc003c013000f2b94003c067000f3aac003c87f000f0474003c775000f055c003c21f000f086c003c02f000f01c4003caed000f38b4003c1a7000f05dc003cad7000f373c003c115000f0064003caeb000f37dc003cc93000f0794003c893000f035c003c01b000f) (ReplayFast.packedGroup 5 0xf9400ecaff003b11ec287401195fe004657b8011802200761f2801d815e0076586850e8023004400ec01d003f2b845df401d800e0076572801d802e007630b801d8146019200cc53b00332b9c00cc0390033101c00cc2970033099400cc4130033216400cc0c50155004657b80118002004600b80118c2e00460088019800e00665728019829e006657a801995fe006623d8019889e006647a80198c82006657b80198002006600b80198c2e0066567801995fe0066003801995ca00660a7801995ea006623d8019889e0066040801995c200664c883868023001c008cae50023005c008c61700232bdc008c14f00232bd4008c9170023004400cc08100330e1c570401195ee00460138afe800f2bfc003caf7000f0004003cacf000f00e4003c05915d90006000800795fe001e57b800795ca001e1b980078072001e02c8aec80032bfc000caf700030004003c0af000f2bd4003c47b089d000600b80018c2e0006000800795ce001e040800795c2001e02180078036001e0038011950600465428870800f005c003c617000f0004003cae7000f0204003cae1000f010c003cb01000f006c003caff000f0104003caed000f0064003caeb000f001c008c871002323a4008ca730023004400ec04b003b00743bd401b95fe006e57b801b888e006e03e81e2800f005c003c617000f2bdc003ca79000f041c003c011000f001c556401995fe00665808019808205ba000cb0100032bfc000c01500032bdc000c447000305bc000c00115d5005e00b8019807e237200bcaf7002f0dcc00bcaff002f00e4479401195ce0046364801195c200460218011832200460e584468017028c09d40078022001e572800795fe001e003800b8072002e02c8aec800f001c005caed00170044005c05915c9001e003800b95be2bda003c011000f2b94003c00700172bd4005caff0017122c005c00b002f087400bcaf7002f02c400bc373002f005c00ccaed0033047c00cc02f0033014c00ccaeb00330b2400cc2cb003301e400cc01b0033039c00ccb01003301bc00cca9700332aac00cc20f00331f6c00cc8f50033008400cc02300330efc4874017888e005e57f80178022005e572801795ee005e56b80179602005e27680178126005e058805c80232bfc008c0170023007c008c6170023004400ccaed0033002c00cc1770033037c00cc21b0033087400cc21f00332bdc00cc02b02bd004600c8011802200962768025888e14aa008c0170023007c008c6170023002c008c00700232bd4008c0050023086c008c21d0023087c008cb01002300a4008c02d00232bdc008c0b10023057c008cad30023)) (q (ReplayFast.packedGroup 4 0x160008005888e001600a8005800a001e04b800795ce001e58080078206001e46780078802001e0a6800782562ba2002c00915fd0006003800195ca000657f800195ee00060008005959e001601c800595da001600b80058c2e00160088005816e001600e800580360016005800581420016007800581120016047800595c20016006800592e20016239800588b200161df8005922e0016599800595e600161c38005800a004e22280138066004e02280138346004e57a80138a5e004e19c80138092004e05280138662004e034801382a2004e57580138602004e13d80138282004e1938013858602d2005c011001702dc005c00b002727fc570400b8036002e57f800b95ee002e000800b959e002e008800b816e002e209800b802e002e30b800b800e002e572800b803a002e093800b843a002e005801395d6004e1178013800a004e04680138026006605e8019877e00664a6801991ce006622c8019803e0066193801995e600662228019809a006600c80218662008604c85f0803f2bcc00fc445003f14bc00fc0a51681006e00e801b8022006e57b801b8002006e567801b802e006e30b801b95ce006e050801b8112006e047801b95c2006e4b8801b88e6006e48b801b91ce006e579801b808a006a00ecaf7003b02bc00ecaf5003b) (q (ReplayFast.packedGroup 3 0x16002800795c2001e02180078b9a001e467800782a6001e0c1800797922bfa002c47f000b00ec002c47b15fd000e01f80038a8a000e57b8003807e000e0018005800a001e580800780122bfa002c0010e09000e00a800395ce000e01f800380ae000e57080038112000e57b8003800a000e003800386be000e02c8003888e000e000800395d2000e0d380039602000e295800389de000e57f800390a6000e01c800395d6000e56f80038006002e130800b884a002e0a4800b8992002e0e9800b857a002e36f800b8ace002e0e7800b8336002e1a5800b87ca011a003c09315ed001601f800595ee00161e680058126) (ReplayFast.packedGroup 2 0x300032bb4000c2eb0003185c000caf70003000c000c00500030004003ca47000f2bcc003c17d000f2bfc003c001000f2c6c003c3bf000f111c003c52b000f101c003c559000f1584003c5eb000f15a458040058002001622380058a560016523800595ee00165798005888e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001000000000102120001000000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001000000000102120001000000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001000000000102120001000000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 96, 113, 116, 121, 128, 168, 188, 252] 0x1000000000000000100001000000000102120001000000001101020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j2.mp hpred)
