import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2dc59837) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdf5b724c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394718c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd159b244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x106e06262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a473867)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf45e1258)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x10ce12266)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11f88e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x6d05a)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf625e)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf05d9256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x117195) (leaf 0x141852))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd4da2246)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x109e0c416)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1298a2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcd593242)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x103e00260)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11d80a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf85e925a)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1121ef)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x134838)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc3d802fe)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb355f2bc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xee5d53a8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd2d9e33a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x108e0a264)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x102dfe260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x15229c52889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12d82a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12581a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x10de14266)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe3dc037e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10e1e9)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc758730c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf825e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf25dd256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd65a5348)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62ec59893) (leaf 0x151872))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeadce252)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcf597242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x10616d) (leaf 0x105603262)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x110619430)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2dc53837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb824c)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f23c)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5702e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x103153) (leaf 0xd1d9c336)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x132834)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x1161a7) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf55e3258)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd95ab248)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x152874))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x10d613266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239454869)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc6d8623e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x79072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f725e)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd5da4246)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc59893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c728e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xce595242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c456831) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x131832)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e470881)) (.fork (leaf 0x1d22a452889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdc5b1360)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x154878))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12781e)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc4d82302)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x1622b45582d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111195) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba15429845) (leaf 0x123896)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x10960b414)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121812)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1ef)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x153876))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x10e615266)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da394668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111e9)) (.fork (leaf 0x11718f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c8a8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0x124898)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba15426845)) (.fork (leaf 0x1722d4598a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a824)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef25c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12689c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc59837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x110e1a432)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xed5d3254)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd1d9c244)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x101dfc260)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10ea1b)) (.fork (leaf 0x1111a7) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf4de2258)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd8daa248)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239464869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc658523e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x72064)) (.fork (leaf 0x17a2c4568a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf63ea)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd55a3246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcdd94242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b448831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x103e003fe)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11d88a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x114a27)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1348b8)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4581300)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6604c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11a804)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xeedd63aa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f195) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x123816)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b264)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de39c71867)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbcd722e2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d8aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12589a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x10de14426)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c124e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1101e9)) (.fork (leaf 0x11518f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c828)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x124818)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3ac738e3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1111f5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeb5cf252)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10716d) (leaf 0x105e04262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfadee25c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdd5b3364)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b924c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5a034)) (.fork (leaf 0x1d62b45588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a29451825) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee5d5254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1328b4)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1025fd3f8)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbbd702de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1171a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf5de4258)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd9dac248)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x202384688a1)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc758723e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f73ec)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec598a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1662ac51883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xea5cd252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16625449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xced96242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xda1341680d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e82c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x110619268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f80e)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6a054)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x109147) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b8a6)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114195) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd45a1246)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))) (.fork (.fork (leaf 0x108a0f) (leaf 0x109e0c264)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x121892)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x15222414809)) (.fork (leaf 0x1822c456831) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15626c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1101ef)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd219c32863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf3de0258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd7da8248)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xda19426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12a8a4)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd0d9a244)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106605262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10e18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4e01c)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef3dc)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc227447b8f3606ec3d0446f9312252c307446d8b4e16b4228446b84a215042c0853a88d31a843cd446783ea27540f744658f4628943d0446382ea2612230c91d11b625b222fc6490c96268222ec71714461c6a22dc7250e3e087a22cc98b08ee1c9438044578fee1ffc4d0445592aa2622228c7ab08a1114e3f187dd134111463d7821e889f09b410c442f885e1852224c67b11062142221c98f0f0a07043c4441d883a179a220c97f060a01e405d443d92fe0c1403e80ba88770b0415f8218866f264419b443985460aa410e44379c2e389a194c32918a510ce1948c5088630ca4627442d86523132215c3291895097e12f8b66884f097c5b243f984be2d8a1fbc25f16c10fae12f8b5e85170a2c5ac43e785162d5a1f1c28b16a90f7e1458b5287b70a2c5a84295852a2cea1eac29516710f4e14a8b3687a30a5459a43cf852a2cca1e6c2d715c90f2e16b8ae287770b5c57043b585ae2b7a1d3c28d15850b0e1618ab2872f0b0c55842c5858a2a92188c2c515450a2654a831105122a1a1c7c31115050e364be86a8871725e4343438992fa157a1c3c97909910dbe4be849286a325f4248434f92fa123a1a6c97908f90d2e4bc847a849b25ec12640f592ee03d2079c97701e50d1e3f28990847b08f434189928673264419bc7fd0f9d0cae292852713410ca6623800118910c4e59e8551167d0b6630e861f0c42188c10f873d0e7e2682164c171130901d603c8074856f20d441b821a8097262c13e804b05090a56597825116610a2e5a68b4f0227044c4c24271967a270459f426396d22dac130c13f1309097e5ad825516b9002e0058b0d1635002e189826305ae2b9c1698ad905922b241618ab9056e0984138828b052a097c0058e251c462922005c00b14ad097e12f8a64852b0a54537428b851629f2138c271151909861308a9c856f0adc555426385ae0b4c14682c3058a2be457d8aeb15ca2b5456b8acd158a2acc55282d90512098c5428a87150229d407b8a7285b32a5416c8a9086272bf45854311862229c41108a728623098c53a42d98a1e260216bcadb04a62b72169c28d05922b1a146c2d305ae0a341448263152e2a645488a85150e2a0453a80f114e50b5e1628aa685a70b0c55a42c985920b1415b8aa885930b0c55b42c5953e000c55042c3955a088c55742b784c20a3454d426184e209845454271851609c453d428b852a0a2c5364295852a0adc7118e21148d0ade0058a54852b097c531428d84c20a24544426184e2098453c4271851609c4535428b85160a347108e1f14890a360058a528517097c530428984c2098c53b426184e20984534427184e20a2470f8e1d14850a260058a5084e3097c52f426384c2299c13182711c36386451f427180162932131c25f14b5098613082631c3a386c52042638016293a130ca5d04bf25ec52c400b92ee292a004c00913f6002a12ec00913f2002a12dc00913ee002a12cc00913ea002a12bc00913da002a003c00913b6002a002c0051362001a12ac005135e001a129c005135a001a001c0051356001a000c0011352000a128c001134e000a111c001134a000a110c0011346000a10fc97d12f2267210ec97b12ee266a10dc97912fa266210cc97712f6265a10bc96f001508564b5800a8427259c005420f92ba002a106c95b0015082e4ac800a840723d400541f79026002a0f3c80f001507463628006839f1b0c00341cb8d82001a0e4c6bf000d070635e8006837f1aec00341bd8d72001a0ddc6b7000d06e635a8006836f1acc00341b58cd6000a0d9c667000506c6331800a835f15ec00341ad8af2001a0d5c577000d06a62ba8006834315cc003419f8ade001a0cec56d000d066e2b58006833315a400341978a72000a0bec5370005057e29a800282a714cc001414f89e6001a0a3c4ef000d04e62768006825b13ac003412789d2001a092c4e5000d048e25d8002824312dc001411f896a000a08ec4b1000d046e2578006823312b400341178956001a08ac4a9000d04462538006821f1294003410b8946001a084c4a1000d041624f8006820311bc00140fb88d6000a07bc469000503c6233800281c7001c232800481c3001c231800481bf001c230800481bb001c22f800481b7001c22e800481b3001c22d800481af000c22c8000818b000c22b80008163000c22a8000815f000c2298000815b000c22880008153000c2278000814310e4004409f886e002204ec3d50011026e189800881330c44004409784c6001204ac2610009024e12f800481230964002408f84ae0012046c2210001022e10f800081130874000408784360002042c2190001020e10b80008103048c002407f823e001203bc11b000901ce08c800480e3045c002406f81c60002036c0e1000101ae06f800080d3027c002406781360012031c09700090186048800480bf023c002405d80e6000202dc07100010166034800080af019c000405580c60012029c0610009014602f800480970174002404380b60012020c059000900ae02b800480530154002402780a60012012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2642334c3531325199e12880e485c30b844c742e585ca263a173c2e7131d0bae175898e862b095c18a42e985d2263a2bec2550af902e605c897e8187030c4bf40bb817625fa05ec0bd12fd0306060897e84fb09f44c5402d844200b20bbc177130909ee13d898a8cc71f5c4c84265800a09921adc35b13250d561aa899287af09641eb417382e626120b1c163130505760ae898280cb000c032415982b2260a0b0c16113051986128853a8cbb1f3c4c842838506262a13fc27f1315196642989928caf21544c9459f8b3e260a2ccc599130516862d089828b37166c4c1465190ae264a323c6fd131518f612e896c8c771c044c5429f853e2632004c00912e518e648689948bcf179c4c34637909a264a28cc9151329145e48889948a2b243c4ca4405880a2652289c517130112f611184bc8a2314444c044798a322602226c51313010f4e28a898087770024226403f9326235404a856c807b00fc01e898b08f2260a162c3d307762c9c57e8981161a2c4458082c515d22bac319c4ff13210eee58683ba8c5f342c29a8d0c82b7056c4c1462d84e609d410c462b8b661142314c9910f9e28a42b5405380a608722f0c5e115250eee1dd8b148837106c6f54625883637a22eac5d5157d05c60b88ace8c37061c4c24619931e19f43f587848c1f1bfc4c5460d930e18842f542ab99760aac65e460b97e218945f94609930e187c2a485ee8c0f342c3d88d0c8c0b20044c04091931609f4048827e8c0730b42828c2a8c0332ec3938cbc8bff183c4c442818502262a142c98b050a26d4140448d891a26022e3c45b0b8e087a0bcc179130917f63d687a9134117e64c9823908320d4a237c98909c211ba2fbc3c3025e0e422f2c6d508ea1bf22c5c5810b0e086a23fc96308fd14164c4865d130111c60fd81ec879707ec0f683a7834a068c10c42d789c21442169c2f70f62263a14ec29d13190ace2c4858b04350a561108470851b261c2f78a0f0bd50a2e4c485590c3e184a138ccbb056632f212fc9910f9d002e13885e504be0a2c1618b4b052a0f2c1d3800b051a0b4c16b8b2b165a2bf42828ae9163a2aec053897e8a0b2b0c56b85f715d62c7c5668505130117de5728ad315c62bdc5838b0d162d0e9e1d38af315fa2c121e5cafd07962c1c58c800b165917961318b7484e32e245c385e516ee09c45bc45e585862d1c1f3842707ab098c5b942c387aa17941dd8b1905860f2c58445e596520eec5868b1487770b0c57e8b04858b0a2457742c385120e9c57a4289877617942fb82c3058a178414445f78baa2b022f2c17115a117862f08981151e123454845e1931a2614548804f151d177e61c800718751776639800518e9176e4c88c810dca320a2ecc9911a8a200c6a144b18bb212c44c98dbd11ae36ea2ecc98b0bb212c44c98dbb11b236f22ecc9831b760ecc6de44b19b760ebc6de441b8836379c04a8de48837264c2588de708363792258c4b11329175e703825d1c110f3670780091c210f2e1d38af7079a05c41698ad4874f0f2c2eb85d5074d175e0b88ad28bab2aec4c38abd090a25fa2e9c5d318ce092c63245d3931a31943538c6689c7153c2f34175820e05fc0bc41719596138c5664071930a05c403881748ba3087c129821c8b97265449085bd122517264c981bd036e21322e3c6770e0516d620d89010819165e4c687130e3a12242cb821f0e5626822cbc7290b2d16c647188c1116916be45b8a2b116116962f689868b3b153c2f645978e5e087a15dc2bb0e4e262a2cacd9906fa366a0a7c99310a6287c42a41279302049c0a785128b0717944c3457f857a0ad410e441b883602544c94409881226522bdc823104a086a2bcc59d1305025649a89868097262c142804b13260d6c1a9809500fe08722bbc393073a267a2bac6430c8e25fc4c1803b017915ce4c9831b06aa08561ba8377043906c60fb81b1042a26822b8c0a3014a086219ac335066608621cfc395073e267a2b7c73b0e82087a2b6c84f132515ae3ea89908ad336644438d9a88871f644c843af875e233c4c5435781da0d5a1acc99306ee03b41ac438b9316263c2218785047a0e2a2b3c12b08cd157e1b689c506cd08fe4c782fb083e08fc170455d99c21dc467145578b6216b44d045398b5e16d44d045378d9a086a258cde51bce12c4492898e8a6b1f043dd821e805f00bc4bf4533905e20b410d429b85362632293cba51775146e4ff851a8a4b1e94502879e8a3b1e2c4c744c586321312287c7a5140e1e8a286c69d0f45142e4c2817b138a118a279c5430a7513c6092812d0a2d13be6e782591ba113b618f840c89d7200423244e389c62602274ccdf19e5139e6a882571aa513266f884c889cb27ac20544d18c322622256c4ad1bf513262568df8896f12dc4c744c7910221fc4d044c5883210320d3c989034e13144c344bb847e12ea262c61f0c3112ee3408992897312e44c144ab8956260a25cc1ad0352166225bc2e713c20ba224fc147093d12d66cc83791b3512c66f284231bcd12be3de89a0895b37d412d8df6895706640cd8598895317542e9821a82f705ec4c244a7900a1f4a252c7210e462682251c14f043d128634e871286af0d5c4f08358893f070410f44938d9622ca248c4071329123e13582670431121603e84c5131d11f64c9835306b601fc1ba821c889f) (ReplayFast.packedGroup 6 0x263c4998618847708f411d898e8ebb238c45e88b88eb7156430b4759917e22e23abc97f006a034405e4755930605744df816281a70354069899e8d2b19bc34a866c8ea711d414a433190720cc44ca475184fe277c14143879326194432b86790a9a087a0e4c657039215b203ec98f00fa0e1a3a7c81d103e086a3a6c6730cd91d2e32185850c7d171e2e3898a8e931354310874789a2284430a47459106221410f407d80fa25fa262c585118e22ea036c4c5132901ae036806b08051d06197832d043105660ac89c902b51cfe0bf818304391cf64c5823908470eb413e440f8832103a04ac0950846264a0a0c033028200b239dc4f509790c2e18587eb131d19fe34e866c88c31b8c32e430788c21f94183898e88c31fa44c5423d847a19fc4c5425d8fce097432584608e6725fc06189bb01791b1e4bf80cb0d8b01ec05f46c39b3a10ca360cd751b110fe66b28d3907f11afe6888d248d7b339c67d46bb9982335a1c7c38f19551ae664a8caa8bbf325465845db8bbe176a32fcbf71815180e5fb8c108bc30f6c5f045dd97962f822eccbcb17cd0f3e1e78bba84c7098c5cb45d796fa2e5a2eac2631721174e5be8b908ba317446cf86c71b0d17462e886c71b1517462e985d10d8a359a2e9c5d91aed17462e883f90d8634ea2e8c5530d82349a2a9c5530d7e344a2a9c5470d7a33f22a3c5470d7633a22a3c42b0d723362215c3d10c06330a1e8c38f0bba32b21c7c547071e0f442158c5c8a8f174c64b438f8a8e0e3c2f08c228a8f14ec2eb8c0c8a770fac2ea8bf887d70f6c2a98be287b70f6c2a38bcc87b70f3c29d8bbc879f0af41f58ba6857b098c1ed8b9280eb088c009843b00e9098e1e7826316fd0ad615e872d0e6a0ad42e8449d8cbe127224dc80d09351a4647986908d5b255c44e468f92ae1a3a2b1c9570ac513364ab84cc8d17259444d453192ca1ab224bc965092d13ce4b2874489df258c44c44b192c61f1221ac9630d150c464b18530861f258c3f7424f861e093a07cc43501f10a261448b11062213cc59243cf85120f3c2778b12883712c420d46eb89621baa373c6e70dd51cc66cb8daa8e5f36546d5472b9b2e36a2394cd951b511c9e6b68d828e4335b46c0471f9a5e10c238ecd091a3d1c6e6838d1e8e33341c68e471799be33d238accb719991c4e65c8ccc8e1732e4667470587ee3282194cc1706511c0e60c83288e032fb460146ff97de301237ecbc317ad002e0058bb28deb002c5d842898dea0a2457846f595da2c0a1e6cdff0799109e6fe83cc87cf37fc70143d59bfa380a161c2c317350d4e1618b9880170b0c0058b9c858b0d4c5c042c38dea0f5421383e7058a0b0c5a446f586a62e12378c35317050f3670083cc895b37cc256441b9bc6106a375cde1083518966ef86248dd3377431244b19b7212c2373cdb70961124e6da84928dbf36cc24944339b6210ca36acdaf08651b1e6b985d98d8a358a218cd41086110b669f842c89cf34f427385d91a95139e2738d588d8b1b0c3628d370bb2351a362c4e71aa91b0e69186c19a1e1afe67c86bd99ca1aee66a86b9997e180e65485dd8ba6324a1fbcc6307ed0f8e63083e287bf317c1ef45db98b60f422e9c42b0bb6177462c85d318d117762ee8c768bb7176c642432998520ca21dacc2707690e5e61283968bbf30841c7442b8bc210ac2ef8c1f0c0630ba2efc5df1879178660485d797ea17565ef85539792151e5dc853b97460fae5c783db84c62dea1e7cb230621098e279826307d60f6c5a08b21079d098e1318b6c89e72c3c277caed15fd05c65408170886f29fc0b843cd886e0f342eb8e0c879b0f3470a4437886e13bc2eb8e0a89df0f3470944b189de37342588dc289df13bc6eb44938926372c2588dc0892713bc6ea4433886637242588dbe886713bc6e94431886217646a7443189ce3572216c42d0bb23532216c4e71ab50fe61fc85d91a910fe62738d5687ef0fdc1fc85d318e10fe62ee8c7e87ef176c64643e387c60fdc2e98c6e87ef177463e43e38bb6322a1efc3df07c6174c63643e38bba31ea1efc5db19110f461e883df0ba631aa1efc5dd18f10f462ed8c8686530ca41e88603186d0f462ef8c44876b10cc1da860318690ed62ef8c42872f10c41cb860318650e5e2ef8c40871f10b41c7860318610e3e2ef8c3e86a70d4c1fc82c5168a0f8a1a9c26316e10c4618883f707be0f445a1431184c62dba0b8c3b502e217541cb8311071e1782046c553130d021e69a8d33010e34cc1838d34810f0d1c4c74083810e264c1288083011a0d4c1b18547022614ea18ec8cd09250396128831d01d60392276c995083213b21abc25109e50c6e4c9837706ad0896000822d0636089235bc251026e043407245ef93221f4450487d88bdb07b44e681f0881b261c2f78a010bd9101e4ca840d13aa101a278c4f11301102e20589948807100c4ca46b5881a265230bc6171311184e30989888bd717ac4c345e98bd2261a359c5ef130d185630a89888c2318444c44665800e19922d1c5a313050b8e171898e8cdb000433646af84b223fa354c8511325096e12d89608d3f001436346938e262632225c25d089502fe05f897e8d0f1e1c4c7438982260e22342c001044912ce00184b28d071c0c4c5445d88ba2632340c71b131919de38b898c8ce31f644c8466b8fa2))) (q (ReplayFast.packedGroup 6 0x245635086a306d9244e18387e105c503be077808d132518ce3198980921b32944c68cc5198e180464886b8822f1a0c08b81cb043d1d9627b87648b7f16fc4c440638176018c05e43d393020f4c5018478812f025c10e46a79306153c463859a891b1b6c486404f809e12344c6424b8d4e092c4c64911961a0a22487c48b0ea500fe4c98673007d2436402890b89fa1972484c985020e05fc0bb485184aa087a3e2c7c50f2221423e2c9930f22364c39885690f891fee3c887fa920f1e443e2471f810e1c7a1fcc7c7010e0fe2361c7910d851b563c886d489cf021c27346f186261bc22edc30b0bb50f7e18583de8a770c4c0b8853b18210f8e18583e28e0b0c2c382435386260d4a162c3130589098e0b8831304c50b0e18982c28a8f05c418583130a8e33ea1e8c313061605c41e8438f82e20c4c185838e8bc30c4c0b885e087d70c4c0b883ea885705c4189830b0856335a2eac17106261752480c171062614ec60543cf862605c41e742bd862605c415e4289862605c414443db862605c41ed8be68dfb002c37e46e78f221b9a20dc79108351bae3c886ea89271e4424946df8f221b7a393c7c70e4d1c863e38720885b021c2164431810e34c421848ff8f8e35a225dc7c71ad508f611e84bb131d23f64c884f70cb918d609b813b043118c631a8631043d23ee1538315133d23e606089b3017d0ad665d82b5197923de4c582a9006e0a0a242c485130d23d626c879e8ad336946d385691b0a3632479cd99112a366a477c17106262e341e74663860e198a153c2a5054e267a46fc6dd0ffa1f6a14fc439048a0a7a239c48708e60a5246ecca7131a332466588db855632bc6478c9891af331466382ab191e1ae2427c7911b26213c39886eb0dbe233e25686e9099222fa464c611142a17fa2dfc5bf130d22d646687d289ff13fc39947f7918a22e237ac6750ad9002e18986f50fee2e2c3fa88b500151fde1a9800a8feb14945bb47c79abe0cc46b04313967a1f1c59e8b3f0fea0c4c4c347f581de260a3e3c993011a2cfa3c8c7c7130905c60b8897e86171fd44c787910fee262a043c97f010e0c2c4c548bf9c0a0f3245ac2c50585136e27b84db0979017e030805f017d0efe1df8390914325fc05281fb006202ea16ac201086e179a167c2d5059e02ea44fc1b903961e8a023c047005e00b244ec1c1036e1e8a44ac8951126087a092c9871312188430681250c29226e17f8309133d226609e813f1161222618385ee910f2524415891687930f241e088b8910701344c08805131903de08f80f7043521f64c0887789ee13ec10d4875843614cc2ad846a816b02d405982e28f171e2c4c448739042245a438c94b12aa1ad2437c2dd05b602fa436c9830436162c2a0811490d700c40164119821604642264869860e198a1c3c0f701e214420e8c513021214420dec1bd03a1073e4c9898b043e0e1c33c81cf0d05145e4ca894b0a2d01160178045005921961e0839082df05bc0b6836a90c3261c30f854d0b49217e46b885d875e264a2f5c22f10ad06862f381a10bd5215e12386848463264c118822b0ada23144c54521812e0bf410e451f8a42147c4d042ad855a087242ac94b10a713843cd48519b261cc43e2884f896a3692426c54f10b121266c68da083272e7c0c98ba0908b2e342e9484182d61d5241ec3a9084120ee4c38621098620ba41cc9870c92187420644218842112a419cceb19fe3452418c03d0fde20be4c385e9141617aa144cafd051120b61a4836a905301ec39f47f1807a02ea21bc1fb0fe2261a0b8c437007a05c2413ccc5193232ba2d5cb9f0b562e8240dcd99112a366a020c0bf008202ea292cb9f030e2e8226bc983043a1cfc01a875488cb114429284650d36135c10f436786ce278c1b548178f5e135c3d04815920622c2409c3d5084d20465e38bce8a7b162c29e419d8c2a06742ff480f930e152432485a4901b0f244c24677891219da405c5410435200e0fd812b03dd1ffe4c3861f0fd51fee6c284b50e5236446d287c48fef315425d8c56861734cc1858d348feb315411e8c568f7b0dcc3de47f383fe07e44cf453d8a7a1982237c94b09c211bc0ce86148fcb18743f2475b9312187c3ad47f18a9e260a2cec1fb130608042ce89868fdf121405d47eb930e08040fd85a50a92260a3f4cb1f163a032c1e2c0d1043906a60d485a4877708441e283ba8fcb188c4d047d99a0634623c8cc550476315a124c2490d0904460888105089915e64c185790f211f5e22887a0822b166c08a85a08fab230446589a08fa7162c4584579941615e23e8cd7d0f9f36446d247c985a608723e3cdc50792371a3e2c6e70dbe12b437483d50992109a3dec371133d1ee6087811b08991ece34e8673104619b23d2c621043d1e7647186ae8f3308444cf4797930623342a786730b16167a3cac5b30b311e462cc859f04020984233478f8c1e286c31d41d183a21e8a251c98109c21e8423d84a30a251e36261878c877b0dc41de836a8f17188426c86148f13114410f86990f491e1e2b681a90ca11e160f589cb03e11e0e0d7819f0c2d1da633e81178c8e045c3414767873617da3b2c4dd09791d8e0fc820908cd06fe10f81cf037e18da04ac937012a263a09cc5e7027216923b0c9930e8a0e1a3afc9930742260c2a788d90cad1d263a489888c33) (q (ReplayFast.packedGroup 6 0x2ed42df8bb693b7363468a89da8dbb25046c846d78dae1b7410d465f8cbe176a4fbc993047210641ad49f58d7a1afa4f8cb1f163a14b429589a093df086c3364911922227b6574863315d51f2e5e88be50f9527a64aa8cb293cf26cc3e845c38b82170c10d49e3931e1f8428e47a789c21e9a35bc7410d6d19862c4866093c303bc2f3457f997615fc65e49df872e2fec60749dd9976214465e49db89ce35e2306c87712d9146628c8638834318340d0406785c6019c1754397938e0e5a2edc9c70bb50ed64e383b48e07271c3814329938e0ca21e8c9c707a10e3e4e3838e8857271c2154519942e14621d7c85f075e262a4ecc305131d275e1cc839090530bac1738233105126962098417030124e620b844a806b25fc01a87329023156c089893913091e3e41289a88b8f2ffc4ac860b1021116e4c5845b0b8e11dc3c7497187060e1410e491d92a6137c3cd4917973e16cc5d048878d321eac287473599761cd465e47cb97fa2f142ee47899ade35e2254c38509510e8e08a89710b410ab61d1885f131509c665d8cbd04e20ab2346c5a313fa1682077c0ef130d15be40b87888a63001410f44a987062472039c07306d90ece03f835a811302244c4411f93221b8c1d9408993220afc044800113ae261c08f85311322252c25489808a631c9c4c0438b997615bc65e411f929616f44398887131e269436d86e30da20adc26f8997023e1f343e5879b08f60e2c1c685310d1912a627d84f709520adc48b49d7857e263c491898693a716f444343b3932213ec393433793221b6c19b43af875e0ecc4c988c7130527460fd898312660b524e5c6230c25271e60e820718350b0e1618b8d172905f62918529043d048e091817d043526b627081d08487090c3424181830a06044cf49799172284c4574969874e0c8c33347d396f2175c4c18ba9175614945c585d28343068410f47b58a0a1852257c7b5095d1c9e4c888010cb91c8646387d284b724a412d46ff8dfe2fa45ed44f98646106420344f58dc622c2106c56d041a196225dc9950a2a286428c411b89ea13e415b410f8236043c23c4431886212ea1efc4310e410e5e1cb83de86a70d4c5d642c385862eba25dc4bb0e4d0fde25d8d7e87c70f8c18583f71945256e1f18c9e92ab0f8c64e442d9a5a10b2326c9551311081e326820712fd19364c1864d130d06fe4b48990823b261c4c989830a9e236409c85a10b4a04740d581be802b00544d642b9818a0ae23d9c4c10ec91a8606286a0891b12344c8420183f6080421b85a08ebf07ec10084370b3511be2378988846308bc11846cf8d9e1eca39dc3990ebd09be2e184c10e75050613781408bcb17944c544498892264a03ac00d00e90c9e139832690eb035c43a4949865a256a428c72d0afe1cd442844d39b32366c2ca8948897f16ec25f84d309791e3e3c7898a907b0c0c41e47518ea2262a344c23b12f21a222ebc6f10bad2716282865508cd1b16362897e932f16ec4cb48c9919226224e1c6e30dc2086a4e0c9470a310ea61d483a5133d26de2e28514936b0cd434248578cfa262a193c32710ad26ce695842c936304ec016c04d005926be1d8844a935b1d0442b4517932a248c2de85169357252c3d049a98a8a1982350c0af0d420ae2498c9310c79269e15b89a59246268e2de823c933b21d410d4965818226f405c432386420c8c10c45e7930e25942f342d5930e19342a7896505a9259e4c1899312ce1a9c2c3857a9337259c4c9499992aa252c20383191329265e260895c90eb02c405685b910e91c7e38f872092fb324464c42af855e0ac44cf496f92de181c4c7404f809e26124bdc81911ce131247fcd1509cf23fc69484e692ef22346cd4975973e14e45d04973973e06545d0462b973e2e842d5862a8b9f173c2e6821a92e306b410f496f9a160bf468648bf8042007c3f4897e8ad3264c6b78d791b261cc437384ad117e132437485690dbd25b64c886db100a1972496c92d0c790ac665d82b119790ae62bd86750cd90abe65e8cbb055e0ae44b5c98d0c02262a15dccbb13d232f2158c2bb0562263235fc6bf07f11b4e37082b28a6f1b4c29b41619306058c4db8160812b02544c3496984361b8432e4135826604d410c49678a9e231c2b64965942a160a4b1c7bd0192033c10a40938126087247cc98917b6182c5f28bfa8fa31b7c25d87d080d3369436f405d860e25fc031805d0076258a02ec98f12fe018c03d803111f201a402e84b682eb05d44c2405d8116017410c49638fc2262a1b0c36102f1023e1b1808f06d525864c3861f105d257e4c481d1033a128a4aec4df0979256e15f822b04ce215a4a7c99109fa253a4accc0117b62f924abc1f3137a07aa4a7c991100218a24a6c2190ae200b24a4c381133d18c65f8863117e50a064c181fb02b909fe4c5828113ba09fa2a8c399131503be07785511305251668c8da51a5636442168941897635f249fc3c30591234632288d10c7924f611d82e4927708cc10e493987820d8a49bc5030a02086a49ac98f046e0b92495c3070fc20b9a046c993011a18da11ec94b122d08ee11d823d13150b964c782eb13760b92493c2571341249632a85fe890b12144bf491f93060e8448d491d912a000c10e491b8076056a48cc6a10cd91d36145821e8d471a8435146cd8d9a1d32351c6a306c5) (ReplayFast.packedGroup 6 0x255435c4a8594460dba159c2b3103e086a3a3c74713112a0e00d8019003a135a540ccc90e2d29fe32f860b130d29ee4c385e114f529f63008c9094f7182c32f42818502260a42bc8570c8d29e64c68ca50c0227b253bc27104a60e2a47ccbcf11f1297e27087a094af263465382ab1499135626a84d087cf0f9c1e6460389fa297a1cbc60314ae0e5a216cd15085929d64ad8cb294e7345c2164a5994b20e2a503c20512711e363d7878c9233281c268474f8bb21f2a281c5030a0224dc3a784278cea24621eac3d5084d29c647c8a2c94432c7c0be8b1c91df28844774a6f93e6101233fc8230cfd1cd614485d28d7332cc330ccc9143518c64c0817d0856122422645cd963e034c58e453f904a173429f85550cc104ce52081330e6a1ae4318865e93b7323c4ed46199a2a364427383f68187030c05e8733090a1862536cd051a3129ae125855e944b254400449db8bbe29040998601194e1ae24b4c991100213f42b548cf93b6368209ac13508cd21ce6cc84a91b3520a64a588728e63252422082188ad30fdc2b48d91096a369439888ce8e0715c44bf4017931e0c144144013802e004c4b446b78346004c35b43e38e060f8a194c32907c51c1638187048f4b0ca438243e7895a0f9a1eac4ad07a91c5e3d28716943b1e946784a1b8f4a33ba1a9c35314390b0e1618a1c876b30541da49259756286a306c60d132113e627c8994857302bc15c401580220052441c317025e0e6c432481f903e2892046c08d13250e36441899081e703bc0794351809e0d42126c24b049903d607780f4869f013c1a7412384960e32080c1010245240658f8b1d14aa1fa2342c98909c22492120c2410d09176e48085da8d431a841594a699b4a299e6ed88ce94cb16dc31f483397f6180a3e5c8330f9514ee67b8cfe886733dc21943978a760e5a531c993118a19f42b64a6193221f84400856a94bf200435d45278a4e176252ec7e10da219c252dc991100221dc2b545538dbe1b542a94a3f8856184a3e9c7d31435287e2ef8a408267331c50f40eb930607ec09980ea937f14044e1483394ae2fea185cd19195e26cc662843110660c2a312c42b0c29132658f8b1d147e1fa21adc41b0daa12b431283e709920f321aac99306b626fc1aa47f993221f743fc86708eb71d243ad821e9083260c09581c31081296612a827094af182c5ee4a55800a05f2529c75502c603bc2b64a5192ae119c05283a69067287c41984e680b3016405d4a4f87ee36421b7c04f06dd17a63f285e8944b16e45124789997632f439a8788947b2de44c18985171a149451e415b930607ec0ad490d8ae211c215dca1f05762432526ccaf1481035658f80d51639292e01882188cd726443f086d10cd5056e4c1803b02b5033606689629493304c1da40939b3225c46cd405580aa024a523cba9143529164598a37115d290e26084da9483331450f428180760a0251fc25502f928f62e985268dcb1b944c844db8b76136a132c2a304c922162ac88850a9a187c2be44338e52340c2194a3b8a4e2f4251cc5270bb928d636a8a338c4a1322518cc9b195d28be67f8945998a287c67548099012287a219c945086528ae4a08ddb145528b66078396945736446d288cf8dbe233a514c8190fed209e4138a1e8f9f1ca44a087cf0865289e6cc8a191b3528962ad89a89447125c24049fb8a92103235dc7e10da21f6a137c4dd04dd0e3e1c783d10d7627e61558c8e93db1ae435d49c78c6625b44c041bb837606dc28e49b78b3603dc2f340fb81f614ca31ec64b0c79241e2dc85bb043523d64ca8923136d138e4c3893309c5001e00387d48adf201c2b748ef8f5e23d246bc50512ad213e4c389330a9e179a413cca7131a262c64882ab104d0486090821a8cff19d433f4553883618942a94813918a1b2c45d4809994e263464d8caf11ad002640480088ff720043ed47c784a6087a3e2c00308551e26396821e87f31a941fc46e9932a104421286b48aa712b4264881287f3201c27089530f350c4e37484c8861727ec1fb87c50ff61e220b8ccd313da27e44e383f9061605c418985531a4915a64fd85688f2327ec42745d193f227b4477443393f6241a043ccd313f227b44e3879106261f1c043830b02e2174421946bb99a61aea29dc9ed13f214ea38bccd30e2d13a666984e884c727b4131454799a627b44fc89c70a8d0e3e4f689f9071d17864f689f90bc10fae4f689f907d517564f685d4920327b44fc8900879f27b44fc83ce857b27b415e428993da0a22293c9f90a4d0f6e4fc89ed07b51bf64fc86fc801727e40058bc317b112b64fd84ac899327ec2644a1f99a6336a50ec9f91781286e4fc8bbe8f4b334c66e451b8a36144a1afc35b06be1ad2215c61f0f490f464fc8cd313da0f4435d89fd0855233e4fd86eb119d28664b882531129284601d80b8811b03bc3548a37011928361d7815c923723144c583af118e246c4c14a0b92e20d92504c80d078222ba502c9f913da175429387f5079d280e2ee86038c060e5a075c983007603aa500c3af11611d2e4f2827a81d7260c075815b875a056a028c6550b6e1d2a013c02700a2142a4f1c08100fe058a081c67d13c5039e08180e70ccd27fe4c583ad04f527f665282bb194d27ee6f6864d1bdd25665f5895890f3044c326887906cd06a60d781a893f3)))) (q (q (ReplayFast.packedGroup 6 0x6fc11282510ae12b3e1a3827c900b264436d8804959b2644301898a852b1b8c14a4acb91aa18da564c325138129ae4c3864310391176340845d14d52b1e4fe8a408db332bc52086d919792b161198282956f33ac52c8a4091af192429586648cd311d433447398e72235c4644aab93221f8452d40ab8156029c17149b9814a00cc016417b930a05e44dc817a88d313844a98468953b25b43358ca7192227a2547c98109c2200432a84fd0a251f1e2d587c7031523f6458875191fa0ada029c06300a61d4247cc987178a23e2250c4a11319112e0ff844a94df086c34e89ee8a2b208428a4a2f8c5e000c3e44a059306264c2a788c711de162c5024a178ffa2972501c4510d322ad24e0c3a11381273e326894b0805270613483be935726245ed860b140514564908514902715ec409485f914210ea18dc31b139d215e47188e90fc917de1d0844f10bd05fe31685f682cb05fc07681648cef2634392867685a7262c3f08856846f08dc16982e091df264c2a788c703911ebe343848501750ad64bf80bf018200f43af429f853e0872100c8c70401007e00f82b48e5b26042828a2f0a2118e64a389c1142e18e236cca4102661cb465d44d989b21ebc4a588ef1355172e4ca88210b9519fe36c867e8813265453784089517264c18c89cf9326087410a8ac490cb044c2ff439b93260e6c18d438d809e0e34349485f825e21923f6c0e101be28844c0435386a62e7c16182c516f22ddc4e78ba089c7263c4bf898b060a1fb21dbc98b10be0eda1a5c97f007a0d2a1a6c97f007a0d3211fc77504760b8411f84e28a6f14dc5554397872e261a29eca9d13050f6e058853c879f0f3c1ed402d802200b2503c3cf156d06ae0d589828bcb28dc2f249199516260a3c1c19f0f05004e007801285af0b5c4c048eb84d22a3a184c309140d040e081898e89cb20344754403932a1394201422584ce089239bc2050e6d185e4c489190c2d289632d8a248d6f003c35b47c98f92342a4e0c9c11329276e00e80190315007e011801f03151d664708758920b018c39f415982b2260a2dac5bf012a2414202445588aa16d24b1c9db1315214e4b1898e8aef0bcc2bb424f92a6214a0cbc2550c5d03f612780fc8243065c0904231845e264c04a82310a8a261a0dcc0c703712b1611b8354952f08ec17147c99a1a25bc3e4496384560b8a318c04908c5033630f8630818f258c06680c7042906e601a86c5042906de0db81b90c7514f62aa853c92e31964336897104960d9246cc82b11b100a60bc8029059120164c884fd100a097a4e4ca9702e727240b94ac3918e23144c1803b13150156033805505d526d64da8218844b091c112474793121f942db87469583341438e871f0e521b9c1f383130dbe36946c88941136614ee29d8d1a903b20744c348d991ce1b6c4bc485d91b22172039c07306c52afe6868d0b0c92192c55ec7b70f7e26822a3c4551296100a271c2f3133d05c62a386bf02e2181c671424389c60872113c227048508d64c9821d046a11f255dc03700c92ae636086c2956f0f6c5164ab58ffa143a250c7fd09412ace68b84e68aef0bec2bb4469900211a2551c23b045e08ac2b68aa31325012e033804a8e73262432a88c8835304e40d4821e8e6f0c241d5445b93161b2422d454393261b8c4e1857b0a850b6639c873705b12ac64bf807b05fe032405c478592fe0c1403141358ae21e140d28134955f26444e185ee8acf07ec2b34aad8432123c016c635005921163788985171a2e5442245c7979e26245f585c6826b07ec09a4a1192fe07ec5084a5d94ba2642555c21b10ee1d4a3e5c97f0fe61cca1edc9110de22e545238bd107b61f2c4c34aa9918e22c21cbc3eb072d176e5ee85da94f3323c53c4a5f822605e2210c0510256260a0c9c80114bd062e5cf8ba1130a064c0c543ab875610822b4cd850ad124b63f1892c954f260422a898909c2128a532c24b06c51f5e0ce87d68237046c134898b1532260239cc7e50e720b6247ac4fd14c919a64c588d510ad046e4c08987023601444c444e3842a09141b6411b9302138c4ca8987023623d22a8cb0d0ba9138e271898087670ecc33444e3888e2644271831f078604f42a84aa588f610aa54bc505152d15461c886030aa12a8e46a898a89c7138c4c04a658caa29922e0c4fd00a1138e4c884fd100215ac12f88ab130e09bc27185c11385138e4c989871266190c271877b13352a8640084a28893112410f44a383a2128a3c1c1af12321e0a54fc0411431207626084e28f3308243cc4427903a109a54ec993130e213c2a789330986053c0e483a295372c7c2958b1c8ed31da44c54a2f89c226220d5c9870a9216840d5840c940b0e8c32b4997940a17720c5c18b04390a6e024829a86fb17241d1418987020df44cf40ff8312267a074c4e7145e3452009c0e901fe004a280c501132d2a664c8880109fa18a2424cd85096a212254bc1130591211642287f5148d25de4bb8d988a97152c4c94a95822204642cf45e58bca15ea2a5c54b0c2218da549c473043518460cf81af0c21137626e879a92f71b6c4bd4a91809e1442547c3a10bed21162eb88451249150e2a1856c85af195416b4a8d820e0ddc1b34a8b9326037c071854b074618da3a7cbc5179e1d3c4c34a8997f60ed2543c6df19d6369467f86188d73) (q (ReplayFast.packedGroup 6 0x1c7618080628baf111c18f83908ad3218c505453b8bae24945c682fe86b335bc681871d0e3e264c6c28cff0a762b044d98d991b36206c2b48385127d08d61ac823482e705cc4c2485b978a216c4c3496594722e3439a485b93be216c3058bdd1471256e164873e92ab197c0c58a38927f139c5178d14927328e43fa85dc922320341e188b68cd319a44c546058c0a2a420e5c1c1039618ea47cc49f0bcd025e4c887fd0cb9016e4fb83b3012d016602d805885130a244928b8d0e69237623a857a8ca31bf432847d38bb2213c37f87a70fa5098e3d7826291a3332c50d48a39996287238bcccb0e2d224e6648a1c8c9f256c327488f92b632d243fc9550c9d216e5fe8a2c86a70d4c5e9400b86a6002a161c2c317a5213e1618bd48bb30b0c00545d18ba217622eec5d10bb91bc62e88bd08baf24442eb46d792221bc2144c2890bad13c6278821a8cd709a43354237846e263a1c6c04d07190f3e36b8a6e872f0f3c1cb412f825e2612422c92f11a11f6e0718a0287b7285c4c8426b84d626e2094c0d707b5039609480e48a3725944bf45198a362602181c519132907f618181fc89bb200426e47838f062622009c13700251cf640087da8df31bec37c859a8653213c6038b8d06a61cf41948bc514922f4c2e389111089213e3a78c91129e2602328c6ff0ca11f4e52483288ca3194419447cd919a1f1e36888b08f5f0a2437847a793122f6c30584ea82cb0eb40b2474f92221bc4161800b178a2f4c37f8705108a171a39ec00b0dfe2f145e9401d8042008c00e864d12a6090a2edc0030125039608680e487d70fac2ed471394f2262a346c68d13051c2e4c28505022627222edca7f0bb5115e4c8845308ae110a377c98b0c76183c11d89128ccb2ae451944d18c9219920d7c19f035e1342376c03d0076166a320c4e110021e6a0f4c5b70c8207a2261c9870986213a2e1c9890b6e19543a443839b32366c449838303ca260c29289848577295c15d8a40861b208c4c3857b0b8629aa102c30d040a26ba36ac4770af11ac63e6879a8983121426086a993b2214a34bc81b0c5d1a1e4a987a68cf721fc35745218a6a000c29042f592421022164c2f505de06020f8c2070c8607c2105c0dd01b2036c105885b040612a444b417382e60b22337cca7131a193c38a89f912a919664048cea805b15c410c862d006200b22ffc64d0bfd19462e38a48825f04bc49f40398072260a0cbc1970f910ec63768d0a83fb07f421f83b11271193e385871313fa32ca2e9cbc50b8d084e48887d3147a084a17fc9110ba50bc64c7807b05e20bfc174463f980e23e45164639972a291a1dac8f90769189e32c89928427261c5e2874f1355083e10981e7041e268228ec98f0a3a0d1c3d740918042008c00e899308322a2a029c0bd0122014a2e7c6db0da2270c4c6898b04a2252410c45c98ffa1a743cd439984d20e622c9ca1f19d504ce2ef813289e31a5c33789ee89d72fa45ff44af9116223c4d0449d8af62aa2188c4af043d06ee46281ba848326346528601149904ce563813283d3193c31f41e5922e1f1a0f0ca430c36270a0e9c6d1145106ee56183af0482262a06fc0df131100e601c818302b9058631c89948207329c4ad8cb30e1623742748a1b1a061c7438f87291a3226cc4a08d911b4a1b7c20d83d514661b546d08d8d1af2139c68a86ef19fd037e313898f1322037c31989810caa138440081d108a213ac31981e103d201444c9873d01be189c4bf898f1302138432a89911002074422882d7151e0c440f281d30b9e143c205894312a20254081898b093a263c4c9867b113e06f40dd8651132619ec0468a3704be172445488a30c7e06c4357859302c2260a24ec21f09e21a1c33a86a913221c3c09186b1093a097c371834e8d530cdc4c646519326194435480ef12351d2e3a589848c4f07840f4873d139e037c31989910b9f260432a84e1154114be270880108f50c462db898683b7262432a84e10339037e06f898d0c660cda06fc97f131207940ed8633014a028c4c8898110022a3c16b80df009e283a06fc219130a00044c8804f13121954400825501be036c12383c70592044c32e86e50db61b44371829d069e262c2e78439092a25a430b80cb062207dc313852e941f2614086874b878e0b2214fca650f4509063a58a0e845308a4120429b931a10e41e3829b053d125e24b834e958b0a8c5624a0f875e2b0c13e481f931a329c13887148e7b261c39e4761809e203416446598ca2283c32c473d8e7a16dc4c446ef99321bba39ec051132625fc05280a30e82145239dc89d0d11186e2c4881e855b0ab439d87611315058630d81608a2b14544ca46ef94ae33aa376cabd1a1901464c0863300a21b944c8880104bd0efe37786ed0b350146028898087330e641df418d831a267a028c94f00a103ae065807b01710146075898f12fe1b244c18633130e01444c446c993160c1401d873c8cd70e641e18390883f263c20f82f905c118c64c281830c61129e4c886c9094d03ae075897e881719344a5840a81d7260431980eb0cd6262c1d68983130e01444c440eb93022b3456880a50146260456686330cd603ac4c08633130e2b4a568cad1130d2b562ac84a295a701444c440eb930603ac01d8219010a09f41a3896895a32604402898d132218cc400826f023e) (ReplayFast.packedGroup 6 0x124c20d83d514661b0c1998086884f262c3f0845a88433264120412f8b56245c09743a1820e278c1b2402391262724451401b948207a400d80230741039e19780e6874313241f5436f8036008c1b7435983f6246a19dc2e719d50cce6cc8d9b117e1fb425441d7994a263453a81d680cb10e4032821c863f0cec41642f993221b6c3fc42e794720aee32f81e884df283452941e9993632bc15d416583f600ec0b241e181c227b2011c023004209c2070c0d901b60e2a00dc0e101c60e2a00cc019003609c20edc7e90ba9075e3308a7d13b1074e4ca85c50a29005e1648016830326244a587d6825f14c40c5411b9312182c5ed8a3b17ca20cc5e28a38821333dc67f4059931201644c189810b822642037c98f0302269439f807b05f20b9a02cc99100b226044c48427023604242df89530d0a075c097405980b2262c03789811312046c27e88190da219540e9875911ca138439e87df0e8d01be3f3884480b326244c0811b0b8625fc01d84271032042402789910b8213f421081fb03b60e844758269063e247c0ae806f066603bc0c3888500b224cc0f0844880b3263c18280591299076e4c489811322046c0f4898f11aa076a0f4c99102360d6430d881912a6140413789c3116222bc28188bd11ca07a42fe84571102188c12d4427931a20144c0411b823626421b7c4c90bb90d4648085d4869b36646cd897711e6224428f411b8236262c4c08a98861b188426a430b9bb61f3a08dc1090236263c185897f131a2524182803b03f6016406f81a3155903ae075897e8617260424642d3864a17da08dc11b1312042436b89810b822de429d884f0ba60ed410985bf12fe13f40fd8a43084e26342f08dad0556329c01d83291a4233dc3038a99100220a44b48c9104be376c183830b1386016467082510901046e4c5860313161b4446282d301e21f843b4836f131a0d4424a847f069a161408d830d15510dbe4c586d1118a19f43f086830e121c1c1b78825104624dc35d436f93161b4446282d301e219f43f084c506dd12064a489aa884f20144c043598c8a230c49642b3971a1cd2084c109132108f647088bd0cf5078624382b303c2109a084c989047a0424547423d8f1608f44c186430b0a1a9c1ac85c1131108f611e89808567290c159426f8da61a8211ec805131208f43c5898b009e2a3c4bf84fd03f610844c683c7100209bc01d825f12d2270c36983070a7e23d406f89090aea018c3ab8a55043908f64c8823d11aa262211ec9910f16154411e89830c86153c4c188c712f616142cd80f109020d2a2a8c55113211a1e4c5803b060a08e436489e513fd076e4c489530b6e20644bf803b0b86170440081db0e8a087c002869b14460ebc1d686868aa326043c5898b131e08f44bf85511032170c3a289890b8219542db897f007620044a9875b000a1a6c51183af0d0f189c0e086868bc30c94475423d932208f446a8988847b08f44c0435981e22a141a5423d8f1625fc11e8551130626441ac4551931e1b2437289ae847b08f44c6848c86b317044c4423d93221234690878b1316263c4688dad100213f40278cf70f0e19743728b8d19c625fc4c583290556329c38a84e909fa0f1c4c7830519222bf436b898917b6182c11e85c10842376c4c18b790a4a00ec29d884f0f4e25ac48482ff0fd228ec2a88be513d219841ac8ceb0bc2209a511c98309fa25fc182842103f6057439f807b0172032c54747878c8e19343c3898891a30c9447589830b8226222f0c833161a17822a8c52515fa1b5c5ca8a4715122f942a88a3a8867376c219423d8b6e248411e478b93022a623c3c5b70caa076c3c5821f0a5d191e198882108050c2e64c871509d227a446887191a060c2a0e7c9330cfa1e1c3f087690f1a073a1b7c7690c8e0dbc511834c93df260c5bb85ab13dd04ce32f813280d701ac35b4a7f809e044c0bb4a79897e086a537c52710b504be0278113025d05ce0898172855b264c09c82ac8ac7066c10f42ad8e8a0ab224cc563093129ae3138095152d2996368873c947b23142bd88b08637019c18d4a37951a090a516c18d04b20ec20a2c14b028a142a514cbc50b8d287650e84e6943f326436c410b821618ba414c921105128763e48d14943708e420c8066942f26ac505c98f060a01e450146af94ea23422d4c5a90d5d1b6664886d893b3326446046d9803e1b642d58a38803f32444c58caf0db2290400f8a38831b342c686819705f60bcc0c6495b931e08e420c82eb00ce256a085c5a90761041608581050b31230644789d88d1b152434648b391c623044594497947633ac53888268903125c24042eb931e08e420c82ea9407263c11c841905c524fe49f8d7891b734844d948d18cc2236c468499f885210944cf49fd8576258a4fcc8bf031501960c1804900c919ae5658992863f0c7c335424f900e093a0f5c5050caa07aa4f9c3a712ad26b66758ced13da338c3f08c9086cb0d944f9836892d72b144c548d59302200427e8655135918f646a892f0fce18f23c4c9ed0f82296217ac09505e91c2e30a870b0c2515fe6cc88911b350e2e1c5878913160aac4c6427184e215fc4b547179502272438b49ef8e6a28e24ecc66111a227264fe8cae93732aa44c9477d99c21df467149af932213f439349ab84d60862431c2070c8607b20a1c143008d))) (q (ReplayFast.packedGroup 6 0x16e44db865c82b3078447f8d6f149e12d40ac417196ee338c67b898d0c0212d46c280511af22124249841b07ce19945c68c8f19ee32942ee81710cbe276c389819713e9164e25a85928d1b270c39046798e5216163ec85848bb333fc2a689b30dba1cbc0768a6686ff0dfc0f045899922287a0f0ccf71b0a33fc2a689b30dba1cbc0768588803f3244652898d1312182c5ed8a39003e197c6758cff0a9a0f7c39484ad07aa0d4c36f8da50dba10b40f08a7286170f7c216830a89bf260c4c988c70a9e081c0e3875f022a0bd423a82d5024219cc33c890708561672090c993118e153c4cd86370662208c2bd81210a8e137c23d81a880b708e420c853505f6000c02d432393a623644c6882b128e263c20c813f026e04ec3e6843b131617c450583050472190c24783230002092402585d910291a164048a410cbe27bc53b468393061efc29a87b70aae1b520eec98f04720c140ee46038226016451f45d98dc6267448384df0d62021a025c8c7119a2174025405b8752016a2e0cd0b1a1a0bcc17d87f286b71b7c25a8d850a7e01441ad41e18c5e078435e42bb85122f3c4c48bdb14e2182c2ee82ba8b5b12445384241991e26243058bdb19c62f3c5388c99048233ac67f854d00a226cc52784310e5e29a21d8c4ad11fe0f9c527859285df323c4c5896319d633fc2a689b308621ca425683d506a61b7c6d28a4f11fe2acc686896f0f121af2085c98307622afc08585ad0da9062e4c7841912e60bbc0c545a7931e00344a4862313e513f64c188c70cba16bc4218823104a26da0acc7290b4d03b66c28da51b4e36646cd881b1b1a0e1449f4053924220844d1405199c6263c47f8ab31a1634344b786bd05ee25543894005932217644c0880109fa097c3728969068e180c4c58005132601444c089910b822622028c983075a00ec0fd815901da014402946818fb21c7c4d985519ae2264c6c284b50aa108d64c983ad046919ee413861a8cab32bc4a285d08c8b0f1c48445d98bb2260c4c7800513262604322894f0d0d19164c0899109fa263436d83388b8721242e14643801a263c21d8a168c4704dc006898f129210ec505863486b71c7c6bc872910920d6a177c99f05de24d2127c6a5049d186e67585d0831b369436e89b30fb203fe0c6800301fd162625685888bd70d4c1ea427384e617aa2e8c53f19fe1c7c2a685d08be3263c1828a028bb326444c085c11311004e00989aa8baf2764219426385121fd4131457593d21ca433085748ba31ca44d98a2a8b8b276464c853f195e1c7c39484ad07aa0d4c36f8da50dba26cc3ec85311a1a33fc3e08ab68b6f0da408385b68b87124c1a944b7931e01ec17e84b68b6f087417b89348b4f12b42d1cda50b1316241ea4585895a26cc2c283d48b2701a41a945518aa228aa2c4c6df06a515d625687d90aea0f9a2c2c7d106a515d64f38352897b32944c6871514fa21fa07fcd0b1a1a1f2417d82f301fd0c4e29f8cff0e3e14c439489b3097a1b741f38da50dbe0c4a2b4cb8d0e69042e4c1862f02161a321fbc3f70e5515464a0872a8a9b341468d453f9a061c6a298cd031a35147e2ec87008a071bf438044e78bb21bfa25ecdd90dcd0c4e6ec8312895b376c37343cd9bb61baa1a9cddb0625021e24284bc8017021c1a982c5172a0bfc4928bcf12b229244f486611a0634644d989411b222f944ef8c99195e29046758cff1a2a139c6bc8d8d1b4e124c519800b0dfe1c1443f84e90e321c7c397841b079a12b470242ad855a261a18dc31b131d0b5e16b8992839f073c4c54487829e121a280c64d0ad101ae035899482cb04ac0b243999436263a18bc5bd10510c36186898884eb0c5c1cc414384ea050a26ac4910ba109ae06e87da801b003413544c58d5e075a248c53b0de1019601d837706ea031c03244218a82168a07dc98d11ce25e407d8692883f0f1c51b4017854a005a131c263148d0f66326849080df1eec2644017931e01bc4d2801685e30bc40c4410b8c5e169c08543c59316323c210437f92c633aa0a6c14d12090dee4c688070d0106ae08a81390356087a16bc54d0f0618da164c37f06f61fa20eec439054e01ec20f41d392ee15fc49384d2800b00144c08a9882e71f7c33841318d9e086a075c17708c6044c28288c881bf26244a189ca817314e40bd4059930611dc3ca4005931200142c482c90262262c01d85b71322016437286d30db626fc280895d09be26344c78485078e0c144b58981151e200432a81fb01d62a4405c8909078901664c889811002242a002c2c90b6e26440e980050a02260440084fd100a0b5c12f898d009e01644e183c703ba05cc3c7400587b2262c164803b0b6e26440e9898f13022a3c40084fd03f60b5c06f8785009e016421e873303ba1d94285873f000a05f432e853f13850f6609582c99322260c2e089808467263c047823305920f641f682e4894f260c23f830f09c6234c2cd8115069512562f885f30f35123632f8592890f29ac32b445b803227b216bc98109fa0b5a072c1a301c904266b889931bb633b46828d19136625043c88d7909ce042468a44279316233421343c3827a0f0c13a85d686ff1fa41bf85cc88af0c1c253434d92ee15fc195834c8893323c4c5898d194a180435c433385fe262c4c68601194a323c51c865f0e261af435f86c11b46) (q (ReplayFast.packedGroup 6 0x4bc51c8b8d05fd02be4c0898d13221b6c05784f7012d02be002898119c62644103841d1ade153c46380d3015e032c1e081a50346113c1c88393022a33dc4c68c07161a1ebc5bb82890fa6213c2e983b5097a329431f8a750d42131429f8d210e3e07fc3b18bc50b7e0c5c6c284e1131e0c142bd812d074e011451381970e521f644d986dd1b4a0f341ea8353092636846c68d7911fe33fc6758afd05762c7406a87ed0166267c2438407074602544774141914e1834000869d074e0e340a04483994a2634373858884db069419287410442032a071c8bf0fda038a096c001025a1aa2065c54f131a301c58687af16ee0a243e9884f0ba60ed425e8ca50c7e29d43508d21178a2f6c18b8dad019602c40628a5b171a1be436c40cb8db61272057cd6f040e33dc4c68005180e2c343d78b7705121f4c42785d3076a12f4652863f14ea1a8467184c50a7e06940d185bf130213844c886db131e088424583a7019608ac3548dad012a0f0413689b50722092c057441d840e068c2df898109c226344c886db131e0c1440383190daa0884019841d090613dc04b44838b021b6c2bd858b079e13c434e884b05aa16742428495019a146a20ec1a301a6069418c86eb1302263410389910a9e1b6c40384fc81a733dc4c68005180e2c343d78b7705121f4c42785d3076a12f4652863f14ea1a8467184c50a7e2f140d281a30b7e264418b8d21130213844c7813d027e077c09d81c70c6a36b421d8741083a19243258afd0906071c0ef85bf062e138436d898f060a201c2f8806d0dd220f4242842909b6127427d848b052a11e4288803d0cb602f4069852d04b21f9435989a0890735bc38f81e119d60aec58f8b1d117e14a4068809309051ace494882e8d1f068c2df84db09c226342e4858b1326081c23e86b30442202a090c325139d02a616a88c70a9e1d7c54a81210dee02a41a544cd900e13ec245872c8907065c361412d812a047609c8a0481c704bc51c40cb840e04540d285bf062e13844c68cf7074e1d0435480950ffe04e431788f30d8502be08e837a8153120c266868f0152031439d40a98af601f40e481470a1a1a2200fcca5178a2c343d782c316ee0a242e38a49192227a46b788c70a9e045418b8ce30ca212f42748bcf1b0a13844c6880719ee02a405784fb091611e45c6812d0196034439a807d11e604bc4ee81970a4e216c26786610e323264348801f01c61a2448c47079306201c05680af0916161c4db872c8e0b19fc380c58b09391a2e08f82b689e7264c6b8860719ee132c67084e90e321c7c2a889b30fb2075c53844cb8ee210644cc87a08417264c4c7830505aa195c242814705d201f417e84cb10a213cc345820b0e851bfe4c884f7012d0ea64c7841906320c142708983131a201c17585f1133212142e484db07520b54421872087531e8417982fb0f7a0ea44fb405b85e6016a357c331063226e22b7c9830a9e231c171440d8c0e33dc21d8ce109d21c6420d40098f6613844c185c90b16260c3578a430db613842e481930ade1eb43d486fd015a15044368839081a232c3ea88570cb6002237ec8771525106e521860719ee348438f87290a7618fc26287d913661b746d286df08360f541a986f1823e269a36ccc9116ee260c652898d19ee301c29d82ff0c7e131464c853f0d931b6426a45f5944e15ce0cb867887671d94146857b085613c429785f506ad0b8e17286c905c501564c7823908320c6427083051306263417585f110e21b4c24285c90eca086c2a086b3119a21741d9827b00aa142a23ec98f0472106418c84e10b7e081c1828983131a10ec1d3839905d617c443886d3090a11f430480030a6a064a23ec47d0ae60ebc07786a88dd70f0422789d68dcf260c2c0898d0d9e1832369c98f083213842f88871090a172436946d59306231c2a7898f083213842df843b074e17c400086a9090a1b4e3b2858a883b260c463854f131e1bb4354843d08391aa64c7822b0d520b9443886c9890a1aca361cd850fb20f7c39484ad07aa0d4c36f8da50dba34844d9425585ee2af410e85b104aa20942bd853510ee11ca0c7cb9f1742063c0c546b39306045435986090d8314d421586998d321e7a35dc1370346255a35cc7e30c9624c2236c46d13051a4e4c188c70a9e26443fe86db0ce2291445987e311d21c3455a846d8bfa192423685a08d030a243d7884f0b8e2924328864f1ae2182c690860719ee09ac1ed8c9115fa32642ee888f0e2e04cc38c80230d0113666d681e089ab1c7c67581e08343106421d840881f72ddc5e284d5194a1ebc144884f0922256452489e9131a1ff43038cf70db636b44c1860b04d603ec4ef86a119321c6465781011ae21c7c0d085bd0aa226cc3ec8023057506866c28993096a1ca46b88bc509aa182c4ef898d04d61ebc144884f09222564524860719ee329435784d9131a075c0118ce10efa29043bf80e1034113663ec89b30aa21b7426c8da507161b7c520841b07ce28d44248d7911fe33fc4d6865f0bba2f6a080c67f0d2616e408086b88d4b07a44d685d081f72634352891d01f51ae64c1854f1266231c33f89b68d6319fc349c9830a9e24cc40e86928d5f187c4fd46939306162c46381aa8047224c34980228d432a0438b86938c0225f2332c67f1306231c2a7893313221b6c13587fd0356) (ReplayFast.packedGroup 6 0x201c09e813b0c6a36b421d800110a6121426d811f0436009c1fa88fd0d1621740258a090105009e4c7830513260bac5e28b77096a35c46c28ce3194a33dc25683d506a61b7c6d286dd13661f642988d0d19fe1eec17b8ceb09922bf415d401f930213844c8898f131a001400f812b03f6009c2df847103e6029405184cd0e82241c4e785c8804f007c01d81fb025626044c68991131e0c1405780270b2216342c789c70151009e3058b0d0f5e001400f8bdb0a3e04ac2928991062e34846c28981131a09b427086db131e0c146718807194a33dc60381a3034a2f1416187a714920f8c25e84e9019a18cc0ea80a50ae22e3421d8741045618e42fb863f1b5a131429f802719ee338c00287af178a0b0c3d3860b17b6147c6038a4907c612f42748ca5098a14fc6d6898f171a14946c2898d096a10640b285f10156121458e8afd0baa28e432f81e919d633fc2a689b308621ca425683d506a61b7c6d28a4f11fe28bc3048961157e210c2d840279ade1c7c0f08ceb03d2197c51c8097014e192c57e85d5163e2c74294834d004e15ca053c54f01ba138458f8b1d0a52029c05582e9012a169443085f30d81037657e85d4819b2644066898d0db60c9435740cd800a26044c68991003e200c266898f060a07ec01d80bb090a136c0d281a30db617dc24e40af800a07ec095898109c2201c23881f30c66029405185050e8207444e780d28153161c2a7898d04da138436d8807138a02ec24284db0bce0a34304858b0af624a449786210c3a1a7434a8597043e238c24487b9065612ca04bcd8519ee14440e8804f0a16060c2fa40458632263c20c84e1100e21c405787b501ba074406684fe803f025c6718005180e2c343d78b770512007c0528991062e263c05187d3109e1e9c52484bd09d22604270898d008a1d044e785c9171a1cd4690860b194a33dc48384cd15fa1aec4ab81a1027a2f146b78dad179e29c426280cb0a7e135204bc00513022634403898f09c2011400f8633014a028c3a089cf137a038c0028981131a201c4c784e1062e011400f8633014a028c3a089cf012e35bc6908cf719c6301c58687af16ee0a243e9884f0f4e292425e84e9194a2f145e78a71098a14fc38f8b8d0e6a182c09e8dad03c202a467540e383e614144af40a995fa032a04bc1a10d7614144af401f808a2c343d78b770512213c4c88317118e153c690898109c2338c4c7898d100e329467b8005180e17b41038bc50b8e19445e78a49097a13a400f858704c216045c6895703d62f6c5388735098a14fc0e980970b76241c09885c91922273c64c8319064a050204bc3171a4213844c6880719ee120c071401f99c62c343d78b770512213c0028c07008a2f1432885c7149212f42748bcf13220c5c690898109c226344c78ca519ee025c2dd85b9003e0afc160863517b629c44ab84c5099a14fc48381310b9232444e78c99171a0c6419287350281007e04b8045000a17b4103854f118e1bb44c88317130213844c686db131e0c144038c0705ea102416a8419090a030405484fb09161c1c3a9801f12ae04f46d640a9840e241c05485fb0b91074e08c81110b3105066b78dad0d91025e02280050bda081c463854f022a338c58687af16ee0a244278c07178a19442e38a49097a13a45e783171a422604270860b131a263c4038ca519ee025c15f82c10c6a29c44ab84c50a7e04b4071cceb19fe15344d9843101a6273c18c83251ade1362069caa50f69025e18b84e1131a201c17a84090b3a106421588ef0662273c23d40459322263436d80450c66025a065cbdb03d20aec071865e808b034c00281a30b7e2604270898d13221b6c4c78305100e011423389c5099a032c2c081411ade035421d80330176121426d857b079e13c442581d3105d05060028981131a264436d80cb0b0205046d68b0d16ee2e3439a8cf7180e1ebc14487d3109e174c1da84bd194a18fc53a86a119c6131429f8bc517b60c5c690871f03c2120c67541d3819a02f206ac3190da5032e0028981131a2644069804508ce133410889c50ec633dc6038b0d0f5e2ddc14487d3109e174c1da84bd194a18fc53a86a119c6131429f8bc5034a068c2df88c70a9e348427086db131e201c54a80d51ade1c7c0e986ed0195074e18b8d211b0a26044c6826d0c16338c4c78b0d19ee001460386490c9604b46758cff03c215346d689b307820c9422783910dba0e7439780ed03a60f341ea8353092636846c68d7911fe342c2bb8d0c84db23a4512412d95fa2f6c65281e90576197c45f87ed025e0acc51c40d5800a260423384cd138a06940d1831709c21b6c4c7830506321bac057843b006610f426d849c819710f41d940af931e10642df82eb00da2664217819d085614d434c404599ee26340028c07161a1ebc5bb82890fa6213c2e983b5097a329431f8a750d42338c262853f178a2f6c4c883171a421b6c4c0841d1ade1c7c0228581171a1cd42418ceb03c205046d6404599ee26340028c07161a1ebc5bb82890fa6182c42785d3076a12f4652863f14ea1a8467184c50a7e348420e8d6f0e3e081c0698bc517b606940d18991062e231c2a78d85131e260408a826d015e10ec11080cb089e011457e8a27032e1ca43ec89b30dba36941e683d506a6124c6d08d8d1af223fc67f8ceb03d20aec32f88bf0fda))))) (q (q (q (ReplayFast.packedGroup 6 0x1e843df87b708be001c13687b70f7e117c3dd84e10db6201c27d848b08e60a541c3856b0a6a10ac3298549041e160a003c907043618242a0805b000e0b8a012c98d138e153c4c0898d000a007c4c886db0dfe111c13684e1131e0c144038025025607ec01d8567138a02ec2668485093a15ec2c085910b1a163c2c5875d037e02a42f3850d0ce213fc50a88d7041d009600f8005088e26444c68b8d062e231c2a78d211b5a260436d86ff1b0a09b4270860b131e338c58687af100e329467b8c0716ee0a2439a884f004a35bc0138045000a260467b898d194a201c4c78ce31322182c2708d85003e111c36d86ff1a420c5c5868b7705122e3439a80251ade009c3b187af109e231c2a78dad087e11141828c07040e07145e285c7179e194452484bd09d200ac36d898109f61972015c49d0af616042c588b90eba13c409883cf0d3a1724286867104762bf401583e100aa08ec4c78d9b09a6211c17980330bcd015602a81d714e101560028bc51b0a338c4c78c070a7e1c7c2e8872919d612b41f383530dbe369436e89b30fb2342c2e082f7056225cc2648a4107d616b4518402b994a301c14487af109e2f142e38a49192227a457e81e70792338c32884bd09d235bc5c6898f060a33dc02a8207131e0c144c680950826179c105848506f60ba402782fd05e60bdc285807100561fca02ac06705ca02d417d87c1163a0abc097887307d60e5c33086a4808b119c4e284cd0fa61e9c24e857b149216042c5875d097a0f3c2e4850d09d219c44a181e715fa117c0e987af0512213c3d38a490a9e182c5e28bcf14e213140658ceb0ba2366c40d884711f100ce24282e08057064410e4027961a1ebc4278dad0db60c14603813f039a127427d848b08e61d4c14a8479192200f4363874f017a03442918bc5144e04bc4ee85c7179e149c38a8a4913be13a42628c990ca90096463854f13022634002801f13221b6c37f843f088a111c13684e1131e201c20c8319004a1d8c01583ed057e197433884fb093a15ec2c0858b0eba0f241e785c90a1a212c4a181e7004e212c4c78239060a0b542428237047e0e941b883bd06ba157c083810d01ea03f4126402788be009c21d810d063e1ada015c005131a264400f80250ec6263c20c89810db61bfc21f8445088e13844cc83a90b92119c2c584cd0939009e019843d0bcd00964c78419118e153c4c086db0dfe111c13684e1060a201c09f81370276073444c88b3148a127421d883f1046210c27d848b052a0e1c4cc839905d617c42b58479007a194c24281f7017a179c068864b0362215c12a825a803f26344c88005003e260c095802519c600146038b0d0f5e007c4c181fb16f20a243e9884f0f4e292425e84e917b6263c0fe803b02561494690860b060a329467b8213034606942628bc50a7e0b4c6d68027014a10ec5c687351472197c0f48ceb19fe15344d984310056260c4c7831703c235bc3aa806d0852256a015c993012205941cc84d6804f007c4c1803b03f604ac4c78305017601ec0138991131a001400f8983034606941698dad19ee338c6038b0d0f5e2de414487d3109e1e9c52484bd09d2329410984c50a7e2f145ed85251a42182c18b802b130200144c1812b03f6271440185bf0076263c18283191082056c3aa8045069205a41f8836a80572e346b787350e3e0cec0f04027932602440b284d6804b11c4025401f93222634002801f004a04ac01389930632263c1d685f9029608e420c835501ca07f401d812b131a264436d83051302201c2df81a50bee020c31981d5014a051421d804f01aa0c6c015827b119a1d4c47e805500d9020e00281fb1006084406380bc804f012c2384025803e264c18c898109c226444c7898d100e001401289cf0b92012c2f68083004e161c2c081eb120e21dc4af4083930213844c68991131e007c4c98319004a273c2e48807000a17b4103802712ae07ac266890701a6257c08c8111084221da02ac35f06c1012e31986db0671009e0fc81ff063226344c886db131e260409e8137027610ec20784290751009658687af16ee0a24427801f132612d46b88d211b0a182c4c689910db6338c6528cf71302001460381a3034a174c1da863f17b61f4c5e284bd14ea1a84262853f0e3e1ca40128ce305121ebc42785d3076a329426285bf063212d46c2898d19ee09843698b8d0dd6100439a8dad095a0f541a986df1b4a1b744d987d90a62342c686896f19fe1f04675812f05cd00960128633067100966c2801f132612d46b88d2119ee26340028c07161a1ebc5bb82890fa6213c2e983b5097a329431f8a750d42338c262853f0e3e1ca45e281a503460c644c78419060a260401386eb1b5a009420084ad07aa0d4c36f8da50dba26cc3ec85311a16343467f82cb0f7608dc67584c915fa0aea012c01f004e00944c98005034626344c889810442133423e8466804b264c00283190ec626342df898f083226042708991060a201c4cc839905d6020c4c985f1090a263c18282eb083226640d185bf063208e410381c308fa02dc3478055004a012a041c467138a08440ce805b0f41009e6c2801f132612d46b88d2119ee26340028c07161a1ebc5bb82890fa6213c2e983b5097a329431f8a750d42338c262853f0e3e1ca40d281a30b7e0c644c78239083226044c886db060a) (q (ReplayFast.packedGroup 6 0x257c54a858110ed035625a8a831b4a065c03386bf092635ec42440cd99c633dc39a80511af2363419986971b41032e270852f0c4902d63d78b8d0c7102be4c78419118a00144c084e10d96201c0368871032614bc069842b088604d4309842f0fbe08bc32982e50f7e14d455e84a5033612bc3ce40ab8a5e064c4c1854f119a138435381150b4211d421583b30c26051c2b140a9930623346858d0d02161a0c4718723111616a2053c9830a9e233435381150fe211d424283b2812f260c46685bf09c2263c20c822f10e215bc17281930c921edc3418abd095e238c39185a880cf0f342f5404586320ffc6b781e0805732941e2801e8037361439781e1095a35bc2c983d4800f26044c6800707f22622003c989000e2634002802b130604ac4c889c7003611c46038567161a1ebc5bc8289109e1e9c52487d3097a26040fd803b0db6201c338834700c634842238dad148613344d3826d09c22f145e780450cfe241c0544045932613cc541831907c208d2015c01b1302001c4c8898d000a271c52186db0c0e2c343d78807194a33dc6038045005607ec01d856708e208442668447134e36b43828d2107b619c44c98d7100ce32441a3816519c21d3c03182710e2a13a438c871f0aa226cc3ec866113d229243d38bc5058500ae00389811322290c4c6833709f6269c1ed8c910e9e1b6c40386711a422c343d78b770512213c022801b15fa00144e3826b09c2182c6c28ca519ee301c5e285c7179e292425e802b0e0a040422388628057264c6b884b5012e111c6d680a7120e1a743d18b8d0aba1cd4274802a814f2f145bb8c071b5a0a245e78a43131a0cdc27d89a70db62f6c53880a70d0222cc4718b1f0b16141c25040a785122f3c521833709f6269c36d88070ce21f8c17c826d04d613845ed8a710d022c7c54d8a210a1226844a1819c812f0c6425a8ca513d200143b18d850c0e263467b8981180e17b44ab8863006607fc5388211010633843508c990816131438c8caf08221f6438f82af13661ca4520807b8dba01566758da519fe0f3447f83d51af2170a022c981000e26444c68afd04da1b6c5868807000a301c09e813f025622cc69083db066e0be43388c910fc61d3c022864915361ebc5bb8289109e2f142e38a49097a03ea022c9a10bfa025a00dc98d000a264400389c7130209b45218607161a201c2df89d5034606940558005034a068c4ea898d1322001c4e3898114861b6c3038b0d014e006c2b382d3099a269c3828d2100f5006e0538005161a1ebc5e282c30f4e182c5ed851f180e29241f184bd034a068c4ea85bf131a264400389c7130209ac3038ca519ee2ddc144863f14ea1a8400d871900461f6402a85bf1486153c499867f0d6220ec103804480ab264c6b883190dd60f7c6d680af1486252c4d384fb00a902be46d85508157260c09581fb0ace0b4c26689a70152348403d40a980761b6c499867f0af6086c3ae854505f219c41a387e30fde17a2053c005161a1ebc5e282c30f4e182c5ed851f180e29241f184bd034627542df8981000e26444c686db09c236143038807194a33dc09e813f025604ec6d68b77051218fc53a86a10e32029c36d88b304da290c2a788c70e0a20e435c84fb11be114c2368096814f264c6b884b5081a19c420d84cb19c1025e4a18192810713842e48907001101ee0028525132606940d183190dd636b43d78bc505861e9c3058bdb0a3e301c52483e3097a12d46b88d8519ee159c108806719c213a438c871f0e5212b41ea83530dbe369436e89b30fb2075c31f8b8d0c71019e4c983ad007607ec18c81fd0e66031c4fb405589c2201c004895f040e2712022c58b118e13844038467138a133454a821b0af604a410f40399932293400f4033939e1dc40c9401f9b0a33dc26287d9136610c46758cff02b1006e305812c800f26244c68981049e26344c886db131e2604403801f088a10fc003898303f600ec019898d0036271a019c993083208e418c83550cba031c27f401b800e260c01d800503f604ac00f843f088a111c6c28991131e0c146718b0d131a26042b38763138a133405d807b178a006c6b783190eaa05ac0b482330e7d006e0028c070f5e2de4144884f0f4e29246528bcf14e213143e984bd09d20c5c4c1803b03f604ac2928d211b5a263436d86ff100e33dc01980d70d9e06fc64884ff15fa2e3464c8caf003633ac01285d080671ebc5bc8289109e1e9c5248bcf14e213142bd8bdb130614946d6860b120e086c5c687351472197c0f48ceb0ba221cc049830d0072054c50040258126033c2694007931a264436d8981100e001c319865c800f00944c98319131e08e420c801f087e1114182800703f600ec1aa80c70179001e012801f088e26344c886db087e111400380331302263440384fb0cb900ce0198ce3161a1ebc5bb8289109e00146038bc50ca2171c52484bd09d2007c57e83fb004a264c25a8d711a42111c6d68d850c16329467b8b8d0e6a00aa019c0050ec6264c18c898f083226042708305131a201c1d4899907320bac4e285c9120e067402d87a080570a243d7884f0b8e29245e78a71098a032c30d402790da0d2c2cd4007804a264c18c898f0472106400f8447130226344c886db0dfe111413684e1060a201c09f8137027622cc21d899907320bac2f885c9090a) (ReplayFast.packedGroup 6 0x262c0158991138e159c4c4898115fa149458680b50c7e3294647860b0f5e213c2e983b513d20f140118ce319d633dc67f854d0c02301c5ed851f0f4a1c54350853f1a4226cc21886cb100e19c43ef87e70dfe263c4448bc50346275413684e1099a07ec0958d85062e04c45c6854501be2de405387350cbe01443898a4f0d7a1cbc00d8dad064a03346b78a8301aa220c05784890e4a01741f8821508b902be00289d5000e262c015898d1322271c2b389891302149458680b50c7e0f146718ceb1a423294647860b0f5e213c2e983b513d2008c67b8cff0a9a18046038bdb0a3e1e9438a86a10a7e26cc21883171b0a2f1436584cd0dfe2e34270826d131e222440386710fce1f7c098854501be2de439a8051149e006c6d68325034616fc28280af09da19dc42b842e806b264c6b883190832038c4c983ab1312000c01a80410196031c07e887081c7038c1cd888300ba2a2a071ccf719fe153469089b31b0a1b7425a8da5131a262c36586ff09c2301c6d680e306b62de45c6873480df11c42238dad1a420f6c37f8671131e338c3f387df020e02440378993096a35c4652898d131618046478c0717b61ebc4c4860b0a3e1e9438a84e9171a18e442784eb149211240718ceb078a29c45e28bce80df2de4037894b0b7a042a037cd7119ee32944c6898b0c02323c5ed87af1312182c28f87a50e2a13a4144884f09d62924224853f0e3e264c25a8d850ba2154467589b3078a1f645388d0b1a1a01bc248410b931213844c686cb100e034c3da88570ced041e4c486cb118a1b3c098857b147a22e4483815310ae185a07ec2d106a9038e67b8dad0ba20adc4a585c91169033667b873500a2338c6c280ed1af2019c6c6849306663684066896f0bb5037e36781a313aa16fc4c4858b01ea204c19288e310ae1ed44a1845f051a1694242885f08a9029e5ed82b3147100ae4c48007131626341ed8981131a001c4c589831322038c24486cb0e4a0dec34e80a7119a11dc30787df0fce00ac13684e101fa111c37f860d0b1622d42a0815f0b3e155c06f40fd800a271c4c08983119a1b2c2f682070dfe25b427d886c81c7338c4c78981131a264413684e116ee0b144c18d85000e262c3658601191e201c6528cf7000a301c29d884f09ce1e9438a84e901c6111c6d68d210dfe25b43388b8d09f61f9c3ef82ff01ea264c6b884b5020e16f448385c9128625d43d38a3b149229c422480fc820f263c4c680071316260c00280e3088e260436586ff132225b427d80f51326106425a8d7116ee2e3417f88070ce21f7c3f38d211b5a338c6528601191e301c162853b109e139c3d2871509d209b46c28cf7020e0fec085894312ea28ec4ac8a490892174467583c5178a29ba085c6cb0dfe13842e4852f116a1834215815f0c25041e36586ff12da13ec07a899309c226642e4852f116a1834215815f0c25040627d890e81fb0f1430d40f58d961b3c38040e3931a00144c889c70056260413684e1000e262c4c188cd0d96201c2f680e3005626340028991138e17b41038983000e262c3658981100e1b3c053865d0dfe13ec2c580ab024228f2071c9930632273c2e4852f014e10ac06989570d7604f409f813b113222cc0d0843b1206097420787eb01f9029e2dd85b9120e162c245853680572634003898b07b600ac6b8898d000e262c3008ca5191e0014603860b16ee0b145ed851f0f4a1c545e282c30f4e29244f48a8113aa26044c88983119a1b2c4038cf719c6112429f80a70912245c33b872508b211dc1bd8b8d0476183c125869d05fe18e43f387df023628e442b83c50cbe33ac3898cff0d7a153453983df11c620344c9898f08320c642df826d01c610041f8855106c618346d68113114a11aa071c4e110e20b940c986150ca62af2053ccf7131a001c4c58601194a323c0028c070c162ddc1628bdb0a3e1e9438a8bc505861e9c52489e91502338c224853f0056264c25a8d7113aa16fc4c88d8513022bf429d863f078a33ac67f854d07be1ca4690896d13661b746d280a71296019c24988491af201445c682fe814f2f6c3058b771316301c0658509171a2c3458f82ff02e100ae4c88983000e26344c0802b1486038a015c5bf130226344c8826d09c2001c4c58983119a1b2c40380f50dfe00ac33b872508b211dc406860f0f2e1f9c3ef85570b66215c4a180a701bd00ae4c6802b138d029e3da8a5e805726044c6800713161b2c37f8d2101ea260c2a78005178a27542df899104da201c36788890c1a19c4015858b015a20941ab85550fce1f7c19288130226215c47180fd1022092c320894308be029c1df81c30ec20dea07ec4e10c9a10bc0c9852f0ca60c4207dc455015503d667b898d000e262c3008ca5191e0014603860b16ee0b145ed851f0f4a1c545e282c30f4e29244f48a8119c6112429f898f1306264418b81a5034627542df898104da23346c286cb027a04fc4e6813b03be071c44c86351b5a22cc357843b104a208c43b853b08ae18fc53283c50fce1f7c0538ceb012e042c22f8cff14da35bc2bf830a80a716f40c0402b80a6262c4c68cf7194a18046478c0716ee0b1416184e70f4a1c5467184e90f4e2924224853f171a36b46c2853b05fe18fc12086970055038e4c587e10d9624cc33f867d0cd215ec1e7878d120e04a421340dd81a6))) (q (ReplayFast.packedGroup 6 0x12d46b889910c0e33844008d8519ee260c5bb853b0c7e193c274840d0e32329c38f88870e52079425683d506a61b7c6d286dd13661f644608c9b0cbe28e45c682fe806b0a941808286802b264400281a3034a001c240898f0c0e33844d58247001a1d0424780971312182c5e28bdb130220041e38cf7180e0c5c0548c910e9e348457e86d705861e9c524887f09d21c6401a89c100762c346d680150c6615ac1a380af07e20214039828304fa0a8c1d687e91ade098c38f863f193227640f08ceb14ae221c0998b8d132d02be4c880150c66001c04b8005034a00343a08035138236b4586803b03f6068c240898f0c0e33dc67080a919221d3c6038bc5130226ac57e86d705861e9c524887f09d21c646908989062e091c24782ab0c162f6c1e38225044e35bc38f80af14860332057cb7904260e8464c89d90fd207842ee848c802b001c04b8005034a00343a08035138236b458681fb0a4a068c240898f0c0e33dc67080a919221d3c6038bc5130226ac57e86d705861e9c524887f09d21c646908989062e091c270860b17b60f1c6c289c5002a0fc403983630226069c5c689010c72175431f8a391932276432f87d90bbe26cc4fe80ae802b00d40028007012e06940068741138236b4586803b03f6068c240898f0c0e33dc67080a919221d3c6038bc5130226ac57e86d705861e9c524887f09d21c64690893313120c5c247860b17b6089411380151ade08ec38f851d0f561324131863f193227640f08ceb14ae04cc06a8938815f10c405740d5971a175201ac1a3034a001c240898f130226442df800d13562624521824700021d042478801078e260c2c580350c6603341f8836302261e3c4e1825e806b260c0d181a5000e12044c785bf1312025c4c88981148626ac000858b001a091c3a0848f10020f1c01a83f106c6044c3c788771386097a01ac001044a005411d8034819b20044638933044a005411d854304bd00d649989891486138440089830b16231c2a7883b1336150c31b8825037a0e8c37e8207006a087a054c1a3034a001c240898f126626ac1238001001a1d044c088c50cfa2aac2a2882514c62164112837907e2157a04bc005130236144c8813f025604f404b8d71132612d467b80071312182c6038bc516ee0b1416187a714922f6c28183e3015204ec0d286350e8220044c586d1130623340558bc516ee0b1416187a71312182c5ed8503180e29241f18c8f10fe34846d681a30b7e33dc06a86070fc214ec31f8c99111e1c5c38c871f0e5212b41ea83530dbe369436e89b30fb22764670843b0199035640086d1130623340558bc516ee0b1416187a71312182c5ed8503180e29241f1887f1a4236b40d18cf7131e338c21d822f083213a4172887101aa2624438864113061c3418e40d58326329c29d82fd0c7e1712066c41910e2064c40b87770eea1de44b081168157047c47e40a9896a34840d28635048e04ec3a0812b16ee04f46d689cd178a2f6c0d183c71b0a301c24085a7044a3384303840107e20d8c29d81670c7e2e345cf864f05fe28e4274865f0e32326c38f88c10cf1025e002813d0256069431a8dad03be04ec4e6813f130226444008007012e00140958983132204f44c483171a422f145bb82c505861e9c3058bdb0a06301c52483e3000e069431a824702761d046d681c703be04fc0d185bf078e361467b89810556123c240898f19c2181c29d863f0c9e13a438c80a9131e200452e40a9992232644ec87d9136610c405483f106c6059c5c68b9f05fe28e432f85df148202ba054c9331486153c4638317000213844008225002a35bc11d81e10a86266c31b8ceb0af620940de8a5709f6122c37e842b0cc620c414a40979316297400ccbc516ee0b1416187a71312182c5ed8503180e29241f18c8f10fe14ec31f8c99111e1c5c18b8d211b0a33dc67189d90a7e006467b8bc516ee0b1416187a71312182c5ed8503180e29241f18c8f10fe260c4c5853b0c7e3264447871719c6276429f863d062e34840d287411b0a09b4054898904da068c4c7843b0da20c5c0008983034a16fc27c822f0832193417280ab0c96025c1838983119a296c0c9882502521a0a054c0a91ade1f6438f81e1136633ac36e89630e5e197c25680b50b4500666538caf0032068c4c7843b19c6260c4c4831716ee182c5e28bdb034a33dc25a84f9045e106432682e5032614bc17b82ef03ca197c51c8b8d05fd00666b7871f03c233ac4048a410cbe00640708573016b2ddc5e28bdb070628e45c682fe815f33ac67f86190035029e6c281e1136633ac36e89630e5e12b432f83d50bba0d4c58f86df069a3692050c9890c0e33dc36f855300ce21242de894b124611bc6bc8125071603a2037c80914820dbc32f405380a6262202ec983133623744b34051884a1ad4050855e806b271416b402b8b92241c0694007931a001c4c0824f1311008e4bb857f069a26843298518800f2644002802b161a04ac2928d85131a001c4c586cb1302201c60389c70ace2bf428284cd13121384037898d000e262c1ed898d000a001c4c5802b1322271c2b389891302149458680b50c7e3294647860b0f5e213c2e983b513d20f140118601180e2f6c28f87a50e2a1a845e281a313aa16fc26682110a0a07ec3658807131e338c4448ceb0ce200d44c68005000e) (q (ReplayFast.packedGroup 6 0x442b38afd1a42338c4c4860b178a2f6c2818c07191e1e9458687af05861e9c524887f09d208440fd89c50a4a0cb418b84e1100233dc6d680df09f6161c08088690a262e343228ca70d8e1d5c31c87c904e218fc38c803881c719140718dad02fe18b41938395073e08a444d814d01d621c416e886f0082032410e40e399c600146038bc500222c343d782c30f4e292400a8c8f0426276464c89890c1614945ed8b79171a1cd451c865f12c633ac67b8cff0a9a001c04b86450a061e9443f84e90a7e07ec18b8d851a42038a07dc099054101ce51c89f912710046022898f00e636b400840739302001c00a898b000a025c4c889830a9e0cb41238001118a262427085bf10020f1c1398327047601b4039820703de271406e8a950c9a1154438836d0cd60b6c16e8a9e80e7260c2a786d11312138440080fb0476260c551866b027222b40de83a280db160400cc8770c51004667b8ce3000a26243058bc517b6140c6038015191e1e945bb82c505861e9c524887f09d22604003898b13222bf429d863f13b214fc64c8d21130618f42a78045065a091c00088c5062e263c27085bf078e00442828b0d01ba19344a8806d06c601cc6b781130e3e069c07e80a6802326040038015131600144c88983008a004400088010032160443b862881fb28bc3ec40dd8a0a260c4c484e110020372022cce3000a26243058bc517b6140c6038015191e1e940228b0d0f5e0b0c3d38a4910fe13a40d281a3000e00b46d6856704220e9c6908097130207ec4e2804d006214941108991062e262c36884e10b7e200467b80c315fa03f419883191ade038406d8b79042632644ec853f0e3e078467589630cbe0acc51c40fd95fa338c00289890c162f145ed8503180e005464787a5161a1ebc16187a7149221fc2748dad1a4207ec2928097131623144c88317131e1b4467b80df16f2084c64c89d90a7e03f4326806d1ade1c7c0f08ceb12c6197c1598a3881fb263c4c0898909c216fc4c88801000e0f1c3208193019621940ce824b0f7204441b18369074218ec1ee8521127903a639a8a390cbe258c6758cff0a9a038e4d9843103c2006c6b78a4f1506287206dcdad002a262c46289910da226044c484e1100202d423b87b901b502d66b78005180e2f1458687af05861e9c5248097002a262c4628991000e262418b86d11302138430585bf10020f1c07180d70ce61b34278899b0c4e092c05a81af022605f41b2844d1432060c53f40e3978a2f6c2818c07191e1e9443f84e9161a1ebc29289890b7e33dc07189890b7e086c0948b8d0c8a0d42071c21b147204a45c6865f0c5e18e438c863f0e3e32644ec837e81c313dc04388691141037e6908015131623144c886d11302262427085bf1002037c51282170c52190406584f708ee1ee42bd88b5036618ea06fc991000a001c00a898b0c7a338c4c4860b178a2f6c2818c07191e1e9458687af05861e9c524887f09d236b429288c5062e263c2df83c719ee260406f864d128621c40368417082635bc06682630c7e32644ec853f0e3e078467589630cbe28e45c685d481bf262c31e86d113121384400870b12be032c16c84f708ee15ec06dc63b015319cc45a40459a42338c00289890c162f145ed8503180e005464787a516ee0b1416187a7149221fc27489911316260c31e8317131e33dc4c08afd0a7618fc64c89d90a7e02bc326895100da35bc38f80a9064a36b40228ceb12c6197c58680a70bba1f6458f8b1d01a214a40cb40b5931213842df81a70c2e0c34235821f0bc6136c27840a999ee338c00289890c162f145ed8503180e005464787a516ee0b1416187a7149221fc2748981000e262c04b89910da22bf429d863f13b214fc690898f062e02bc326806d1ade1c7c4a889431932260c31e83a7009a1d8c46284e11002361422a8871082e104c06f850504222c3415780a919ee338c4c4860b178a2f6c2818c8f0f4a2ddc16282c30f4e292443f84e90a7e1c7c0d181a51316260c31e8317131e13842df83c70c5a02d46d680db0c3e203c0d380a702261f645168176815326c4023803d019a177432f896319d633fc2a689b30dba1cbc0768067092603543dc80a903a1037e0028989015e25444a1864d180e2f145bb82c505861e9c5248015191e14ec31f89d91932264400380971316260c31e854f074e013446286d10b7e0f1c52882070ffe167409c82d9071602d44d8803d0b32183c23187df0a7103565138197119d03362e6825913e102d667b89890c162f145ed8503191e1e945bb82c505861e9c524887f09d214fc38f8317034a068c6c2862d1b5a078467589631482197c6578ca7052202d40398729145e1612057c983000e00141d3804d012e00544c588c513221b444c0898909c216fc40083c7015e1414069895f08ee1ee405440af931214bc4c1854f09c2294410380eb0c061d2a054c11909ee1e5c31d4035931e0c6420c88710c82064c12584b7042a16da00ac0050346001c0d28981132220041e3800d1356123c2408741048e263c00a8993044a08b41f883e906da0dc41b980a900760eb410280350f32159c3198a61159e15aa054c005178a068c00381a5012e12044c78981135600544c982250dae0b0c3d389890c162f6c2818c0714920f8c1e3800d0e82091c1f8836d06ea348420082751b5a) (ReplayFast.packedGroup 6 0x26440028981000e01144c9812b1306231c2a782f5139a04dc09f84e11002011c002812b002226444c08007008a04fc40084df0bda18cc31440479316252418284810ae2088c03a80570bda07c416a82010ebe045437680c1008e19343238487039215b40d681a9093e05f42dc85fb0a1e144c0d980f6808f260c4c988c7032614bc0a3807d0746133c32b86370d22208c34440458256260c09e813b139a04dc09f898f1002169c0d0898b023e1b4446687510f8d00e64c981fb13061674069842b0c9a191c47740158b7616e402e86730b16086c23a875e8023264400a80111302262c4008a5c805b1b744b180548043262c46687e10da2264c0e7867d0bc9004600281a3131e00444c98319083200840fd8737005a0afc21d8571026a00c41088733018e0d5416682d1114100b600889931312263c20c8999002a262c00281a3000e069404b801113260c6401080391b5a2c344c7809103f614946718991130226242708bc510020f1c67b8c070a5e1904264824b1a4200b457e8045132612d46c28d711312182c5ed8503191e1e943d782c30f4e292443f84e913b214fc38f87291932262c25683d506a61b7c6d286dd13661f642988d0b12de33fc2e28ceb194e04cc51c8b8d0ba90116131863e807318b43b3402d8b7e0fd431483630c66271443240218022264c25a83191ae2338c4c780051312182c5e28bdb0a06301c00a8c8f0f4a068c00381a51322262c368898109c220041e38d8519ee260c5bb88cd058a0b0c3d38a4910fe13a401c862d005a10041f882bf08762a346908571028626c43e48243007a1c64010871f0e5201140f28b8d0a760bfc31f8a391932276432f87d912c6011a016c0070072263c0088993063209cc1d3804d0059011e4d9807a808b06f444f889d039606dc34f403999c600144c4860b178a2f6c2818c07002a323c3d28b77058a0b0c3d38a4910fe13a40088993063235c44c781a3000e025c4c58cf71b5a011420083f1057e10ec2b880390a7618fa01ccd21151a12d41e38d8513b214fc38f8729095a0f541a986df1b4a1b744d987d91a1634344b787c9058e0b2c17982fb0b8a011c0178ca705220a4c1b683bb007202ea022c989002a00444c980071322262c36883c7130200b40248889006900e61b887f2805b00444c98989131e10644cc80151316001c4c188cd13221b444c084e10b7e20041e3802d0a0a034c00184770f7200d44dd86ee805b264400889931312263c20c8999130214bc00a898b000e025c36884e10b7e0f1c3a581130c2610ac001888900690046671898f000a26243058bc5180e00540d18007034a025c18b8011057e10ec690804d007200b45868dad0f5e0b0c3d38a4900a200140d1898f00220afc2b880390ace084404b8981131207ec4e281a5000e00b421d8031009a088469083fd002a262c4628ce30b7e264403684f709fe15ec57e807101b6254439b8045018e21e2038c98b0da22624270880112be032c27b84770f7202a431d406d834a263c00882bf0346001c01c802d1b5a025c4c08571131207ec4e2843b006201341108d2107e20ff46718991002a262c36884e10b7e200443481d10a2602f4031875715fa038420f857b016901465bc8bc517b6140c6038c8f0f4a21fc2748b0d0f5e07ec2928d8519ee2e3432286390c7e32644ec853f01d100e64c78011007200140d1843b000e0afc2b881a50c5a26c401e8143131202bc4a889431322025c00a898b130618f42a7804d04420fc41fe88c50da2260427085bf10020f1c028850501be13dc2bd8045022621e40bb8363011e0204125821d0a1e1b3412981cb00da086c54a8555043d01464c186d114a2118c103859902e614e201ccdad19c600144c4860b178a2f6c2818c07002a323c3d28b77058a0b0c3d38a4910fe13a44c78011057e02bc4a889431306153c00381a30876013411085711a420fc41fe8097131623144c88317130213842df8801078e361467b8b8d161a0a2439a863f1932276429f80390a0a070c03884f70af62bf4022811306c6023c12580730d9a197c2c5821b12c62a542aa8ceb0c5e33fc3ec88ff085a0142038cb0d131618f46908ce3131e1b444008cf7000a301c2b588690a261f7c3638afd12ea28e432f896319d633fc2a689b30862029c6b7841f005e0344061403999ee338c4c4860b178a2f6c2818c07191e1e945bb82c505861e9c524887f09d20a2431f89d90a7e32645c68983131e068c21d82211a420c5c4c585bf00e21d2c089803909ee15ec235887702621b346538793195e3434342801e807300e44c540df9322262c36889811002197204dc82314b501465278431003501162bd898b0c7a1b444c4861708d60b6443e84f10ce610ac23b863a80731b44400865c802300544c889811002004431986291315004604b8981000a262400881fb138a159c022832d000e091c0008015131623144c886d109c216fc40083c7007205b4302836309ee13ec43b864d01a623243dc811102a618ec11d8327147900e600383c7130200144c484e1012e068c0d28045048e0cb400881fb0ace084418b80510ec6263c07180050022159c10881fb0346001c0d2809713120c5c022832d048e01443b1801513160f1c01c817f0c5a055c1cf80c3013603ea01cc981000e00544c58005012e2644368898f008a)))) (q (q (ReplayFast.packedGroup 6 0x64c016898b19221d3c6038b77058a14ec42787a7149234842978801102e260c6d685ed03e22f145e78a71006a35c40818083023d00264c88981001600440028137027604f400a8ce1096a0c640958b77058a260c6d689cd027e181c6c2800719ee301c5868289109e1f4c3d38a491a4200b44c58c91044a21fc2b884e903e22f1438c8009179e329c5388827020635c418b801e808b2c346488bdb0c162f3c5388c99104e25940994039961a0b1442787a7149227645388569147500d64c1893313a2153c46381ab0ede1dcc1d185b901362162016c80114b900260c9898309c21b6c04180090b9202b427d84730b6a296c228876f0a92179a00ac319148600cc0d089a709f61b8c3fd400b93123484671898f002226044c88801000e0f1c6c28cf7000a301c30584e1002a0b0415f863512ae1414108820917b62c343d7851f005a1494238890d0c660394197810d0cce1cb40e889931ade2f144e780cb05861ce432084a30b7a1e9c53f870f1036100c5248b8d030606140a58149194e10941f18639032e2de4184866f179e1cd42e682af09d229c451c8719098a197c57e871f101210cc6758dad19fe2b24005402d805a35bc4c98005180e00444c7801505820afc31a8957161a1ebc5bb8289109e1e9c52487d313062f6c108860b1a42338c4c8800719ee260418b8035128625444e7832f064a15c42408dad0bda262c6478bc503fe18f443f8bcf09d229c457e8c9913b214fc38f81e1014e33ac3ec89631a16343432f82fb019a177201ac02d1326260c4638991062e153c6b78005180e00444c7801505820afc31a8957161a1ebc5bb8289109e1e9c52487d317b614144c084e10c1634846718801000e33dc01a832f064a1d042b884811b5a08844318c8f178a074c43f8bcf005613a45388ca715fa32644ec8caf0a7e01bc26a403580222604002898f002a0b0415f863512ae138439c8113000e0f1c4c8864104960d940168993062e14146908ce31002100c2128035000a200401c8193000a255c27087391326260c463854f0a0a200410381d3019616ec2dc862909f621dc015857b0ce6189c3088895024e0e2424c834e807307b43198628806b262c006848104a200d40028c07161a1ebc5bb82890fa6213c3d38a49192221fc274898b0c82092c4c98983118e0c5c2a78d6f0412084428284e110020f1c6c28cf7040e07fc0e982a7178a032c5e785bb14e2276429f871f007213ec43b802b0af606cc413862719d628640f080491b5a09a414e40399922262c12582110a0a33dc3968605094629fc387829d1036027407f82691b5a040a01ac1ed0c66257c2dd85cf0cb9002e06a8c8f001500b64c18991131e00544c080110632273c29782c1057e18d427087390226001c1e3864104960d941ba81e516ee00b44c08991131e00540088319139e14bc00282c1057e18d44ab84e10e72044c00383c70c82092c1b28375099208441b8836307e6301c58687af16ee0a2442787a714921f4c4c18bdb0a0a182c6908ce3100233dc1a4854f118e0d0435b8571090208642f68863191e08841e18bc50b82074c43f802b1b5a2f3c57e84e9194e29c42ee8719003e326401a402d95fa35c44c08991131e00540088319139e14bc00282c1057e18d44ab84e10e72044c00383c70c82092c1b2837509920824108837106c6027c44d83f3180e2c343d78289109e1e9c52487d317b614144f5860b1a42338c6c28cf7092229c432784e9007212d46c28c070b822f1438c85dd0e3e197c3948c9b118210cc3ec8dad136609d4016403983da18cc02585710c0a329c3338b8d01d613145e2833f071e29ec29f844b10121c7c15780ff19d6042467f8dad11fe09d46bc8c8f1092002a01ac65f12c5005601a8d6f1326182c0028011008a255c5ed8b0d0f5e147c282898109c23484671898f1322200400383c71b0a33dc6038317178a0054161852508e21e9c31980a5014629240e886050e822e341f189cf0c7203ac5e7818314e2289c0cb864f09d21c6438f8729007236140a8814b0d6e12040bf8c8f1b5a175a01ccb790e6a28e432f8c9b118210cc3ec8dad13662b2436e89631b4a33ac0338cff00a100564c180351326231c2a78991062e004417a8005008a255c282898109c2263c4008007002a262c006894900aa00d46b78d2119ee338c0028c07002201144ab8b0d0f5e2ddc144884f0f4e29243e9898f1322264c18b8bc5179e29c432784e9002a32444ec853f0e3e32644c58983118e153c17a8bdb0a0a2604270860b1002081c16a81d3007216ec02b864d139e191c19281c90ada36b40f08ceb14ae13340998907171a14344f7849e80af264c16a88c709c21ce40c9852f0c82051c10f854b033606cc2c5820080ab07b431980a30ae21cb43a0825100d6273c55387390c82257c2a5819b036616ec2c5821b01e2167a028c0d50925011e4c1858b1326231c2a782070ebe0e1c483857b023900564c180351326231c00882f5000a01144ab8505130213844c789911002011c4c18993118e153c282820703a6005401c404783da18cc05280a30ad61d044e787390946257c2a5819b0b761bcc3cb4035800a00440228957041208444c084e1131e26444008007078e0c6420c840f139e101421287390b7a215408980d30496000c1b2803506e2226a022c98f0022) (q (ReplayFast.packedGroup 6 0x106467184b506320f1c6c28c07080e12dc212818b055e28e432f880919d633fc2a689b308621ca425683e706a61b7c6d28a4f11fe2acc2e086bd06e227b41b28c8f021a190a00fcd71003e0fb416083630abe04341ba82c9090207945c68c8f161a32644ec8a7b07a217444b18cec803f35c40028009088e00445e2876316ee263c20c8ce30c1612d418c8d211b5a10fc6c28cf7180e101c25b84250316007c25b80050012260c46689d5002207d41038763131e0c642228007141617c417589490df6016c4d580b701660bcc30f84b9095615242be810d0f9606540bd401f991e32644ec85d119d6258c32f8a39171a0bfa00ac98f063210fc22283c712920c14321810d06c60d941f687bd05e60baa008c60b178a00444c089911002260c00386231316233436888991046209443b8628802335c46718005180e2ddc16283190276263c09b843b083200244c089911002111c4c180070c46262c466813f0da202ac29d87d3191e213c5148a4910fe13a45ed8407096a34846d6843f1b0a33dc5e78a711932276429f85d10e3e33ac2a889631366197c3ec896f031e28e45c682fe8017329c5ed8cf7179e29c44ec853f1472197c4048ceb19fe15344d984310e5212b41f383530dbe369452788ff1566065c22d86bc8013262400280110012255c282898109c226440058801002a264c499801f08e218cc2b58023003e001c4c0899100160024008800508e218cc530898b0bc236b405280a30e8220042b5803319c232443a787e309c2255c28285130a4a00544c983171ade34843038d85180e25441a68bc50041008e39c819309461dac0cf8199011a0d6431b4021961a1ebc67b82c30f4e292443f84e90e321c7c39484ad07aa0d4c36f8da50dba26cc3ec89d914e22f3c5c68638803f264400a8993062e002c4998d6f1302348400280110012255c58687af0a0a290c2708607100236140038cf7180e260c5bb80210a9e231c144800d109e1f4c3d38a490036008c31980a314c215ac289874119221f743f1803310fe338427487190e3e007c4a1895112ea0d3401c87290fb226cc36e8da500ce124c6d08d8d1af223fc67f8ceb178a2c341448bcf008a29c41358826803f13844008193003e128a011c005008e17b200fc76b0a95006e0118992802b00244c8800b002226044008007000a005423880e50c66028c2b88a610ad6262c1a3803b091e08b421140158632002c4c08afd1a420014008800912ae2c343d78bdb04120844282860b1322181c00383c719ee301c4c18b770512213c3e987a714920054326801d0a8e273c2058a8d0fd2338420a841100362f1424882af0bba29c432f864f193613a446087190fb226cc218801f10c618cc2b88a61048e022c042898b0abe0a9c19e8284803f3384690801f1002297200fc98b192209d42ef8dad148200b200ac005180e00440048957161a1ebc5bb8289109e1e9c52487d3096a002c4c08afd1a42141427089910c0e200400383c71b0a33dc39c879b0326044c125836506ea0ddc3f4849114e2193c00a863314c21cb42b581d113163244387855d00a609d464c8ca714ae13a46d687190206007c6b84015800a301c008800912ae2c343d78b770512213c3d38a490fa6002c4c08afd09c21ce40898007078e2644400879b04960d941bb83750fd21244538864f06320d8c2128193130634845ed820904221414305860719ee17b44318bc503fe1774157865f1936223c5408719002a200452e40159316324400682750bbe36b452088930fb226cc218802d19c200543bc877713c2199a016c4b50c0e361467b8ceb19fe23fc52783f71b4a1b7c0508067062e35c2011c8230de9006e086866706860d9a004c00b1322260452184e10c0e004440080071b0a33dc0028c07027a04fc0958137139a36b44c18b77058a006c4c089910022002c0028137027604f400a8ce1063204ac5bb82c5130636b430586071002001c1e38cf7180e2f6c004864d1296250c4a8840b003a2a343f48bc51a420b0c57e87a70a7629243e98bcf14e2193c2748719004618cc2b88a610ad62c34123898b19221f743f185dd0abe0aac4ec8c9912ea197c1a285df171a35c452083d10095008e005860719ee26044c88011000a04dc09d813d002a3384603812b16ee0b14004894b178a0b0c3d38a490a761f4c5e78a710c9e13a438c8d21096a260c6d689cd027e36140f8802d192227643ec89b308621ca425683d506a61b7c6d286dd149e35c447f8cff19d61994413401b932635bc01083171a4214ec4278035128625440288633014629842b5848119221f743f187a70fa633844ba8a49007221fc5c687d909d20bfc4d9871914761b7438f8a710e5e006c2568ceb07aa209c1a9802300d101464c18993118e153c49984e1000a17b40f8853d13a2130c411882514b61dbc3bd87a306fa18da01ac9831326231c4998a431002205c0c9852f006a18cc2b5876b0a86097a01ac983000a17b40f8803480971c7c084402d90022972004c981132200440058005026e04ec09e801519c212d40958b77058a260c6d686071b0a33dc60381930a5e18ac0048d21005a324429d874f109e1e9c524887f09d21c640258571011200e43ec89b308621ca425683d506a61b7c6d28a4f11fe33fc6758bc50089012e3038cf7000a04fc09589cd027a) (ReplayFast.packedGroup 6 0x26244c089911002001c0058a5d13160044072803b075a00845ed80050012111c4c089911002002c52e800700221a1c6708b0d131605940fd812b0a4a290c3788c910e9e0aac57e86d70c0e182c25a83191a4236b421f8445078e361467b8c070ec6271400e803b00ca1c743de401d802a00743f48263171a213c2ea8bc50f4e28ec0398a4914e2197c43f8c9913b2177c274853f0fb229044d98ceb086233fc00f4021931618cc05185710ad6123c1168ace803f1ca41d84011800a0024223898100162bf436b8b770a76213c4c1899114861bc44008a5d131632443a780070556003430384b5063233dc60387a7149221fc00886330146097c2b58a9d161a1b9437085cf13860d1c540858b19c2094438c801f0e0629c41168225092223dc1f6802e80230014004844713022644400800b14ba32443a78c0715fa1b5c5bb853b109e1e9c524887f1306290c3788607096a0c646908dad000e0f1c67b80210c9a007454687e90056200452e898b09c20c641e380110046043414f402b99c213a438c8b0d092229c44ec801f0fb2161c2c08a130b1626cc4e184310aa224cc2a7857b0cea00b415c4021800a00242238981132220040058a5d19221d3c6038afd0dae2ddc29d884f0f4e292443f80211306290c378860709c212d46908dad087e111400383c719ee1e6c0c9802319c213a438c802b138a2c3400a837906ea0b242488a7113b2007c3ec85811426162c4d98aaf036a06cc218876d109a1542017c8bf083d00b642c8379122900ae3038cf719221d3c36b8b770a76213c3d38a4910fe13a438c89830de234846d68bc5179e29c44ec801f0fb216044d98aaf08621db43b782d50aa1008e4008a5d131600443b88251138617ba010c0051302001c4c8800b0012111c4008a5d131604dc0088ce1027e1b5c5bb853b109e290c3788c910e9e181c25a8cf7180e1e9c524887f09d21c6400f8a71178a2f3a00fcc910c0e34846d68d8519ee27643ec89b308621ca42a884ad0d260f9c4138a8706a500460068419060a08e4240843b00f2266417687b10325002e00280070022039400f8c8f161a1ebc00484471322263c34386d103f604ac292841919c6182c25a83191a4236b421f8445130220041e38d85180e18a4444863315fa159c4e28bdb0a3e1e940dc80150c9a252c00e8999151a0db40b787e90876098c018886b171a213c03182910baa1e9c5e2841f103e292400184e90015005627086411192092c0898364802300445bb82c5000a301c00a8b0d0512213c3e987a71492028c05289910c66338c4c7898109c20c640048d21088e36b44ea8801000e0f1c67b89c70ad618a432e8ca70cde0c1c4c58c910dca1b8437185cf13d213a415589490472007c47b8907010e1984009810d0cce1f242f8853f0fb20fec1f68022802b00444c78319000a002421f844513aa26044c88801000e0f1c3b180150c9a2a34015898f0832001400a8999000e0c643268a8d078e00743f489511286252c5ed801116ee0b144c18ce30c1612d40048d21088e10fc22289811322200467b8c070da218a4338888915fa13dc27d87df0fce14ec4ba884f0fa61e9c5248021038a2c342488a710c9e13a4016898f06320f1c00f810d06d6031c39986c5006e107a016cc8f1932276401680c70e661b1401987330d8a00bc20f4033883e10ec0248043021a05da016c6d116ee260c6d683c71b0a0db41258b8d14f6258c67585d11ae212742bd86cd0b1500860028c0716ee0b14004844713221b444c088010a76213c3d38a490fa6260c4c786710fce1f7c4ba862909f613dc466800706322a3467184b51a4236b44ea83c719ee07d41038bc5179e29c432784e9005a260c18c801f0df6043433380ef004100b664789d90a7e00b4024804d0f9210ec3ec810d0046199a016ccf7000a301c5bb82c50a76213c3d38a490fa62f145e78a710c9e13a464789d91932081c4c188cd17b636b46c28b8d08c60bfc51c865f12c633ac2e88d71086e03d402c800a8057262c1828239003e0774086866706c60dac1de833f04960dcc06387bd050a143c14782f311f5008e4d9831f08621542010c0b90b31007e4c789490c85005600280110ec6260427083190012264400383c7032614bc320824b002a262c3688889003e0fbc1fd85bd06c612dc089841f0f8a184a00fcce30c162ddc1628bdb0a3e00146038007001200443b189911302064c320824b002a323c3d2844713161b444008afd0a76213c3d38a4910fe13a431484fb111214bc4c184e1096a0c646908dad087e11141e38d85003e14144648b0d02260d8c1b283ed06ea0ddc16484b703ca0af410e8bc5000600ac005401f96ee0b14002800913aa00440fa8bc505861e9c3058bdb0a3e301c52483e313222604320824b0a5e064c3b1898319c6263c25a83191a42111c6d6843f088a200400383c71b0a33dc368867111122bf429d8bcf14e2193c274801f19c600146038b77058a2f1416187a71492182c5ed851f07c6002422389910da22604400853b179e29c432784e90c5213ec27b898f1112260c46682070c82092c29781930022138425a83191a4236b421f8445000e0f1c6c28cf7086e127407a858b171a329c00082ff098a14fc01083ed05820d8c2af810d06ea120421d81e5191e0134005805901d500866538bc5131e))) (q (q (ReplayFast.packedGroup 6 0x1ca452084ad0bbe0f9c32f835314721b7c5cf8973031900465ed8991000a0024223800b13260c5c671898f16ee0b146b78d211b5a27544c08801000e0f1c6c28cf7180e004431981d903c6029405189c70c522c343a08ca7171a262c6488289055625244d5874f109e2bf438a810d0cce1e9c2748179005201dc52487c913d21c64330871f0fb226cc36e872f095a0f9c1a986df1b4a03b440d838319fe240453d8a070cb100464c08991100200240028447003a002c4c9831709c2338c4c78b77058a260c4638d6f1a4236b421f844513aa001c1e38d85180e007c3b180111316324400682ab12921d3c00a864d1286254401180270db61b84653871509d200ac058822309ee12fc52d87411356043429d808f06c6213c164824b0f4e143c52481e713d219840178033060a260c2a783810312223444a84a9054e0bcc22f810501921cb418a8297141d00ce45480050012111c4c18c071b0a26044c888011b5a348400589931ade231c67184e1062e00444c7898b002a009c36d8007055632443a78ca70e2a13a44ea8445087e007400f8763001a008c01583c70c9a088c3a08949135604340478b77058a14ec42787a7149227a43308cf71b36189c2e8889d19d607945e28044805f2bf44c1854f16ee33dc586849114e2209c67585d11b3625dc0de845f074500ae37086db0dca0c144c98983118e153c2e7857b0b1601d403c82c1056a121c0308189070a026414d4027804600544a88011000a007c3b18981132220040048447003a13845bb82c50016264c4c188c70a9e10fc2228007180e197433884f70af614ec45c8721171a213c17f87a7149200ac671898b19221d3c43f84e91322260400280091002197427b8447003a002c4c9857b093a16042788721118e22e43268763062e13844c7854f1ade34846d6843f088a275400383c71b0a33dc60387930cda08ec017832f021a199c1b1808f00fe079451d8a710066262c182871105320a443a588f70a0a0714013821c80672764413853f19d61c7c2ec402f931e2524182800d135610ec03c848705d20bcc0c4402b8f461c340d9856d0c4e24bc0c4888d04ae1394271830f11d9009e363844c804700544a889430c9a001c4c78011131625241828005001a32444c0899110020024223801d09c2260c0058d6f13260f1c6038023004e088c3a0802b1355009e37089070db6264c463854f0b9e15ec4e1858b00f20b0409488b7090e06f41018027112d008e6cc874f05562004223801d062e13843058ce316ee0b144c188c71a4236b46c28cf70cba13dc2bd849d0a7622e43908b8d0b02213c17f84f10f4e292443f84e9005e338c3a7887f09d236645ed8d21088e36b46c287930cda08ec01989170b56079429a8022806728ec5388c9913b217446758a5702662f1451c402f9a1a1e8c38c870d0e3e329c2ba402b821a0daa013c4e50d5a23c2011c24504c90056008898b000a007c3b18981132220040048447003a263c00589931306231c2a7843f088a275400381930a5e190400a80230db61b84483812301ba1aac0fa847f061e10d41038689004e02c452d81e7094e138c454892f0ad9009e4c188c70a9e162c01340238c8214bc0c98801003a264c463854f078e197433884f703ce15ec24e88b90e42160438681b3041a15b4313802d125e2234015401593222604320824b0326001c4a48305001a20040048447003a002c4c988c70a9e0f1c1b2801502260434329865b135610ec11180790af6121c01186e11386162c48389a88047264c463867111721c8410181b3041e15b2008c005003e1d8c4c0899110020024223801d0016264c18b8ce316ee0b144c188c70a9e35bc6908dad087e111400383c71b0a33dc60386d10c5218f4008867109ee16042c587df0a7615ec07a8b8d09e219cc42787d30fee1b343138ca705fe08343d38203149219bc274802f0016264c0048005088e264436889811002007431484f70af61fdc4c188c70022162c33986270406153c106858109e203d433887df0c7a007c3b1843f088a001c37d802312a2139422f88ed0b3212e427785390aae225c50c81890092033c1548aba80470014003800d1322260440080090c5213dc4c184470016264c46380110b1600742bd86cd0496153c339820d0c4e00fc00086d10b0213c407a86710fbe007c3b184e1131e10fc22283c7032600cc4c188c7087e111410381c5004604341b281790052016450c40238df6081c25c843b043201e4495891305f60bcc29a827904ee1fcc0c480228067271446480150c220e240c485610aca0bcc258849b0f8603641a78126805f323c015802d12a21e4c4ba8d0d14761c64538871f098a32643ec8caf13661b7439784ad07ce0d4c36f8da501da366440d8cff070a29dc4a2402d89c2263c4008193119200543088389031215842b282f30962126c3e180d9069e049a015c6530cb62682011c05907ad007e4c08991100200240028447003a002c4c9831709c2338c4c78b77058a260c463854f1ade34846d689d51b0a001c67b8c07027e04dc4e6813b039a004421d898b19222bf439882ab060a12043a7853b007a00dc111807500f2213c2bc857b00be1e9c24385af012629240de81ad194e2c3443f8a2113d213a4248866114e219ea00ec4fb08c100463688629116213dc27d857a8017) (ReplayFast.packedGroup 6 0x1d1434d862703821e7a00fc9811312138400280a3137a2644319880100120afc00586350a0a2942008c98f045e123c008858b0037136c26e84c107ca092200ac98910ea07ac007401184ce263c1158001060a138417585f10642121412484db00221e7a007c98909c2200400740118dfa14d2007c46910ee002e4c4895315aa2322004c0050012111c4c089911002003c52e898b19221d3c00382ab002a271c65387150c66097c37080a303b2003457e801d0c0e004458687af025614940058d6f132634846d683c7180e262418b8a43120e00a42bd81bf0b9e2de46708b8d02ea04a431c8901109e17540114015800a00242238981132220040078a5d131632443a780110076001c155800d15fa007400589931266181c58687af03f614946b78d211b5a301c4c48317148615ec00a86db0dc2270c6538907171a094438a86390e62213c670802305fe17545bc8b1f163a04a4477817c802b0014004844713022644400800f003a002c4c980111312290c18b84e102561d8c52e898b19221d3c01d80070556003458687af03f614946b78d21087e11144ea8d85180e19c41a38063017a00541a380bb0e620b3c3b882df065e0f643d0401599c200945c686071b5a33dc31c884f0f4e292443f84e90e321c7c39484ad07ce0d4c36f8da50dba26cc3ec89d90cc229c44f48a3b194e0bfc3828b78801f0014004800f03b226443198ce3131e004458687af025614940058d6f132634842238dad1302200400383c7180e262418b8b8d0c6205d431c87c9109e1f4c3d38a49002a02c4062856b0c1a18a432e8afd060e19bc4c586e5055600ec4b581db004500564c7800f132202940518633130220042e7865c801f2604003899100120014222843f088e004409581fb1312003c4c5800d19c6301c58687af004e007c5bc82890fa6213c3d38a49192221fc274803b0556002c4c983170c161d8c4c78d6f1a4236b41e38d8519ee1e143988bc5021a2f3c53889d90a7e1c7c0198b8d02ee1cd402480930029003e0028c0700222c343d789811322002422381fb1312009c00f8b790512213c3d38a490fa6002c4c9831702561d8c671898f0a4a35bc6908dad087e111400383c71b0a33dc3688b8d0e6a28ec538864f09d200b464789d90a7e1c7c00d800f009a00c4484803302ba058c4448c8f1312182c6b78dad00c609c45e280f3002a03e42ca83b9076d006e0028c07130233dc0038d851322002422389d5088a10fc00589931ade004429281fb161a04ac3b185670a0a2624013801f16f236b400d802d0056263c03a807905121b445c68735147629c46478c9919c61ebc42787a7149227644008afd0fa6193c2748989062e2f6c6908dad0ce222243ef87e700be01040838093194e17446578ceb12c6290453d87ed14b100ae2bd88c5062e13844c783c70e8200ac089810d1192086421d864d0002091c203836d0436241c04a82310a8a0c3401786568057264c2bd86d1147a23144c484e1078e1d0401589890002091c10d890706c6054c2ff402b84320944333821b01de19cc313820d0af61b44278821b1312200433887df0fce041c01586cc806733dc0c1818501fe1f644d986dd0e5e12b41f383530dbe36940498ab109a500be17884a8805b26044c88009000a111c0058993180e33dc0038d851b5a35bc00881fb0ace006c4c480270a0a04ac3b1843f088a2754006803b132615ec46286d11312263c40083c708821cc43a08251021a199c10d813109e203bc33986710d9a189c10687df00571a8c326802c804f138440084f70b7615ac3148087060e262c01d80ba803f00444c781fb1322001c00f86d11386262c128800d00761cc200fc0090022263c0fd812b13aa001c1e3801f000a0024223800b1326231c2a780110ace2624282812b0ec6263c0fd8d6f1b5a10fc22289811322200400383c71b0a33dc603863d003628f42bd85810b1a162c3fb84f10262000433986711112189c10687df040600b432689510fca268426886c70eae14ac4b880bf0186043403c8a4a803f262c006803b060a11043c287310e82039c08686670872052c0aa817704f6012449d401b93120c5c270850519c6263c58687af02561494690880109f613342b586050a262e343228ca7060e1b1c3ab86390f92024c42787d30f4e207c52484e90e321c7c39484ad07ce0d4c36f8da50dba26cc3ec84c514e22f145e74011801635bc4c98005001234842238dad130226444008007180e260c5bb854f118e004452e8933003600744c58c91001a0aac3a780270db6329c00f8715014600a44c4401f803e2622014c6db058a14ec427898b0556181c18b8a430b9e2e3467082ff0045009e12f84f70e01007e5bb82c5000a00242238981002214ec4278991100229744c58c910e9e001c155801d0016264c4c1854f118e24cc00d86071ade34846d68c07062e290c483858b043612742bd89a9171a1a4c12886e50a86053c08982ff194e1c54013898109c200244c8880114ba002c4c989d5000e1e044e8801e804f3384011cca71922361467b87a7149227a454087190e3e19843ec89b30dba1cbc25683e706a61b7c6d280ed0706125c67f401f8476262c1e3830509021dd447b80750f421e8c02f824b0a0100460088988802b2f6c671898f19ee2f3c5388c9913b214fc2e8871f19d6)) (q (ReplayFast.packedGroup 5 0x15ac005898b060e14144d58251037e29e4043821f142214a41e9804f141d0036000812b002600544c7898b060a07f401d89810012001c4c881fb131213844a984690006003c4c98019088a006c3728017131226040048007131e2644234801b0dc6241c000801313160c14095800d03f613844a98003001e264c40c8011138a028c24085cf0d6e137404380ef10ce121a00bc8c7075e0a0400b827e803726040048991000204ac0fd898909c2254c23480031002197200cc98912a61384400800512ae1ce4282855909450056000898b131e003c4ea8029004d004e4c080091322000409581fb131213844a98469000620043144011931213844008024801f001400081fb02562604003898f1322200400486870da2197431985670a0a003c4c480d709c2254c001c9890c6621dc4e2855b119100064c18981000e26444008009131213844a988750032262c23488770026001c4c889810012260c4c4887508d221dc00084470032262c4a984e11032153c463868d044616ec26d84bf09ba14bc0c980870516087c001801110f6219c30985e30cad004e4c98013044616ec25f852f0326021c145821f00060042009c9c30cb900464c78305083208e42f8823705c20afc17e80130439000600280070032262c0068981131213844c18991100200240088633002a26040028991002200244c1898910ea00644c58001003600644c580a3000e263c09b84808037255c282800e802b264c015802d12ae14140054001918e153c00488191302001c4c78991100218cc4c488750ad6007c051800d12a613842df81a303be0e9c015848f000208ac00d89c30b161bf439088bb1222008c19a839111ca238432982490f3e079c1078657055a192c2634011800e00644c5800d0012260c4c48875132226040178019131600244c1898910ea254c4c084e1000a264440c854f118e0054463854f00122064003800d131221d44a9898109c2263c4c885bf034606941d3828b091e10ec000822b0036270c2c586fd0e4222640088911066a0e440118249138a1e7c1038535055a025417240158bda0054103813d027e226427a81150dc2270c43b8907097e14bc3a6402f932600ac01681eb001d00b64c78419000e00344c88009027a04dc191843b0c860c84202402b931e08e44c4887512a613844c885bf034606941d3828b0876123c00080110036270a00cc0091306262443a89811322200423480188053028c003898b03461202013c009132620641828005000e00340fd898912a62604270812b1322200423889c5079616fc46480010456156c43e81bb004b0744011c9931312254c27087490eb6) (ReplayFast.packedGroup 4 0x4c3897f130a00044c48517000226540038837106a0024002898f131216f428a89930d0e264436880031301001e0008989000d00264c68001132a26240038835106e18344c04005800a00044ca89931242208425d8988800f26544a58302800b00044c889951312252c1818835106e00340008995132226244a58303106e20d40028dad1156000c4c040058002262428b8ce300120aac4ca8329000a00044ca898912960c0c41b88350c1a2602002cca70e2a13a40058c911296172c6b88007096a36146908cf716ee0b140028c070a76213c3d38a4913d219841898ceb104e29c45e28bce801b262c36880031301002e0008995131226444a58303106e20d43688003130100260008995132226343fe86db0cba26244a58303106a20dc43b8980800f26544158160800721dc3934001801a262c0008009000e26044c484e112a6003c09581fb0076264440084691486064c00e80030f5a14cc483821b133a002c2b5828b04a2194c32d89c50eda114c3b5846504de043c0c3823d13260eb4010400f9312000400489811306264443a880108d2290c00e821a801b00044c0899110022972000c98f001a260400389911002007416082bf001200040fd812b131213844a98469120e14bc001828b0c52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000840000000040001000000000000080044000000850000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000840000000040001000000000000080044000000850000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000840000000040001000000000000080044000000850000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 54, 59, 86, 90, 103, 156, 174, 210, 215, 235, 250] 0x400080000840000000040001000000000000080044000000850000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
