import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2960528ca283e3331c0f8ccc503e3318c0f8cb4318c9004e0f58013802631ca0f5c1eb03e307d462e41eb83d607c60f68c4c83d707a40f5c1f11879003e095800e83d304ac0f4c1eb185504ae09581e9835e305a095c1e90257068c095c1e702573004095cc0302572fe4095cbfb02572fac095cbd702572f44095cb1b17a5003e007812b83d604ae0f8812b802604ae0fa812b83da04ae661812b814a04ae651812b998204ae656812b995604ae615812b987a04ae626812b98ba04ae639812b991a04ae636812b98de04ae631812b98ca04ae62d812b989604ae61d812b985204ae610812b984604ae09581f78cda2b8a052c013014b07a4052c1af014b07ac052c1f1014b07b4052c1f5014b007c052c0a503ef03840fbcc7103ef30040fbcc8b03ef305c0fbcca503ef30ac0fbcc8703ef30f40fbcc6d03ef313462e4013802607de0fa8c5e8027004c0fbc1ed189d004e0f88013802630fa0f8c1eb03e307dc61741eb83d607c60d78c1883d707a40f5c1f1180d07a60d181e983d62fb20d1cbe50347068c5f340e181c2324a007c00f03d307d40f4c1ed03d3004c0f4c1f703d306bc0f4c1f103d3329c0f4cca903d3324c0f4c01f03d3322c0f4c0a503d331c40f4cc5f03d3313c0f4cc3f03d330bc0f4cc1903d33014070cbf901c32ca45fd40a59926029663180a59682319200fcc93003f31e400fcb4518f5003e00f800f83ee003e009800f83ea003e0f6800f835e003e0f5800f991e003e648800f98f2003e63d800f814a003e60c800f985e003e61f800f989e003e62f800f98e2003e639800f98c6003e62e800f989a003e61e800f9856003e60b800f801e03865f680e1980203860708bf8801f2f94007c00f17cd02960f880a583d6029660280a5980e02965fd80a597da02960528be6803f07a400fc1f5003f07b400fc013003f07dc00fc1af003f07c400fc1eb003f079c00fcc75003f31dc00fcc63003f317c00fcc4f003f30fc00fcc2d003f30bc00fcc21003f306400fcc05003f301c00fcbf9003f2fbc00fc01f03f32f445eb41f7835e07de0fb8c1a835f303c0d7c1af182107a60fa81e983d231820facc5303eb000c62a41e983da07a60f48c5083db310c0f6c1b3188907a600981e983d23102009c1fb002707dc009cc31002730cc009cc210027306c009cc0f0027004c60841e983d207b60fd8c3483d307b40f4c1e9183d07b60fa81ed83da30320fac1f903eb07d45fb41f983fa07e60fc8be283fb3eb40fecfab179d07ee0f481fb83ee30720f4c1ed03d307a460541ed83ea07b60f68bf483eb07e40fac1f517c107e67d581f99f522f320fbc1e903ef07c460441e983da07a60f48bf283db07d40f6c1ed17bd07d67d481f59f4e2f2a0f8c1e903e307ac5f841e983da07a60f48bdc83db3e9c0f6cfa5179107ae0f481eb83ce2f6a0f4cfa503d33e8c5e341e79f46079e7d08bc483c307847b541e39ed2078657c8f668017002c72941df801639420eec00b1c9d076e0058e4c83b3002c72541d79c92002e5778e4680130024005cb730015073e00481cf96e2002a003c009000f2dbc0054005800a001e5b58006839300140e4cb69000d071e00281c796ce001a0e0c00903832d340054003800a000e59e800680030004001cb39000506fe00081bf966e000a0ddc00103772cd400141b3800206ce5998002835f00040d7cb2d0005068e00081a3964a000a0d0cafb03432bc4586419f95f2067e5778b0a833b2bc40cecafb1611063e577818f95f22c1a0c4c9e10015061e4ee800a830b276c005417f93ae002a0bec9d1001505ee4db800a82f326bc00541779356002a0bac9a9001505ce4d3800a82e32694005416f9332002a0b6c997001505ae005816b931e00220b3c00b02cf262c0044161801605864c4800882bf24e4003415d926a001a0adc933000d0566498800682af24bc00341559256001a0a9c901000d054647d8006829f23e4003414d91ee001a0a1c8f3000d04fe4778006827b23ac003413b91d2001a09cc8e5000d04de003813791b2001209ac007026b235c0024133800e04ce46a80048263001c098c8d1000904a60038129919e0012091c8ab00050486454800282271c8c00141118d7a002a087c6b1001504362fc800681ff17d400340fd8be6001a07ac5f1000d03b62f7800681cf17b400340dd8bd6001a06dc5e9000d034e2f3800681a316fc00140cf8b52000a064c5a70005031e2d18002814b168400140a388c20022050c45d0011027e22c8008813b115c004409b88aa002204cc4290011025e2138008812b108c0044093883a0022048c41b0011023e2078008811b1034004408b88160022044c0090113100c00540878012021e1fe800a810b0024042c3fb0015020e1eb800481030f54002407f879e001203dc3cd000901d61e4800480e30ebc002406987520012033c3a70009018e1d1800480c30e74002405f871e001202dc00500b70e140034059800a01661c1800680af0d7c0004055843a0002029c17b001101460bc8008809705dc004404182ea002201ec173001100ee0b88008807305bc004403782da002201ac16b001100ce0ac80008063055c000402382a60002010c09f0009006e04e80048033026400240178126001200ac08b0001004e02a800080230144000400f80760002006c0330001) (q (ReplayFast.packedGroup 6 0x2714543414182822b8a1cccae509010e5e57483978e720e5e3fd87a486630cc4579439595ee0e564bd839592fa0e564a2839592a60672144c28915d10e4e576839395be0e4e399882a87232bdc1c8c97b07232edc4c1438f816e0e3e05c8784871b1cb41c6c73116090e2e570838b8baa0e2e41e859484b302dc12cc25907171b343c2438985820bc21c3c9c703990e16574838585c20a1a1c1c2d107070b041c1c34907071ce45754381889e07321bec18306fb06641a6437b95ca0dee4f3837b8dca1c52045c1cd0117022c1bdc431033d0dce1e08af2850f0a1c57441fd95fa07f656781fc86e32b8c1b8c94706e31a94342436386c63bb21b0c3611e710dae1b18eee86d30d8c778436786c23cea1b2cae306cb24fc1b2c6550d110d8e774836383923baa1b0cf3506c3073c79b435f95fe0d7e29e855e86bb1cf43c2435b95ca0d6e23a835b88fe0d6e0cf835b8e2a0d6e0e783198dca0c621abc2c906af2ba41abc2c906af0b041abc2d106af2bac1abc7390f450c9e1938f0086ab0c9c7814353864e3c121a8cf5506a3128c7ab434f84be2b9a1a6c499069b12440cf434b8fd620ca1a4c7dd15d50d1e30283478c360672147c28f15d10d164a5834595fe0d161f18af4866f0cdc57940a1960202862bd80a181420d1624c819e86872bfc23d434195da0d06350882a867f2bb419fc6a5067f2b74415433d95ee0cf6352833d95ba0cf64a3833d917625ea19ac33515e50cee1dc833b8766063a19cc7e510650cbe29a8afe865b2bb4196cad1065b1fbc419432b8abe2bfa194c71715c90c9e77e8327800a3bfa03acae300eb1abc03ac6ab00eb041c03ac075028d0c9616482f4814315ec050c0a10afd0c8e5468afc8643255c0ce431f92820c7e4a4819c863b060c18ec1a903a90c6e5628b0086331b740d043178e721e0a18ac06b15c10c4e5458313977a2a1a188c7390f050c3e032830f80ba2c0a185c1cb06170734185c035060f02540cf407580d201d603a818e86032d8c26142f981a6067217bcae905ef1e9417bc79f05ef1cf417bc15103390b964a6819c85c72ba4171c73b05c71b543d242a5816e0a9615282e384b21dea16fc6df05bf1ba40d042d595ee0b564a682d5927e2602169c8c915ed0b3e52782cf948e0b3e57482cf8a022c02166c3e5059b0f84166c97b058f22ec57a42c58166097a15fc5dd15e90af636582bd8d860682156c043055b02e408042ab92fa2bda153c537054f2a6458042a583220a963668ae48543247c150c91d0543245c150c101053b0134579429b8b022c02149c1cf033d0a461318ae6851b15fc580428595da0a160b2882a850720ac576427f95fa09fe546827f97722a2a13dca3904f7138457342779f3e3eba0dfc1bf1d9109be0df8ec684db06fc7624267837e3b0a052c0a51b2109860528d8e84af02946c64251814a362a126c0a51b11092e0528d86801f003c69240df81be3442124c0df1a1d091e06f8d0c848b037c685424381be34220ddc1bb19d509060dd8ce8847f06ec673423d8376339211dc1bb19c5004e0098cd8846f004c66b412b825632ea11ac12b1971049e0938c848467049c64140bd817a31a2111c0bd18cd07d60fa8c58844307d462b41ed83da312210fc1ed188d01de03b8c3880e701cc613421d80e630920d7c1af1829086e0d78c128347068c5f5421983462fa20f3c1e717b1085e0f38bd684273e845e142119602084624c821189f21602107c139041f24f40ce420d95ee08364bd820d92fa083609c820d976a0672105c26715cd081e55c82078932081e27e8580840320cc576402f805e2b820ffc28d15d107f65228a8883e32bcc0f8c8c103e323340f8caf503e30bec19841eb892e07ae24e819e83d32b9c0f4c0b304c506fe75f81bf80023b02052cd83014b06fc6c240138256004e65f801380260292095c127025707a4095401383d2004e0098c8c824f02f4093c12718d507a609381e983d631ba05ecc63017b319405bc0b7017b2b8c05ec619017b02f4570412b991204ae64f812b994204ae00f8c82824f049c095c1f518b5049e093812b83da312a093c077024f07a461d407780e601de0958c2880e73084039cc2300df01bc039cae300e7175c039c5df00e72b84039c07315c901be037807780ee049e57081278bb62b92007c0df001f003c68940df9a0a037e0e08d06801f003c06fc01301bf07ac06fcd0101bf33bc06fc1fb01bf049c06fcca301bf322c06fcc8d01bf31e406fcc6d01bf037c63141278376049e00781278256049e0f4812783da049e0f5812783ea049e680812783f6049e681812799d6049e0fc812799ae049e65e8127824e07c661481f1987607c60f881fd989607f662d8c6e83f733c40fdccef03f72d1c64941f999e207e667781f9998a07e65a58cc683e304ac0f8c1e903e307b40f8c1f503e333c40f8ccef03e332f40f8ccbf03e332ac0f8ccad03e3327c0f8cc8903e3049c0f8cc2903e330ec0f8cc4b03e3316c0f8cc6b03e3318c0f8cc6503e304940f8c66915c5049e65681279956049e678812799de049e61081279846049e09381f18cd62b8a007c1bb001f003c67641bb99be06ee0dd8ce0801f003c0f8c1eb03e3004c0f8ccdb03e333740f8ccc503e3331c0f8c1f103f331b40fccc8d03f302940fcccbd03ef32ac0fbcb491959) (ReplayFast.packedGroup 6 0x165c57042ed85da2bb2179c2f315d90c4e1898afc89c32a2c57e44d985d62bb2178c2f115d9135e38e8ae489ab1a2457144d38d0a2b8a268c59f15c1133e2cd8ae0828b0514571439b8ef62b9a0a3c14715c5071e0e3839a86b30d6457a44cd92f62bda016c02d15c100960128ae0836706cc2f244cb90e22bca264c86b15e5131e4348af2845708ac263c74d15d1131657e84c5946a13164df83ac8983227457a43af918a28c2153c3af054f0a9c57540d58196035606a818e897f071c47641a383462ffa25ecd931b2912ee6c98d968973364c6cc44b79bce37aa25acde71bd912b66f38de88957383c70944a99c1e3852253ce0f1c2110a62148e22894b10a471244a388523882213c4271dc510962128f0a8847108c798442188423d0220fc41f1e910fee1fd8f70859f0b3c7bc441d883a3e2224ecd931b35126e6c98d9c8933379c6f744979bce37c224acde71be5124e7078e16891f383c70c448d9c1e386a244c4291c4d120e2148e288903109c7724479884e3b9a239c4251e1911be2128f0e88db108c799446788423d0a232c41f1e95118e6c98d9e88c310a4715445f883a3e2a009c0131a4511761fd8f7288b70b3c7bd400f801e34ea22cc6eb08b31b840d0445795ce115e21784578ef6115e30e819c88ab060422ac195033d114e57f847c88a32bfc228c3df08a314d42af444f95fa113e48e844f8f662a32226c04d089b013c434444581ca1112224caeb08930354224c27905670f1415944478216111613981d488832b8c220c3db0883046c0a3425f95ce097e12f844184f62a1a21fc0b7087f185421fc1010873010c57040c595ce03160628290886b246c57b443381620402217cae7085f1e0c217c0e70ef510b60da81cc88572bdc215c97f08571a14215c6890857056c1a342c385760b0e161842b960210ae574842b948a2b12165cb01046f14d4575421781ce0d22076c0ed042f03f41a441fb82c607e60598100815f02bc0c741e78e721e120ddc64f037719540ce41498b322b82041c2cb01071ffc574407b80f6020e0418148835f2b9c0d7c785035f2e643be411f8e262b92070cae501c31b7438d40df8d4a037e35482ea80e7047c0c7401f803e326a007c00f0027037c009c0e10027049c009c0bd002707d4009c1ed002701dc009c073002706bc009c1a300272ffc009cbf90027004c0ddccfd037733bc0ddc2330377039463c40e181c206ee09581bb802606ee67e81bb83f6326a070c01301c333fc070c24101c333f4070c1f919a5007e070801f803e06ee1198c9c81c303840ddc1a303772ffc0ddc1af037701cc0ddc077037707b40ddc1f5037702f40ddc01f18fd068e0d181bb83ce06ee10981bb978206ee5df81bb842e06ee5e881bb96262f4a009c1bb0027004c11bc235046f32b411bccab046f08dc215ccc508572d246634429885210ae575842b885610b6576842d9c3e10b61618e1c885310a4216cb01085b387c216c7fd1c3910ae70f842b876e3872214ce1f08530b4470e44279dbe109e0e38ee0884b2bfc212c425084f2b8c213cf07084f0f9478444259e1210961a28f0688473cb4211c0071e5d108679f842187da3cf220fcf45083f00247a3441d883a107e575841f95fe107e7c3841f854e3e1220ecf87083b0ebc7c243fb87f62bfa167c2cf15f9106e11282628833067c20cc34d083310c426144178bfe0672015c34d053500a60158029963a00a220ac1b9082b06c458144139caa104e41f8e5688230754208c1cb081f10f41d3440d8086072a205ca45064510261d381cc880f1e8c574440595ea101641e84058bb2228a177c2ef15d9100e571840380de100e2ec84038282100e0588ae087fb2bac1fec7e507f908e639f823984722ba2200c78515cd0ffe7cb8f9887fb1ce41a442cf9eea0b3e1678f7687f73db41fdc27b1edd0fe639c83c0856b0ad457543f78e860fde39e83f787ee2ba21f4c0b307d1069e0d581a7834e2c0a1fbcaeb07ef0b5c1fbc23905690fd63c083f58b261e0a1f8c1ad07e306f40cf43d987b22c021f6c44d07db2bf41f6c9c915e50fae57a83eb91420fae5d3889e87d3013408043e78b2a2b821ecca4507b10f8e0d7807287b32b1c58043d79caa0f5e4278e5687ab20f457043d3844a082a1e7c3cf07750f4630f83d18c4a06721e7caf5079f2df445343bb91422bd21dbc3bb076d0f36462897a87971fac1e5c7ef07972bac1e5c22515d10afe23e82bf88f60afe23f82bf857e1c4a1e4c73305e50f1e57483c78f4a0f1e5c4879c84cb099457340bb81760f1e06a810281572b9c055c0ab05210f1608a83c58236063a1e1cafd078724741e1c2cf15190f0657483c18fca0f063d487a4874f06d41d3c1a9033d02ee1d380bb820202ee59d80ba877f2b9c1dfc22504c90ef643b83bd91022c121ddc2d907771fb457542e18d562bda168c2d105c30b841ddcaed076f1fc457440a9819602a6054810a827f2bdc09fc97f027f04fc4bd43b58fd620c21d9cae10767167c1d9cb770b2d0ec63478ae2817702ec0c743af875e0ec62a18b00875f2a641d7caff075f14fc57543ad951e2bf21d5c2cf15f9052e0a58ae287532a1c57e43a782060e9e58a810685170a2c57443a585662baa1d1c8c115e909ee13d8afc87432b9423e439f95c60e7e345839f96f21a221cecafd073b))) (q (ReplayFast.packedGroup 6 0x29042a0c9bd0a2512f64de84bd9496138225dc6e50341124e5758493854e124e165849289733a5c25cc87f1d2912d673c84b59cea12d625684b59d1a12d674484b59d4612d674f84b5893212d624b84b59da612d676884b5896a12e625384b99e46128a165c7e505971fbc16544b78a6212de29d84b7960212de3f58aea89271ce4287442b808e2b82056c0ad0857030c0c74429809a109e22581ca82932bcc0a4c5ad0293132c0a4c0c902910fee06483fb81a20e321f1c2ab07c7053c106437f923e2bf21b5c37715e50da67418e9c86b73a0c74c42e79cb639aa05ec0bd1ce108ee72d8e7083af08ec0eb42239b72088a10cc2191b4d090e6a08d56843735046ae41f59a3634b20f6cd1b1a6507660f681f4834710a405ec0bd034707640d1c2430347109c0d1c3fb03470f8c0d1c21b03470dfc0d1c36b0347068c1b44245827e10aa11ec47d06b5068e17381a3848a068e093823c80ef068c03b4233834608ca00fc1a3003d116e0d184b68853068c24940bd834602f20ecc1a303b1090e0d18242884f068c22d43fb834610a21f1c1a3084d086e0d1821a86ff068c1fd436b83460f8a1b4c1a306d50b9e0d18368848b068c122423d834608f2093c1a3024d04ae173837e803f007c09544b7803e32d2119c233096d01de03b8cb0896f01dc65b412780ee049a22fc45f1f2512a622f8f9083c33d6c0f0436186c23d4a251c4a31ea50d4e1a984a8893b127425444b586a63c6a0dfcea9037d126e754849a895b3a9c24d44ab9cfa3a42247ce7d1d25002e0058e6488df123c732425788de095a241c46f090511b62368482884b36c46e443679b62372a052cd67014909066b38424801f003c6a74235846a0902095c12b06cd01de03b8c9684272f4410944a597a6084a167cbd1059d0d561aa8f50864f0c9c25244a9864e3c72253c3271e2d09861308f14894b098478c407780ee31fa00fc077003d117e7c1845e883b3e0420e41e19ec607820f1cf6103c50d86793836089473c941b043539dae0d4a24eced506a506fe75e81be89373aec0df426f9d7209ba24cceb704dd09b675a826c892f3acc13642679d62099a24aceaf04cd124e2498e6c817b02f472e4493817a3962005ce450015123e721800a83bf39040ef448d9c7e077a0eece3d03b9122671d81dc83b738dc0ed41d9891207620ebce3303b102f605e81d6891302f471a42579c1a095a241ce0b04ad094670482508903381c128424d9c0a093223cce030499092e700824a88e737fc125424388e6090a11dcdfb048502f605e823a88e702f46fe446f9bca1252236cde30929119e6f0849688cb377c24b44639bba1262230cddb093111766eb84b488b7116c25b42239ba612da05ec0bd0445116e6ea80bd817a36da214cdbb017b02f46d24427817a36a2052cd7f014910966c080a4844335f411044239af6088210fcd79043d10866bb821e843b35d410e441f9ae6087210dc41f043508666b7821a817b02f410c441f9ae202f605e8d5487f7356405ec0bd1a7d0f8e6a180bd817a34aa1b5cd2f017b02f468c4369817a3472124ccfb0491091e67c8246848b0da412241f599ea091205ec0bd03e90da605e8cf684833354120436799a6090211fccd1047d0d8e667823e847b0d8c11e41ed999608f205ec1ed01790d8e66681ed83da32ba093c1ed1965007e093801e846708cc00f41ed992a07b60f68c7c8347068c1f142779f3a09da109cbbf04250b3e5e0821283c3078422d41e383c60b3a0f0c1e108b9078e0f183fa86c30d84232435586aa107a1b0c36108cd0d561aa842086c30d8c1b3435586aa0d821b1cf2b08d90d56794842286a70d4c2374327864e11ca130c26108490d4e1b48352864f0d8c1aa426184c20c9a1b4c3691df50d8e1b18ef884c3098477b436988520da21b1c42706d50986130836288533b7423c44279db61202130ced9084d075e71881d684af12342304251891e120a126c4930911092e25484a4848712ac214423b894608ee6fc84a68447374425640a5814a118a110c2610935087e12b849c843b094425c421b849a12ea10cc4bd043335b412541f599e6090a05eccc9047501de03b80bc83db07b4111407780ee07d20f6c219044101de03b81ec8433087c10ccc370433087410ccbfd0435084e10c821384262f5229fc27b15fd14e67cd85399f3a09da03ac6a500e910ae2158ae286b711a41ad444984e611221cac2d50729022e04581d488071774201443f8c1610fa20dc41b15cd0b0e16082c2876b0ed457643f587ea2b9a29bc33915d9081e168820686230c4457341f1918a07c203cc06f00f100a60148ae080f701ec571426384c62b9a10ac21515c914be23e8ae4856f0adc57542b185622baa296c57b160114ae3f08aea8a5320c457645278e362b92292c71515c9148e38b8ae48a4320d4576451f905e2bb228ec7d915d5146e3ed8aea86670ccc579451995822c0228bc68b15c5009e0138ae08a2b1e7c574451395122bf2288ca9115f9143e3ef8aea8a1b1e9c574450b8f4a2ba2284c7a115d1141e3c18ae68a0b1e0457345038d0e2b8a280c98315ed13f64bf8af689f3261457b44f793022bda27ac8a515e913ce00185fa89e3072448144ef90da2bca276c57d16010abe1578aea89d7160c58044e991462bd2273c87315e5139600389a289c7) (q (ReplayFast.packedGroup 6 0x17041b041f5833607d2251c5c109450d562e08354894f191425342618c8a0982334c19b1a3d03060cd8d208027004c69c403b81822b9a016c03b0059164657a85918baa1642333caff08d119960c984288cc71334331c13f0cc713f4331c9110add197e18c8aea8cbb09ec32dc2a70655196657186598376145a213c047084d191e37186478db62c12036c06d0c8f0f840a045f380de17ce2ec85f38be6050220bc3ab082f291414d40f595c203d64a680f592a603d620b80f589a203d61f380f58c8e03d642580f581ea0b9232bc0d502090c1e5808307948a1462051c0a3060d14761b78af489cb27cc272451b95d6146e28d851d972e1472329c05709d519462e18ae08c9b2bfc23e435787a20d5e0ce8357949a0d5a182c3050c9b20fc579464b9d2e192e4418e948c9314c40cf45fd82ae13d21adcaed06b7058c26c42c78bfa0b1e39c8ae6846b125411ac2670463163c1ad422b87c208ae1638af683ef08c40fbc22b15d5003e009800f9a7a003a00fc54d003f007c0fbccc703ef33140fbc1f70469163e755858f8b1e3ab2322cef30c8b3bd4322c37f15ed17067a7847e8027004c0cdc5c103372b840cdcd170337066c68a45c18b82191657286459a2e19163688d148b8334542e0c1911a2d08d622d82348ae315c42e0c5c115e516e603785b88c6f074c31bcb2b03a918c6522844e88ff11fc57f462d9caa18b61828e5685670acc575437786ee1332315c1410c5700440a3462783de2baa311c7e5106d1886080862182161886031801b8036063a015c02b1601187e1218218818303041a7461995c20bee17d80248c230f7c0c7460d911e183644484ce81bb133c06ec0dd07cd17fe57b85ff8d5613321a4c0ff069304341a440fd960203f607e859c8bfb08ac2fec739041517ee57585fb8632143a2fcc5930a1517de1d685f797560c8a2facaff08fd110e0c08442807f00fc58145f387c22bd2041c2d1010517c61ed85f187be03522f7c65d06910a7e14f81468bdb292c28945eb8ba617ae364811e8bd3053c1ab45e782b2179e55585e795620bda2f2caf70bcb13f42f2cba909ed178e26985e381b613522f0cae30bc3174c2f0c39f0bc3134c2f0c15b0b35177e57185df8ba6177e30a84d28bb7213427245d79d9a175e1698eca8ba30e5c2bd45cd9cd217365ad8e66861b3954186c30d1cad172e65685cb8cae32aa2b9c4730ae7356c2b9c57308b917266d58dbc8ae715cc6de43f39e220fce78983ef87e60fbe1f7818e81af31e406bc0d718f5163e74b858f96c23a52167c2e509f9084e16782138b1e084a2e2cae70b8b064c1a745c395ea170e2ec85908b8339542e0c8471cad16fe42284e48b7b1cec0d045bb8ad62baa2dcc6830281116614984588b6f052c2dbcb2f028d16d61608b0089ff2914285428b95d20a2e06a828b851613fe27f818e81230cc4048c091033d164657a859191761642055c229015515fe57b857f8b3615fe30b857e8b631b24570459f8b3e11622d6c1c90339167e0e78454832f065c2cfc1930b3f167c08f45ab875216ae5ce85108b53064c20645a7809a169e19d81008b4b3c442d2c95d1e250d6619d83e8813f027c1ac45a381b2063a2d0cae30b4302dc2d0c0b90b43134c2cfc5d315c11676172831a8107020c58045938db2164a2cdc6030b37185c0ce4599949206822c5cb010b17193c2c5c58b0375165e2c5819c8b2b34a42cac3f11a4d06e602681b98372072a2c9c6d50341164641e84c08b1b20f4226458b85ca162e521831a8b0b2bdc2c2c8bb0b0b245c266458395ee160e2b38583920e06722c0c9070b0324440dd457f920e158a2becae30afb06742bec1bb0afb180c1d8457b85822baa1ccc5d507330e6457a4579820e15e6593810a8aef2bdc2bbcafd0aef241c2bbc5130aef053c27b45758cb215d6328819c8ae7107c6d540fd8a2a03f607e850a8ae339542b8c2fd1cad07966a981e583ca35422b6c0e70ad915be0ad819c8adb034c203415195d20546526815182a214522b5cae30ad70f140a34569946e15a64a18569909612fa2b3caf70acf0b9425d456595c615962e985658c12134a2b1caf70ac70b9427b45618896158623d8561858e2bca2afcb010abf0b44296455d82a208322adc2d1160115666a9855988b2354216fc5cd05bf0b7c2924409962e10260cc8408881f0754207c40f0395005e573801795d2005e29e8017844a005e1df80178416005e26e801789be005e1d38017851e005e0ff8017802e1566038818e8aa7013c2a9c1810aa706542a9c3a7011503ce079834e8a9f2bdc2a7c8c107c50c5630583158c1e0c5618a8ae28a9b2fe42a6c04f17f5152e6d0854b8472368a26dce9709b73a5426dc54d09b721e458244bb8a962bda0dbcd29036f06dc69341b189b606c2172c95305c9038629380e181c212ea08eccad023b0474655454d9d2e15364428e948a9713dc2a5cbad055515263558af6850f0e9c1434547948a101a2a2c3bd080915061e88541949a101a154c14705530aa41314437937a10da221c227041510de4e181a0882f184420b4415946a10564e184159076139217fc54115f905ce1d4817382e60c8a0e3c071051d06e622181b9886e067a0d8c2ff038d069e0d381b1882a067a032c0650363069c0d8c19f036306e40d8c1b1061d150e1f683a88a83) (ReplayFast.packedGroup 6 0x1de403dc77700f714fc03dca3500f72bfc03dc07b04072bb4101c6bd04070594101caf704071a94101cae3040702cc101c6bf04072bd4101c48704070cac101c3db04070f7c101c47f04071b14101c06f040704bc101c3d504071884101c2690407080c2cfc1810b3f2b942cfc5250b3f08f42cfc4690b3f167c15746c595c61b1605986c582961b061ef86c187b61b0632486c180861b061ea86c195c21b062ec86c188fa2b9235fcaff08f5121e29f848780f6121e576848795ee121e352848795c6121e059848795fe121e0b28487946a121e3bc84878eee121e3b284878ee2121e04e84878aaa121e0a0848780de121e1ea84878d82121e407848687ab01341eac3d515e513fe35f8ae8890f121c27fcae509ff11d427fc6c309ff060427fc45509ff022c27fc1cf09ff13fc362c69d16011b0e13486c383aa1b0e36181ca890f121c362c18b0d8b09a4362c1cb0d8b0754361c0930d8701040cf46c188fe1b0623e811e87ab013c1eac04307ab0f541f346bf8c66101a35ec6ab15ed1a9e0bf831a89ff06f427fc1b509fd17ce2e985f282d30fb40b4c1fd15d101ee03d816982d213622c6c1d50b1b18dc2c6c1d30b1b2bcc2c6c3ed0b1b245c2c6467b8cf6050234ecaff0d3b197434ec32b0ae314d42fd407b80f615c657f847c871f29342b8407b95fe01ee296807b904a01ee0b4807b8eee01ee3b2807b8ee201ee23f807b823e01ee037807b871e01ee34e807b8d4e01ee570807b808601ee085807b80c601ee03d86bd8d4a2bda03dcae300f7050403dc14b00f701ec35ec3df0d251a9e3538ae4871f02cc1c7c38f0d7b2b8c35ec56915c11a76412869d8eee1a7657f869d88fe1a7608f869d95ca1a760b4869d8d3a1af657086a78ad217ca34ec8250d3b1ddc34ec53f0d3b2bfc34ec52d0d3b11fc34ec11f0d3b01bc34ecae50d3b05a434ec32b0d3b2d9434ecaf50d3b177434ecae30d3b052c34ec3df0d3b0f6c34ec0430c93042c324c0630d2502a6054833a8a5b1aac57b40c18a5a030627680c189f61922009c0131a99007e00f80c08aff25442bfc9551609069636881a595c206960d2857f8d9a2b9a1f2c3e515fd05960b2857f95c615fe353857f82d22bb2032c6030afd005e29d801680bb017403245f38be62b8a0cbc18b032d0b7e16f8ae48293052457040e181c22b921c5c043071517ae059869c858b0b14573438987122bb2221c44315cd01b60368ae28b4302cc2d045698bd62b921fdc9110ad10e662e98398824304841fd44b58a7e12d233ec67d15d914462888afc8b6f16dc57146bb84720ad235ccaeb0d730b0435cc53505691a5674286959d0e1a5634a8e808717013c1c5c04d07170e2c579414382860eb2190c94f0641104e186841388262bd235bc6a50d6f251c26646b595da1ad635586b395da1ace3f285288d632c04358c2d105191abe57686af8f5e1abe3f785288c6318c457e46a99b421aa60fb8da280c70404031c06302150a1e1438ae885f3054c17cc2f90a191a76573869d816e1a76058869d8b620e6a34dc3ab06451a661f683a88d2f20f406e46959cfe1a562e682e68baf3a842ebc26f0baf0a4c2eb44ef89de1a565d384c88baf07842ebc5d70d2b3b44341458980de1626035852489ff13fc574421781b6085a08bc3ed0a2501ce08b80728b0f09bc2c3c6830b0f3b44149c497052709b4149c58f1d3507be0f782928a8f151c574438d8b120e362c3838c8d2700640c7417582ea1a4e0b681a0898f2b94263c67f0a49054e285815382a61432063c4c7018f031c27345118a221a4e5cc85128c3f05a430fc1630b81025604b8095812a0a6a256c0d5095b0cec081435f95fe0d7e1ed835e86c32b8c1b0c14106c3052c1b0c3df07890d4e25683539d460d4e24c83539da60d4e74f8353892e0d4e768835386a60d8674d8361892a0d86767836183360d861b0861f9e3e3c8a149c559052719dc149424b88e6092e125861f9bee187e111861f8d1a187a348c1e306ab3c841aac3551eb119a663c8669819a31ea123c2470cd11a3e0b1868f82d21352346cd530d1b1b9c6a846839da61a0e1a98683894e1a0a345ce690d17217c7334689920e1a26488819c8d0f245c57b457183762baa01dcae70077064c01d430d861a15c62b88ae08d0b0d4c342c19b0d073c8c25146819a521a062c98d268cff1b3433fc6c90cff10e40e54433808610ca206c37d081919ce57386738ce6068233ec2c905e5152e6d0854b9b46152e2a5867d8e8a2baa33bcd530cef354433ac6e70ceb07cc5754673857a19ce3a085068a372bac28dca4d0a37292c28dc1bb0a370c6428d45ab8b562bf2338cae90ce31434338cb9f0a11198e45d866283c33d7c0f0c35103c119be734866f90b6399a336cae90cdb1ce4286466b85760bd2331c47b15e919162ee8ae488ef130c23bc47706990c7e18f84d48abb034c2aec55d0555028e01e80a28bfb0d942fecae30bfb166c2fec57d0bfb251426945c195ee170626a85c18bc6198a2a6c5fd09f112d61f683a8864f011405d424985a209261648528834717040d1c6450969066e3228326814b066c052c54d0345003e00780a48483003c12040778a9a01da119c54d0465049e2a6812683db066c0f6401f803e092222dc54d08b51276322849c817b066c05ec54d01790d4e322835286c3)))) (q (q (ReplayFast.packedGroup 6 0x1c1c1c7c6f5071f1c24263438b80f620da1b9c9c506e70134579435795ce0d5e05c85c4862f39bc18bc497062f3a2c74f42f995c60be6058814085b310d41b942ad85921742147c7a9062d0a3657f846885032bac140cdf505031a342b9415f95c6057e4a3841a8023057c008cae300230044140caed0503058c140428985920a261ab8ae88503004426c427d80de09f62e9827d8856186213dc2a70ae1057e0af827b95ea11ea0afc01102bf13640afc01102bf2bb40afc16302bd097646084cc84b72bdc12dcacf0acd095648b8af282bf09540afcafd02bf096c0afc4dd02bf057c12ec76b04bb1dbc12ec7ad04bb2ba412ec38b04bb2bdc12ec94704bb134c12ec5dd04bb2b9412ec47104bb0e9c0ea415f84ba057e12a815f8022057e13d815f84fa057e0af828185020a262698289928e2bda0afc28102bf2bb40afcaf702bf251c0afc4d502bf0bcc0afcaf702bf186c0afcafd02bf0a240afc61f02bf0ea40afc57702bf25ac0afc58102bf0d1c0afcaeb02bf057c161428995fa0a26567828997660a26580828989c20a26164828985820a261c78ae884fb095413ec25b04fb0fb413ec28104fb09f4144c6cd039509f613e84d285031774297427d928e2bda12ec01109b10956008825582ca13620c2c18504ab05fc287401195fa0046008825595ba2bda10acae9042b0a3c10acb55051106b625e8afc82ab18ac58140899602022604481558a6200aa08cc9f30829028e3228af4804f00bc013cb19004d004600880a395d2028e26e80a395fa028e3db80a38146046625a811984b604660e98119874e11a206cc43103a5028e12d80a395fa028e57b80a3922e028e2148af280231544008cafd00231edc008c2550023096c008c4df00230974008c4dd002309ec008c2d900231434008caf3002301d4008c3ab00232914008cb0100230044051c7e501470b44051c69301470ad4051c4170147028c06cc0d90233248c08cc435020d036657e80d98f6e036625a81d280232bf4008c27b00231edc008c50d00232bcc008c07500232934008c2d90023096c008c25d0023004406cc43501b312d406cc1cb01b316a406ccae101b3033406ccaf701b317cc06cc0d902331b4408ccaf508f5036621a80d98c0e036630e80d9833a036623d80d995ea036641e80d991760366107854c819b2b9423e401195fa004613d80118f6e0046286801195e6004603a8011948a004658080119496004616c801184b6004626e80118022033649180cd8752033625a80cd9386033606680d98daa03663558af6819b072c066c1d3019b09f4066c593019b2bdc066c6ab019b14a4066c6bd019b0b04066c3b5019b2bac066c739019b156c066c5fb019b184c066c15505f101d62fb8afc80230974008c2d900230404008c10700231434008caf300231544008cafd00231edc008c2550023096c008c4df00231374008c27b00230eac008ca4500232934008cb0100232bdc008c91700230ea4008c4b50023270c008c2ad00230124008cae1002301d4008c03100230a04008c1d30023164c008c1ad002313ac008c4910023127c008c0a30023069c008c0cd0023004406cc01901b3085406cc28d01b30d1406cc07f01b31af406cc18f01b31a9406cc0d902332b8c08cc66d02330464575428d8c5610fa066c2af019b19b4066c629019b0334146c0d9051b063c146c005051b0674146c843051b1874146c4bf051b0d14146c945028d06b657b81ad922e06b604081ad88f606b62ab81ad95ea06b619e814680eb041c03ac7b700eb1b5403ac28d00eb00ac03ac6a500eb020403ac075035b2b8c0d6c3a5035b051c0d6c5b7035b032c0d6c0cd035b08ac0d6caf5035b19b40d6c1ad0b191a4e58086938fca1a4e16886938d621a4e04083a48a1b0b64286cafd0a1b1edc286c25b0a1b0974286c50d0d270a8457b42d984b60b6616c869395e61a4e2258693809a072a286c4b50dad0206040850d80d21a4a16ccafd05b31edc16cc25b05b30b64286c1d30a1b12d4286c91715ed0b6657e82d985b2143648b8af685b32bf416cc7b705b30b64286c1650a1b1544286c2550a1b096c286c4dd0a1b09ec286c3a90a1b12d4286c3230a1b1b4c286c9c30a1b072c286c3ab0a1b105c286ca4d0a1b164c286c02b0a1b028c286c1a90a1b0ad4286c7390a1b1f94286c50d0db70ed436dc55b0db7034c36dcaf70db70834331455b8f0e156e02185b085b31edc16cc6c505b30b642ad4637874e18da36bc04d03951b5617a85288da72bf4369ca450da72b4419143b595ca11f2174c16305090b6617482d982ca0b663db82d995a20b661da82d98d8a0b6657582d98ffe0b6616c8ae88da316a4368c5b107a9164e2c983f08d9b1854366c04315c110fe21f86cd82021b3615686cd95c21b3636486cd87161b3623d8af48d8f0fb41d446c582ca1b1617485288ca31ec4328ca4d0a2513be2778af286d7010c1b5c04d06d5106e2ee84d286d7194457942d385a60daa062c04d0209019e1a680678056019e03384ec815f2b9c057c225015f106c057c0c5015d11de1c98ae487cb11dc5b14345868a0f961f28ae28b2700242c943cd879a2bda35fc2cb05691af657b86bd899a198a2fcc5f915d119c674086718b9a39fa2cfc3f10ce1121e57f847a80f701ec57e4203831e080e1ed832a80f7) (q (ReplayFast.packedGroup 6 0x14067458501848e13be75284ee89fb2ba427ec541033913be0df84ee89af3c8c34844bd9706135a259c44b15e5129e01e84a780820ad224ec4950b0111de25383fe882b12241e0440795e6101e73f84078cde12f21ebc41f0b110f4603b81d883df354c0f7c1ef1aa10e0e0ed8586861b2d5c275421d85a613020f2cdb303cb08cc0f2c36303cb087c0f2c01f03cb35240f2c57703cb34c40f2cd4503cb35840f2c22103cb0f240f2cdc503cb003c0f2c46503cb095c0f2c42503cb2bac0f2cdf703cb04740f2c1e5043b120410ec077043b123410ec1d9043b0e1c10ec1f5043b12ac10e42e184860862013c02715c109fe293827f8f7a141a0adc0c7160904fe57b813f827e056e56c8afc82b309fc0acc50102b30b240accae902b3056c0ac427f95ee09fe0ce827f84fe0b86484850084ff0b2413fcae904ff067413fc3d10bd104fe57b813f84fe04fe170813f88ee04fe186813f827e0e0e0b283838d5613620abcaf702af24f40abc4f902af055c1dd430d8c260c36300830d96020c3631e84b285c32bdc170c8c105c309fc170cb8705c3182c170c61305c31804170c0b705c31564170cb0105c30b44170c2e1061b0b04186c2c9061b2bac186cae9061b1ce4186c13f061b0594186c63b061b18d4186c141061b052c186c407061b0d14186c4f9061b053c186c19d061b19840acc159070504fe160813f95d604fe164813f95d204fe39c813f85a204fe57b813f918204fe5c3813f8c2604fe300813f827e0c36107830d92120c36312830c827f0b2409fcae9027f15c409fc4fd027f04fc1ebc56f07050b8657682e185c214a2186c54f080d0876186821c85030f5c1404247861a1a5210fc21f048d0d4e20a835284970f5c12540a587ae029610f80a5861a02920ecc21f03b1002e186800a85cf0c34173446f882a127205ec3d7017b087c05e423b861a08ea212c30d08dd08661eb8218801f003c212c3d708490d9e1eb8367801e0d9a2c4c3d71b55161e1868e5e8b03105476740138026358a00fc01f1a6d15de0098d64898b0f5c6d643c987ae36ba1e0c30d1cc10e1e1868e62862f10547684315882a3b4a181c01f1a6909fe18b827f95ee09fe13f830380de0c0e18a8303860611da194c3190b110c0e2c0830395ca0c0e4f7830395ee0c0e57e830395b20c0e57f8303923a0c0e5c383038c260c0e30083038aee0c0e2a7830396020c0e1e48303898a0c0e28883038a6a0c0e19483039372197a13fc31704ff2bdc13fcafd04ff2b6413fcaff04ff180413fc61304ff182c13fc55904ff2c0413fc53504ff2bac13fc53104ff247413fc60f04ff2b8413fcb8704ff02dc13fc58104ff153c13fc27f06071444181c76106072714181caf30607011c181c303070f0bcc1c3c38707830fc41e0c3a70781156657b85599182156605b85598ab2161e2598587868a161e0b281408b0305942c0c54905e111de23b8aec8aef2bdc2bbcad3096515ce0c185738332067a2adc773023d12460ac849089672bdc259c8c109670b3c259c20f096724242b3431795ee0c5e30083178ab60c5e107831792120c5e179831795be0c5e35583178c260c5e18b84b3897612ce19084b3896613b20c6c18d039515c627e8571827e15c60ac819c8ab70bcc2adcadf0ab723042adc63f0bfd11de3558477970e11de18a84768ab30b942acc2cf0ab318ec27c408d86560232167c2cf15ed00de01b855980720ad218bcaf7062f2b4c2b342cf95a60b3a181cae106070c0c18bc1990049068e20a81a39cf2068e73a81a39d1e068e75181a38932068e0df81a38d06068e0d183179da20c5e33883168a970894287cae70a1f02cc10541e9844a07a20e3c1c703fd0e7648b839c89df1054277423586d208d2286c1e50a1b1564572424d803e093610f824d87ae0936186824d882a093669a824d9a9209366af824d884209366d6824d9b820936230824d846609361b1824d848e0936698824d9a8a09366ad824d883e09366d5824d9b7a093622e824d849a1436244850d9cc21436575850d9bee143608e850d88e6143603b850d83b614360ec850d9cbe14360fa850d9cea1436121850d9d12143610c850d9d4a1436111850d837e14360eb850d8476143674284ef9d42161a209caeb082708bc08acaeb022b04541d242418632090642e8646801f004c007c241001f104c007caeb001f003c277c68d1ad5104e00984138482104e007841383ca35a2009c01f002734f400943d78a960f5e3548ae6861b104c186caf3061b0c341ebc3d715e909066b1824089ab1b2c26aca35073512fe57b84bf92a6083200fc01f043f33c410fc16519dd087620a821d95ce08762a5821d9b6608766ad821d843e08766d6821d9b820876230821d88f20876244821d9cc208760d1821d9cbe08760ed821d88e60876121821d88ba087610e85c887af0f5c25fc62d15c112f674484bd9cde12f675284bd9d0a12f60df85d6894f07842544491829e0672177c08305df1f9417744719e2211c61908f12887f39e421fce8d087f3a3c21fce7f087f17347394355894e0d5613083559e460d5221ac469086b11d40cf442b8ba6106e367811e882b3b3420ac2d31d9507ce25b81f383e60ad2134c269082b004410541a595fa06963d886d2832306440d2c1a515c90ed602683b5809e13ba1c7cae5071f) (ReplayFast.packedGroup 6 0x99c2c042218aee0882009c01308410c0e2bb8420803f007c6a441ed860635220ecc1d903d909be137831484db09b418b41df83be0e1a0eec1dd0781088611083c88843108c1e4423f8842131210fc23f043d13562b38aec891b14fc34e4115822a2ba2033c0671601122635b8af6845b08b457343d387a62b9a20fc55915d90fee1e98ae68717135457343798ee20e2a1b1c65115f908d6169837884270edc36240ab81562b9a0edc61d07f502966fb80a58026029621180a5879202966e280a595d6029608e80a588b602961b180a5843e029600f80a59a6202966a580a59abe029621080a5898a02966e080a588ce029624080a5891a02961c380a59a8a02966ad80a5883e02962c480a59b7a029623180a588f2029624480a58782029673c80a59d1a029622e80a588e602960ed80a58b0e029673a80a59d12029675280a5846a029600780a58906029621280a5895602960df80a5849a02960528213842611c224cc54b15cd125e7468497887e3a02130ce9f04c3125c130c31704c33a8c130c49904c30c54130c35104c33d7c130458f9602163e522858f8d4e0c1a107c20f15cd16360fb858d8796151a2bfc499062913be2468386895b3a14277421384262b82125cd6904972b94125c2810497092c256c11d07a1126e572849b8b8e126e371852488931fbc41b43d996020f6654a83d996020f663fc83d888171eb420540cb8a7a112202cc05901970134065c0cb0937029c256422d830208b6116820a837f126c0dfc1bf0aff163c751449595ee12564ac8495916e0aaa02dc70d00b71c2402dcae100b70e341d9405980b2016e02d8495816a169a1aacc7906ab18cc63d429384760a4e12382939d160a4e75082939d360a4e1498355892a0d5618b83558b020d522b7cae50adf148c2b7cb7b0a4d135e037814a892324f4248c943033905e60bc8af2863b0d142dc420f83160b120f4c1e915cd04e609c820f842e083e26b820f9486083a0fac1d903eb076c0fac1f5063b161c18ec243063b39d418e40d381a61246073850885bf076416f4235893208d613782358b1e3a7a05ec61d017b181c24840a5862a029605280bd817a08d674382359d4208d61498235846a15be18b856f8b021a1217dc04505f5139e1b1821e875f2bf41d7c9bd0bd905e64628179875e05e60bc84c989ce13265bb84c88a73270c2df4353836a0362068cafd01a31ec4068426186a6098674d826183c2098624a8261895209862c082618a7209861ff8261833609867c782618b4a09822b3cae70acf098c2b3c3cb0a510c7618e850089af2c0426bc2170b39032611580c882371fbc08dcafd02371ec408dc263023714fc08dc1a5023713b4150411595d6045616b8115874a045608a811b82360a2a130c26109af135c20e45598f621aca1e8c3d103e90c7618e81d682af055c57a401b80360aca2a7ca430a210636021818c89db0594276c1630a510e761ce8afc819715e4065c0cb0b4d131e57684c78fde131e3d48528897f08ac25e40d1948a01d2064cae101930d14064c3e101930f6c064c3df01930b34064c4bd0193170c064caf501930354064c6ad019320f4064c10b019313d4064c04f01931834064c0d10193048c064c4cb0193032458244bd868a13e20e2c043038900662bc80198032169a258c70b071d128625f82aa881f0fcc207c00308e1022604280888813194c261431d8432088a187c3a703a90b7e0fa82df85c2088a158c1d903e9030606082b195ea0ac657f847a83e3011c0f8428982ca0a2635584d882b31aec575413f95da04fe355813f95ae1aba013c02715e5030657b80c1818204fe0b2813f8d561362060c0c1027f180409fc613027f2bf409fc2b1027f2c0409fc30f027f2bdc09fcb87027f0a2409fc93d027f247409fc13f02b3183c0accae102b3056416fc2d305bf22ec16fc2df15e50c3e060830f82c60bd20e2c31d038b103c0e2c08b038b071420442df884e0b7e225855885632bdc158c91d04b50146158805180a20e92060c60101832bfc060caed0183030416fc2df061f2bdc187c6ab061f0fb4187cafd061f2474187c511061f15841f142df95ee0b7e56e8afc835712f4293411395ca11f2060c60f01832b84060caed01830c3c060c04301832e1c060caf701831aac060c52901830edc060c13f01832bfc060c61301831804060c0b7018311fc060c47d018311d4060cafd01832474060c4bb0183159c060c32101832c04060c113018306ac060c6b301832ba4060c1cb01830df4060c183018106ae58081ab88d206ae23a81ab95d606ae29a81ab835613b2089c61302272bb4089caf702271aac089c60102272bf4089c91d0227159c089cb01022712ec089cb8702270a0c089cae502271cc4089c5290227044c16fcaff05bf2bcc16fc8bb05bf046416fc58505bf0b3416fc3e305bf083416fc51105bf01d416fc14d05bf26f416fc53f05bf1dcc16fc2df09430cac250c57f094314d4250c5af09432bac250c4cb09430c64250c899098d0c3e57b830f95da0c3e56e8afc83572b840d5c04703572bac0d5c4b10357127c0d5c4a103570df40d5c34d0357153c0d5c1d103570b740d5c1ab061f012c187c30f004d15661be84c28a9f10642a7c0370a9f129c0e841198d9604622a0c4750a832c042a0c4350a8313ec01545018476))) (q (ReplayFast.packedGroup 6 0x2bac00ac22d002b0b1400ac3d3002b137400acae9002b1ec400ac213002b13b400ac7ef002b0b2c00ac0150063245c018c42915e5005629f8015864600561d5802a801b1364006cae7001b02cc006c2a1001b0004006caeb001b2bfc006c00d002b0054018c18b00632b94018c5f500630bd4018c317006319ac018cb0100632ba4018c47b0063008c018c29100630a5c018c03f0655008e29f81a4802b2bac00acae7002b02cc00ac2c5002b0f4c00ac53f002b2ba400ac1a5002b099c580400d95ce0036059800d8542003657f800d80020036575800d845a00360068015832200560c98015831600560ca801595ca0056011801588fe00562348015886a005623d801588620056018801595d200563d88015802a01261488049807e012619580498552012614b80498596012635286d4807f0d1401fc3db007f0f7c01fc36b0c41005621a801588d2005629f801589be00562ab80158aa200560d280158646005658080158756005610380158832005605080158056005629480158066005602b801585b6005635280158ad600560a080158c5600560318015802a00fa018caf5006311fc018cae7006302cc018cae1006317cc018c1e900630e9c018c4df0063155c018c1cd0063013c018c04d00630dac018caf30063251c018c93d0063250c018c83d006315ac018c0dd0b59008e57380238316008e57280238166008e0c9802395c2008e2f980238322008e3998023823e27c2006cae7001b02cc006c2a1001b2bfc006c001001b2bac006c22d001b0b14006c20b001b0f4c006c53f001b1374006cae9001b1ec4006c1a5001b0c8c006cb01001b0eac006c535001b00ac006c3b7001b0a54006c529001b1a94006c557028d0006000800d95da00360b184d880032b9c000c0b300032bfc000c001001b058c006c2a1001b0034011c1910047064c011c18b00470604011c19500472b84011cae5004717cc011c02300632ba4018c7b100630124018c5f500630bd4018c11f00632094018c469006311ec018c435006308f4018caf5006310c4018c84d006300c402ac53f00ab05b402ac29100ab07dc02ac29900ab2bd402ac7e500ab07f402ac36300ab2c0402ac41900ab0b4c02ac4c100ab0d1402ac94700ab124402ac65d00ab17bc0a34031909a00c657380318bea00c60b18031816600c629c803189ca00c65798031809a00c62bc8031870200c61858031834a00c6018805589860156580805585a601561bb805586ea01562448055868a0156315823080932b9c024c18b00932b94024c163009302cc024c19300932b84024c5f300930644024c733009311fc08f402395ce008e57f8023801a008e0c5802395ca008e000802382c6008e05980238326008e57080238be6008e0ca80238302008e0c8802388fe008e08f80239026008e1928023855e008e580802388d2008e23d8023886a008e1d3802395ea008e0e780238862008e0e68023809a008e1b5802387aa008e5798023868a008e09c80238cba11ba006cae7001b02cc006c001001b058c006c2a1001b2bfc006c2c5001b11fc006c023001b2ba4006c7b1001b12d4006c47d001b11ec006cae5001b2bd4006c00d0093072c024c94706d5008e573802395fe008e05980238886091a000cae7000302cc000caff00030004011c2a10047245c011c16500472bcc011c41f00470134011cae90047110c011c44b004710b421a400195ce0006059800195fe00061a9800195d200063d88001883e00063f28001840200060b280018d4a000634f80018d5a00060068001832200060c98001831600060c08001832a0006570800195ca00062f980018e660006396800188fe000621a800188d2000623d8001847a000624d80018862000600080238986008e20c802383d6008e1858023860e008e4b4836a80032b84000caf500032134000c16500030b4c000c4c100030d14000c141000318ac000c14700030054000c079000301f4000c12b00030004011c04d004715e4011c36d00470734011c023034d0006169800195e6000611a800193860006000815a801b1f94006c7b1001b2b9c006c0b3001b0b14006c2c7001b097c006c53f001b1374006c4b5001b0c8c006c173001b0694006c1d3001b072c006c421001b0eac006cb01001b0034024c04d0093012402ac37300ab2bcc02ac0cd00ab270c02ac34d00ab09ec02ac4c300ab105c02ac4eb00ab155c02ac05502ab00cc0aac05702a90d4e573835381660d4e57f835388860d4e1a9844d832211360c9844d83161136570844d95ca113623f844d886a1136234844d88f611360da844d95ea1136045844d8bb21136026844d86d6113611e844d95e611365d6844d909a1132237cae508df1494237c539063111364e1844c86a72b9c1a9caff06a702cc1a9c443048f0d4c21a423b8476091a211c6ab08471eec29442418482108e42a831882f32bcc0bcc9bb02f1108657384218302108610584218082074a1e4c47716010c5607a84ba8437356c10dc21b062b19dc18ac59505610c360b182f48137026c18542af82c619aa136cb57055d099e0b1831684631064118c36d034d028658080a1869a028618680a0833709b40cdc31503373c8c0cdc19b04631274118c23104cd0f0603382b2870f000c1f7431785820bd217dc2fb15c10c5623784a284cf) (q (ReplayFast.packedGroup 6 0x15403ec20f15c9015e01f805795d6015e00080578046015e57f8057827e015e58080578a6a015e00080578046015e09f805780aa015e195805795fe015e57380578002015e48e80578046015e3d9805780aa015e57680578d56015e02b807d872601f6166807d95e601f6225807d868a01f6266807d85a601f6580807d898601f623a807d869a01f60c082c480af015402bc20f15c9015601f805595d601560008055804601563d9805595ce015657f80558a7e015626e80558786015631880559602015629a805580aa015e160805785ea015e015805780a2015e092822c80ab2b9c02acaff00ab000402ac02300ab1ecc02ac03f00ab247402ac53f00ab0f0c02ac63100ab2bac02acb0100ab015402bc53500af137c02bcaed00af015c03ecaf500fb14a403ecb0100fb2b9c03ec3b700fb1ac403ec41300fb0fbc25d405795fe11ea02ac16500ab1aac1c4403f800200fe011803f8f6600fe35a803f82c600fe000803f804600fe3d9803f80aa00fe35a803f95ce00fe57f803f807e015e2fa805785de015e17a805780ae01f601d807d95c201f6243807d95ea01f62ec807d816601f6162807d84c601f60c8807d830201f60ca807d83ee01f614c807d84e201f6234807d847a01f621a807d909a01f6218807d80f201f6260807d868a01f649e807d928601f64a3807d865601f627e807d828e01f615385ee80f32bd403cc2d300f32eb403cc4c300f30dac185403f800200fe011803f8f6600fe02a803f851200fe01f835a80af000402bc02300af1ecc02bc6b500af058c02bc02300af2b9c02bcaff00af000402bc53f00af113c02bca4d00af18c402bcb0100af1ecc02bc3c300af247402bc4b500af015402bc28900af136402bc03f00af015c03ccaf500f301e403ec18100fb108403ec0f7039501e6580807989be01e626e8079869a01e62a88079898601e6275807985a601e62668079855601e61c3849080af2b9c02bc3e500af02cc210405595ca015657f847c80930d14024c3e1077500fe39986228047008c01fcaed007f058c26c402395d2008e000802395fe008e57380238f76008e011803f807e012657580498a7a012629d8049809201560ca805580aa015e1db80578576108a02acae900ab0e9c02acae700ab089402ac1ff00ab071c02ac3c300ab14fc057404989322ba201fcae9007f000401fc6ab007f1eec01fcae7007f00fc024c18b00932b94024c04900ab092402acb0100ab0edc02ac21300ab17d402acaff00ab008c02ac2a300ab064c02acae100ab065402ac18100ab064402ac2a700ab02cc02ac5f300ab121c02ac23d00ab2bd402ac09d00ab213402ac55300ab00c402ac3e700ab04e41b540498002012635580498f7601265738049807e012657f8049804601262a88049832a01260c0804995d201260598049861a0126211804989aa012625b80499602012622a8049874e0126018804989f601260758384807f0b1401fc001007f1eec01fcae7007f2ba401fc91d007f2bfc01fc4dd007f12d401fc28d007f0e9c0e9402395ce008e011803f831600fe572803f832600fe570803f832200fe000803f8f7600fe355803f95d200fe48e803f95fe00fe01f804984920126580804988f60126234804995ea01262a980498bb2012607a84ba807f000401fc6ab007f1eec01fc91d007f2b9c01fc18b007f2b9401fc193007f2b8401fc181007f064401fcaff007f150401fc47b007f11a401fcaf5007f154c01fc5d90629008e5748023804600fe24c8aea80470b14011cae900470004011c7bb00472b9c011caff004714fc011c3c300472474011c4b500471374011c6ab0047143c011c1cb0047074c011c0fb00470e9c011c26b00471b54011c7eb011100561418015906e0056041830c801b2b94006c11f001b0ba42f94001801a00060b1800195da00060b2800195ce000657f800181660006000801595d6005611680158046005648b801595e6005602680158896005600a803f83d200fe574803f8f6200fe109803f89da00fe26a803f859600fe0e6803f812a10d200acaff002b000400ac00d002b058c00ac015007f008c01fc917007f2bcc01fc44b007f2b9c01fc37f007f02cc01fc0c5007f013401fcaed007f065401fcaeb007f08b401fc4df007f093c01fc03f00931ec4024c213009313b4024c11b00930b2c1e0403f95d600fe574803f81aa00fe06581cc80472bfc011c00100470034011c1650047058c011c01500472bb4011cae700470654011c0b300472bac011c22d0047008c01fc291007f07a401fc22f007f2ba401fc7b1007f084c01fc4ed007f135401fc2cb007f2c0401fc067007f1144101402395fe008e0008023801a008e0b18023802a008e576802395ce008e0ca80238166008e5758023845a008e29f8023807e008e3d8802380460126109804989da01261918049960201261658049869a105a01fcaff007f059401fc551007f2ba401fcae7007f093c01fcaff007f137c01fc18b007f2b9401fc193007f2b8401fc195007f064401fc0b3007f2bac01fc22d007f045401fcb01007f11fc01fc47b007f11a401fcaf5007f00c401fc4bb007f176401fc04f007f013401fc36b007f254c01fcaf3007f1a5c2484031874e022a00ac00d002b058c00acaed002b2b9c00acaff002b02cc00ac001002b) (ReplayFast.packedGroup 6 0x2fe2b9830e80fb01f457b40ab95c602ae05b80ab8172098203ec22f00fb000403ecae300fb2b9c03ec81d00fb01f4055c18b01572b94055c19708fd01f603e80ab95ca02ae57f847c80fb2bf403ec7b100fb08bc03ec81f00fb203403ec81d00fb208403ec47f00fb2bf403ecae900fb01f4055cae701572bfc055c4dd015702ac05fcae7017f168405fc0cb08d102ae00080ab95c602ae4a380ab95ea0d0a03ec00100fb2b8c03ecae700fb0efc03ecaeb00fb2bfc03ec35700fb0d3c03ec0ab00fb2b8403ec0b700fb168403ec0bf00fb174c03ec37100fb0d1403ec94500fb24fc03ec3b100fb15f403ecaf500fb072403ec18f00fb01f4151c58b05471f4c151c48b0a4501f603e8afe845f1edc57e40ed855603b657b80ed92a603b657580ed872a03b61a380ed869203b6076822f8c9e08ba14ccaeb0533172c14cc68d03e9028e23e80a388f6028a14bc181052f065414bc03115d10a5636481ae85232bf4148cae905230a4414acaed052b0b24179429395c60a4e0ce8293927e1962148cadd15ed078e22d81e389ce078e00f81e39abe078e11f81e39a62078e6a281e39ab6078e1eb81e39b86078e23081e388c6078e6e681e39b7e078e10c81e381ae078a0facdf503eb116c0fac4e703eb007c0fac0a503eb357c0fac23f03eb371c0facd3103eb35140facd5b03eb0f5c0facdc303eb119c0fac48103eb13bc0fac36703eb120c0fac42503eb36f40fac46303eb11e40fac41503eb39e40fac48f03eb09040facae903eb373c0fac0d703eb0a040fac07703e90a2e23e828b857e2b92144cafd05132934144c90b09c10a1e57f828785960caa13bcad108910936123824c84e32b8c138c1bb063d09b657f843484cf10ac572426384da0ada130cae104c30e64269425f88362b92127caf3049f138c127c4d1049f0bf4127c04f0661093633a8458848f1b9c31342419cf2125a11ac191046b12d40e54231800208c657e82318f6e14a2117c74309e5087e572821f88f6087e57a821f88d2087e23f821f8e62087e0e2821f95c2087e364821f8bb2087e292821f86f6087e10f822f95e608be08c81fe845b2b94116c47b045b2bd4116c469045b11fc116c731045b1edc116c7e9045b1f94116cae9045b0714116cae1045b1b24116c5d9045b0dec116c525045b1ef4116c507045b28d4116c1ff043f013410fc44b011d07fe57981ff922e07fe33180b58dba02d657980b5848202d621b8138814f029c05ac0b5051503a657480e9811203a601580e9874e03a614380e983fe03a607180e981d2087e01c8446841f14dc107c7e5041f2e3c290420995ae0d2a103c7b7040f1b24103cae1040f0344103c075040f2ba4103ca41040f0714103c0090579081602782058c820402101c06f0cf507de2ea81f7928e1302047c1cb011f0734047c08f074d07ae0ad81eb8e7207ae03d878683d317cc57041e78a7e079e008839a83c70f4412141ab83562b920f0c15b15d5077e57f847c836716cc0d9c5cf0367231c0d941c78e7a071e30384008137130c04dc08f0135069e02181a78022069e2d481a7887a1b0a0d1c5350925002e575800b83de002e2ca800b801e002e6fb800b88da002e575800b823a002e22d800b80ee002e10f800b803e002e181800b9b8a002e232800b8902002e00581a389de068e25581a383b2068e6a281a39ac2068e11f81a39b82068e23081a388f2068e20a81a3887e0932009c013034737140d1c465034712040d1c01f0347357c0d1c23f034737040d1c461034711e40d1c1df0347003c0d1c46d0347002c0d1c415034739e40d1c48f034707640d1cd450347356c0d1c3d7034736f40d1c45d034711cc0d1c383034739d40d1c1a3034f3a3c0d3c501034f192c0d3c1d7034f1a0416f41a58ada0d720cdc73d15d105ce03781738412047a0adc7a903cd055610281d2827f0fe4574413989922bca01fc23915d5006e01f801a8003000457b412b877a13a2068cad101a104962438af48237197418d411588d2106207bcb0101ef14d407bc2d70a8103d632d831a81d71b3c2ed40d9879209da06ac26104ed03361ff82768197110c065c3a7019703640cf40af814202be308832a814b357c11040a187b601f6299832a8003000403ecafd00fb2b741ad407186d2066a028c051005500060008afc80d327d4034c9e90341015e17d8af480ab31e402acc7b00ab19a42d1403f80d200fe03886b080773d7c01dc1ed00770c0c01dcdc50077119401dcdf70077120401dc4ef0077357c01dc23f0077370401dc461007711e401dc415007739e401dce8d007708cc01dcaeb0077047401dc0770077087c01dcd310077351401dcd5b00770f5c01dcdbd0077117401dc47300770e0c01dce7500773a2401dcea5007715fc01dc0a500770ac401dc2430077086401dc2230077075c01dc1e100770a4c01dc1e30077107422f402381020422000c35b0003015c000c1630003121c000c057000300fc000caeb000319ac000cae700032bfc000c0550003015c000c03b00032b84000c07d00032bd4000c5d900030004011c02301431ecc050c91d014300fc050c0a1015f2c04057ca45015f045c057c7ef015f02cc057c2c5015f098c057c191015f0654057c1f7015f1634057c3c7015f18e4057c469015f0fc4057c3d5039902861338aea80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x13c034c069018f2914063cae9018f0714146406995ee01a6352806995c601a6000806995fa01a607e8069809e01a657f806982ca01a6058806980da01a657a8069823201a606380698b5201a602180698d3e01a65808069903201a64118069901e01a639680698e6201a60fc806980d203d60c880f58e0e03d638480f5840e03d63af80f583a203d606780f582ba03d62fc80f5877a03d64b483ea80d32064034c80f00d30694034c6a500d32bf4034c81900d3208c034c80f00d32b8c034caff00d3245c034c00100d32c04034c07500d328dc034c2e500d312fc08d404f95ee013e352804f95c6013e57f804f81fa013e57e804f922e013e000804f9602013e40c804f9046013e407804f82ca013e570804f8d92013e034804f8a7e013e008804f83ce013e2f5804f8a0e013e217804f8c3a013e2f9804f85ca013e07a804f824a013e4e1804f809e04ae18d812b8a3204ae0bf812b88fe04ae23e812b834204ae0888524809f2064027caf7009f1a94027cae3009f01a4027c53f009f17ac027c165009f208c027caff009f03f4027cafd009f245c027c001009f2b84027c6c9009f079c027c61d009f2c04027c011009f10bc027c2e5009f12fc027c147009f198c027c5f3009f1a7c027c6ab009f290c027ca45009f0674027cae9009f0014027c059009f0524027c05f009f1924027c04f025704ac23d414995ee0526352814995c6052657e814996020526522814995d20526355814982ca0526000814995c2052640c814995fe0526364814980d205260f381498c3a052600881498a7e05262178149948605260ce8149800a052602c81498bd6052607e8149922e052633181498be6052634f8149840a052623d812b95c204ae57a812b907a04ae248812b899e04ae265812b824213d2092c53f062503d652080f5937a2a4a034cae100d32bdc034c0fd00d32bf4034c91700d32c04034c81900d3208c034c0dd00d301a417f40dd8bb20492034caff00d301a406ec1a901bb01a406ecaf701bb1a9406ecae301bb000406ecae101bb1b2406ecaff01bb03f406ecafd01bb245c06ecb0101bb208c06ec80f01bb2ba406ec12b01bb219c06ec86501bb03d406ec0dd029318740a4c2e5029312fc154412b95ee04ae57e812b960204ae574812b81fa04ae48b812b903207f207ac86701eb21941f3406995ee01a6352806995c601a6063806981fa01a657e80698d3e01a640c8069904601a640780698e5a01a63988069825601a6580806995d201a6522806995c201a657f8069922e01a60008069890e01a6331806995ea01a608c806983b601a603480f58c0e03d617280f5897e03d2034cae100d32bd4034c83d00d30004034c6c900d30f54034c14900d301a40e0c2e3039901a657a8069834201a6034854482572bdc095c6a502572b8c095c00102572b84095c6c90257031c095caff025703f4095cafd02571a7c095c6ab0257208c095c80f02570594095c72d0257121c095caf5025704ac0e0c3d5038307340e0c1cb038300d40e0c1b5086904ae000812b95c204ae57a812b83b604ae364812b95fe04ae48b812b816e04ae303812b819204ae195812b88fe04ae153812b8b8604ae49e8244818f2bdc063c6a5018f2b8c063caff018f03f4063cafd018f245c063c001018f1a7c063cb01018f2064063c823018f1cb4063c731018f0fb4063c431018f10f4063c44b018f1a64063c1fd018f0bfc063ca35018f2ba4063c1f9018f2b84063c469018f067c063c1c1018f0684063c487018f01a4063caf5018f20f4063c8bb018f1764063c0c7025507e657f81f9838a11a20b8c6c902e30af40b8cae102e300240e240fd81fa2bda0aec6cb02bb2c040aecae902bb29140aec30702bb163c0aec2bd02bb17e40aec17102bb1d7c1d640fd95e603f622580fd809a03f60e580fd901e03f640c80fd8e6603f657980fd889603f60ae80fd95c203f62d480fd8d4a03f657180fd904603f605880fd833203f20d2cae9034b069457340fd95fa03f658080fd82ca03f657f80fd835203f657480fd948a03f657380fd889603f602680fd839a03f615080fd813603f619180fd85a603f651b80fd946a03f615b80fd8b2603f627c80fd8bce03f20aecaf302bb01340aecb0102bb208c0aec16502bb05740fccaf703f31a940fcc6ab03f32b8c0fcc00103f32bf40fcc1f9054701ec151caff05470b64151c1a90547102c574415d95fa057657f815d82ba0a8e2ec82a395ea11ea0aec2a302bb2b9c0aec81902bb2bfc0aecaf702bb06440aecaf302bb2c040aec82302bb203c0aec2af02bb0b4c0aec36f02bb2bd40aec1db02bb0adc0aec1a902bb2ba40aeca4502bb071c0aec2e502bb13e40aec31b02bb1a240aec15d058b0eec23f41c7838e2b9a0d4c44b035301340d4c1cd035306d40d4c1a908690ade57382b788960ade02682b7868a0ade4b982b792d20ade14682b785520ade574808e85532c04154ca4505510abe39982af95e60abe02682af88960abe04d82a28553046c20542a388522bca130caed04c32bf4130cadd15ed094e3db8afc848b165c580421592a608564b785e0819f142c067c0cf0a8d038e071821584a60852117ce77045f39bc117ce8d0959072674581c99d1207263388e6e81972bdc065cae30197251c065c8bb0197177412240bf8086) (q (ReplayFast.packedGroup 6 0x660008019816600660088019828e0066050801880532bd4014c5d90053076c014c6c900532bfc014c1c70053008c014c49100530674014c32b00530f3c014c4c1005314fc014c87b00532134014c5bd07e9009601080258d4a0096571802595fe00960278025803a009600080258016009657080258d92009657e80258d3e009640c802582ca00965798025804a00a629f8029802200a62f58029885e00a628380298be600a623f802988f600a623e8029880a00a62928029831200a629c802988fe00a623d802988fa00a62e180298a4a00a657a8029892200a60888598804b2bcc012c001004b1b24012caff004b1cc4012c487004b0374012c1df004b0cac012caf5004b11fc012c32f004b0464012c405004b1494012caeb004b06240ff402195fe0086010802595e6198a010caff00431ccc010c4690043112c010c47f004311ec010c47500f10076352801d95c60076005801d8e66007657f801d95fa007634f801d904600761f0801d803a008623480218042009623f802588ea01e2010cafd0043208c010c021004b241c012c14f0979008602780218d4a0086571802195fe00861ef802180020086412802195fa0086005802195c200861f0802195ea00860ed8021881e00861ed802180aa008675580219e3e008636480219f1a008635580219926008666380218e6600861a880219c5a008640c802182ca008669e80218042009616c8025922e0096532802594be009657980259d0200967be802580b200961f4802595d200966e680259b66009622b80258a0e00961478025948a00965258025897200963cc802595d60096066802581b20096694802583ca00966b48025807600966a980258a1a009637c80ea8043002c010cae100431a94010cae300432bfc010c3e100432bd4010c5d900430004010cafd0043076c010c3db00430d14010c6c900431a7c010c6ab00432064010c82300430594010c4bd00430084012caf3004b0164012cae9004b0094014c19d0053055c23f4025800600961ac81c680432b84010caf500431764010c83d0043170c010c4f500431534010c12300430674010c60700b50076570801d95fe00761f0801d95ea00762ec801d800200760ed801d868a0076364801d87da0076225801d95e6007648b801d9176007641e801d897e007609c801d89ea00762a6801d829e0076090801d833a007630383b280170eac005c04f00171ccc005c6a500172b8c005caff00173e34005c82500172bf4005c00100171aac005cc930017331c005ce2d00172064005c82300170594005cd3d0017010c005c0b1001701b4005caf5001707e4005cae900173734005ca4500172934005ca4b00170074005c431001710f4005c44b00173df4005caf3001739fc005c0d90017245c005c119001722ec005c699001712d4005c07b001728dc005c0a1001711fc005cdb300170094005c02300170cac005c3df001712bc005c47d001711a4005cf1f00170154005c40f001713ac005cd69001715cc005c00b00430ca401040258002009641180259032009657e802588fe009634c8025946e009657a80258896009657980258232009657f8025901e009638380258dea00963af802583460096246802587be009625f8025895e00960ab802589d600961c3819c803b209400ec6a5003b2b8c00ecafd003b07e400ecae9003b291400ecdcd003b2bfc00ec165003b02c400ec06d003b3aac00ecaf5003b010c00ec3ab003b013c00ec733003b3e3400ec001003b1aac00ecc93003b331c00ece2d003b34f400ec469003b16a400ecdb3003b017c00ec0a1003b11fc00ec029003b064400ec707003b1c2c00ec6f5003b1b2400ec6cb003b074400ecd69003b354c00ec1a3003b3df400ec32b003b01a400ec0d9003b0d1400ec3df003b11d400ecf1f003b015400ec025003b08cc00ec305003b0074015c4e700571304015c02f00571294015c2d3005725bc015c12f00570174015c12700571064015cf13005700f4015c0410057004c015cdf500570b7415c402980be00a62d480298d4a00a6571802995fa00a60fc802995d200a6525802995fe00a60278029800200a640c8029804600a619580298d4a00a6571802995fe00a602780298e6600a6234802980be00a640c8029800200a657e802982ca00a6058802983f200a65748029949600a62d48029804600a623a8029875600a6522802980d200a60508029808600a6355802987be00a6014802b830600ae1be802b805600ce2758033806601860e6806195c6018602e80618c92052a014c04303950086571802195fe00861ef8021868a0086000802182ca00860a5802181020086084802185b20086030802189f200861e2802180e600860c7802195d600861fe8021804200a60f58029817a00ba011c32f0047068c011caeb00470c44011ca350631007657f801d95c600761ef801d8096007600e8023869a008e0a580238042008e2aa8023815e008e275802380c2008a012c469004b00a4012c025018f012c063c34d018f1554063c069018f00ac063c4eb018f00cc02e405f8d4a017e0fc805f95d2017e0b2805f8d56017a034c49f0811017e29f805f8b52017e571805f8162017e021805f95fe017e000805f8866017e031805f8962017e02f8069851e01a62ab85ba809f2c04027cafd009f) (ReplayFast.packedGroup 6 0x2b8c015c5dd00570b64015c9170057241c015c91100572bcc015c04d0057112c015c42900571994015c01300570644015c2d3009d009657e802580660096012802b95d200ae026802b889600ae0e6802b836a00ae214802b806a00ae57f8434804b1ccc012c033004b10a4012c44b004b0134012c09b004b016c012cb01004b00ac012c827004b00cc012c44b004b009401ecae7007b19fc01ec429007b00f402ecaf500bb002c02ec2d300bb2bdc02ec05500bb241c02ec91100bb058c02ec2a100bb02dc02ec25900bb0c3402ec15b00bb1cf402ecaeb00bb124402ec2e500bb15c4161405b8056016e413805b8e66016e019805b8896016e012805b95ce016e33f805b807a016e57a805b809a016e005805b8026016e169805b95ee016e02a805b82c6016e150805b816e016e186805b82b615ea02acae300ab177401d402b95ee00ae005802b804a00ae573802b805601565808055806601560268055889601560e680558852015656e80558a520156359805595d601561978055876e015601a8055812a09b201ec033007b1ccc01ec36f007b112c01ec04d002500960198025804a00f616c803d807a2bf2027caf7009f2b8c027cae1009f1704027c03b009f24fc027caf5009f0674027c59b009f0dbc027c3b1009f03fc127403d8e6600f6332803d95c200f6214803d889600f6026803d801600f6009803d85a600f61b7803d95ea00f657b803d8bb200f656e803d807600f61f4803d83f600f6109803d89da00f657f803d800200f60ca803d839a00f6333803d874e00f622a803d861600f6574803d812e00f6015803d85960a6a01dcaf700772b8c01dc9470b8100ce579803395ee00ce48b8afc80572b442634029886616c2012caf7004b247457e40218f762bf200cc733003311d408a40138136072a005caf700172064005c82300170594005c6a500172b8c005c00100172bf4005c00b0027004c00cc0b3003301ec00cc2a10645004e02780138d4a004e571801395fe004e57e80138002004e35580139032004e0b280138032004e1ed80138042004e05b80138162004e09680138716004e57080138d92004e06e80138802004e0098025922e0096579802580b2009657480258e72009623f80258e7e0096575802584c6009622980258a4a009623a824c80271a94009cae300272bfc009c01900270f84009caf500270004009c021002702c4009cae100271b24009c0b700272064009c0dd00270f54009c00b0027208c009c117002711a4009c08f00271a94009cae300272bfc009c04f00271ccc009c82300272064009c00b002711a4009c021002702dc009c001002702c4009cae100271b24009c40100272094009c01900270f6c009c3df00270154009c3e100273aac009caf500273c7c009cdb300272bf4009c6ab0027324c009ccc700271a7c009ce2d0027203c009cd3d00271cb4009c73100272ba4009c73900272bac009cdf700250086352802195c6008657f8021803200861ed802187be008602a802187c20086755802195ea008678f80219b6600860058021809e00863998021904a008657e80218d5600866498021998e008634f80219c5a008640c80219046008640780219a7a008639680218e6200860128021804200a657580299bee00a6014802b88d2004e6e680138466004e2738013803e004e08e801380ee004e0ec80139a8a004e6b080138442004e6e2801388ca004e240801389de004e007801388da004e212801395fe004e57480139f1a004e00080139efa004e19180138a26004e51b8013946a004e2298013881e004e23a80139ad2004e2ca80138436004e0f7801383c6004e009802b87ae00ae158802b88f200ae06c802b9b7a00ae121802b882a00ae22e802b843200ae73c802b848200ae125802b844600ae247802b870600ae0eb802b9cea00ae11d802b839200ae06a802b8c9600ae25c802b89b600ae067802b8e7a00ae39d802b833a00ae172802b82ea00ae31784f080532bf4014c1650541008600c802180420096352802595c6009657f802587b6009657e80258002009634f80258d560096411802582ca0096396802583f2009602c802585420096570802595e6009636480258be60322010cafd00430594010c2a100431a94010cae300430004010c00b004304fc010caff00430064010c3e100430d14010c8190043208c010c117004311a4010c47f004311d4010c36b00430fc40e6401d8db200760bd801d82ee00761da81cc8033002c00cc04f00331a9400ccae300332bfc00ccafd0033000400cc69f00331aac00cc8190033203c00cc1650033006400ec487003b077c00ec32b003b2bd400ec32f003b0a9c00ecaeb003b087c00ecae9003b068c00ec3fd003b1ce400ec6f5003b100400ec507003b008c00ec1a5003b02dc00ec13d003b051c00ec661003b1a2400ec19d003b04fc00ec4ff003b05ec00ec177003b0ed4085401980160066352801995c6006640c80198a7e00662f580198a7e006657e801990320066411801982ca006615083228017013c005c6a500172b8c005caff00172bf4005c00100171aac005c81900170594005c00b00332b8400cc01d003311a400cc0210033009400cc04d0033112c00cc019005311fc014c47b0053023c014cae900532934014ca4b0051006657f801995c6))) (q (ReplayFast.packedGroup 6 0xf651b803d95d200f60b8803d880200f601e805d80b601760e2846880b72b8402dc0dd076500f6005803d95fa00f6012803d821a00f612d803d890e2bd201bc023006f2bfc01bcafd006f009401bc00b006f094c01bc01d006f19fc01bc1cb006f073401bc401006f0e6c01bca37006f00dc01ecae1007b00f402dc25b00b7121c57a4037804600de57f803795ee00de57e803795ba00de0128037801600de3998037809e00de1468037855600de0e2803783360b92015c02300572bfc015c00b00572bdc015c25300570074015cafd00572b74015c02500571ccc015c44b005719fc015c03700571004015c39b005728dc015c05b0057013c015c2ab00570b94015c28d00571cf4015405b95fa016e011805b803a016e129805b8016016e399805b8896016e33f805b804a016e57f805b8852016e01b805b8736016e51b805b809a016e570805b8896016e0e6805b84a6016e01e805b84b6016e2438af4807b00d401ec1c7007b2ba401ec1b5086900de2258037809a00de0e68037885200de129803795ee00de56e8037832a00de0098037809e00de243803786ee00de155803795ea00de49e8037928600de1468037811e00de1f8803795d200de3f78037948a0bda019c00b00670074019caf70067057c019caff00672bd423d402b838a2ba2011caff0047002c011c01d00472bdc011c0010047057c011caf508f5007657f801d95ee0076399801d803a008e0278560803b0074011c02300571de4015c00100572bfc015caf700572bf4015cadd0057002c015c05500572bd423d402395fe008e00e802395ee008e57e802395ba008e01280238016008e3998023804600ae34c802b8b5200ae570802b809e00ae0158033800200ce303803387c60c8a015c00b00572bdc015cafd00572b74015c02500571ccc015caff0057008c015c69900570074015c04f005716a4015cae100572b8c015c60300570f8c191402395fe008e57b802384a6008e000802395c6008e011802b928e00ae57a847a804700ac011cb0100472bf4011c7b100472ba4011c8070047094c011c01d00472bdc011cadd00470094011c00b0047008c019402b816e00ae00e802b95fe00ae129802b95fa00ae3d8802b95d200ae0158037800200de57b803795ba00de0058037803200de169803780aa00de57a847a806713dc019c4cd00670004019c0b700672bdc019c56300670854019c0e70067178c019c0db00672b84019c6f70067064c019c52b00670894105402395ee008e005802395fa008e56e802384a6008e000802395c6008e3d8802395d2008e00e80238c2e008e57080238cca008e0e2802395e6008e2c2802395ea11aa00ecaff003b2bdc00ec733003b00f400ec04f003b11ec00ecaf5003b2bdc00ecafd003b2b7400ec025003b002c00ec2ab003b2b9c00ec05b003b2c0400ec03d003b11a400ec253003b11f400ec475003b017400ec20d003b255400ec01d00472ba4011c21f00470924011c3a700472bac011c1d300470cbc011c03701ed007657b801d95fa007656e801d804a0076005801d8556007602e801d841a00760a6801d87c60076573801d899a00761a2801d8aba007602d801d9602007601e801d88d20076129801d803a008e0118322803b11d400ec47d003b11fc00ecafd003b009400ec1cf003b0074019c4350067017c019cae100671b24019c5d900671494019c24700670184019c08f00670134019c0330769018612980618a12018609f80618a2a018639f8061876e1afa02fc25300bf2bdc02fcafd00bf2b7402fc02500bf02fc02fc50900bf1d84191405d95ce017601e805d88d20176129805d95fa0176012805d8c0e0176570805d80860176047805d95d2017602e805f9496017e00e80d280bb2b9c02ec00b00bb2bdc02ecafd00bb2b7402ec02500bb133402ec47d00bb016c02ecb0100bb00f402ec46900bb181c02ecae100bb010c02ec08f00bb2ba402ec0e700bb0d1402ec25300bb008c02ec38f0a0d008e573802384a6008e29f80238ee6008e011832a807b2b9c01ec03d00bb016c02ecb0100bb094c02ecaf700bb2bf402ecadd00bb009402ec00b00bb112c02ec11700bb1a6402ec4b500bb2bcc02ec48700bb0b3402ecaf500bb197402ec1df00bb0cac02ec8bb00bb0cbc02ec3e300bb2bac02ec22d042d00f602d803d960200f6129803d95ee00f657e803d95ba00f6012803d801600f6571803d8c0a00f601e805d8896017608b805d95e601761f18662807b2b8c01ec615007b2b8401ec6cd007b1ccc01ecaf7007b2bf401ecadd007b002c01ec03d00bb0b4c02ec05500bb2bd402ec40d0601016e57b805b8e66016e02d805d80ba013e169804e80bb2bdc02ec44b00bb2bcc02ec8bb00bb2bd4243405b8016016e57b805b84a6016e57e805b95ba016e012805b8556016e250805b8aba016e073805b8c0e016e302805b95c2016e571805b80b601761f6805d822e017634c805d83fa0176520805d956a0176555805d946a0176574805d8bf60176294805d89da19aa02dc28d00b7010c02dc1cb00b7073402dc1c500b706642cf404f8cc6013e14e8012807b1ccc0094033937a2bca015c1810057089c1054025804a00ae57a802b95fe11ea012c0250057094c015c00100572bf4015cba100572b9c015c00b00571ccc015caf70057) (q (ReplayFast.packedGroup 6 0x12e0588140809307dc57a403180d600c2004c00900930594024cae900932bac024c163018500f605b803d81661002017c47f005f11f4017c28b005f135c08f4009800200260178009806e002605b800995fe0026004803d88fe00f623e803d88f600f6572803d89b200f6005803d857e00f6036803d823e00f657b803d829600f60a0803d863a00f61b5803d80fe00f61ef8648805f1364017c009005f0004017cae9005f2bac017c0b5005f00bc01ec09715f900be57f802f95d200be575802f80f200be572847c80132bfc004c0c700132bf4004c009005f008c017c16309b100260638009801200be0b184d880132ba4004c00100131eb4004c19100132bac004c73900131f94004c42900132bcc004c0c90013059c004c16b00130024017c185005f0f64017c0cf005f1b24017c079005f19fc017c27b005f17ec017cae1005f10f4017c431005f05f4017c187005f02c4017c043005f067c017c1d5005f00f4017c04b005f08d4017c02f00930cac024c06f009308ac02440cf95ca11f2064cae901930004064c0cf01930584064ca4b0193032409f40cf8002033e15e83a081930644064c42901932bcc064c00101931eb4064c10f01930684064c3af0193245c57b40c795d2031e57580c795da031e3f280c780ba031e13080c78402031e57f80c78016031e572847c81870984061c41f15f9030673a81c8817f0f8405fc3a315ed02b60568afe817b017410740b584a607aa047c08f15d90096005802480f3017403c40af95da02be01080af8d560a0a014c163005300a400040ad825a1b02055c2d501d9028637280b4813b02cc055403180622b8a015c02b15f9026e02e8276812f2b7457b408f80160822040c40b15f901e6005862280e70594101406d88fe05ca034c0d115f9019e2348afe80c300cc34d405f84c20a1202ec7b115f9016e5d08afc80a72bb4029c253067100f60b2803d806600f63218100806f182c01bc0c115c500ce1bf8af680630d84018c0c3006302b4018c3c500630f6c0a2402b87da00ae2d5802b922e12ca013caed004f0b24179402580420d02011cadd15ed007621e85928023002c008c011003b20dc00ecafd003b2b7457b4011876e0046008801d95fe007657b801d82be007657a847a80330644208401180160046186801184c20a0a005c00b00230074008caf70023004400cc15f00332bd400ccaff08f50046012801195ee004657e801195ba0046000801195fe004600c801195c20046021801184a6004600e80118022008e0f3823480230004008caff002311a4008c47500230064008cae10023010c008c01100472c04011caf700472bf4011cadd00470094011c00b0047008c013c191004f1bd4013c30f004f2ba4013c1a3004f0cac013c2cd004f10a457940238002008e57f802388d2008e23a802388fa008e0058023804a008e57b802395fa008e56e80238022008e58080238032008e57080238046009e058802784a6009e00e80278802009e0158027876e009e116802795d6009e11c8027865e009e22880278566009e1958027874a009e0ac80278422009e0338027859a009e097802780a6009e2b9802680570004015c253005708c4015c4ed00570c34015c32500570b04015c1e115d1008e05880238002008e02d84688033004400ccb010033000400ccaff0033094c00cc01d00332bdc00ccafd00332b7400cc0250033002c00cc6c90033079c00cc4870033037400ccaf500330f5400cc4bb0033076c00cc47f003311d400cc4690033008c00cc321003300ac00cc0b300331b0c00cc1810033115400cc08b003300c400cc01900670d34019c1bd0067025c019c2d30067157c019c1510067055c0ce402b800200ae364802b84a600ae57f802b803a00ae06e802b801600ae57b802b95fa00ae56e802b802200ae580802b88fa00ae23f802b8a4a00ae23a802b871600ae200802b849a00ae015803395d600ce11c8033865e00ce35c803382b200ce1db823080570004015c25300571004015c15b00571ef4015cae9005708c4015c2490619008e00080238d92008e129802395fe008e00e802381ba008e57e80238022008e580802388fa008e23f80238a4a008e23a8023804600ae1c5802b880200ae126802b8e8600ae11b83f6804702cc011c01100472c04011c00100472bfc011c25300470074011c6c90047079c011c48700472bd4011c0dd00470f54011caf700472bf4011cadd00470094011c00b004711d4011c46900471b0c011c18100471154011c29700470064011c1cf00471cf4011c2d300471e1c011c4cd004728d4011c34500470a1c246401195ee004657e801195ba0046012801180160046011801195fe00460198011805600465798011859a004601b8011802200f6059803d890e00f6195803d95ea00f625d803d8b0a00f64a9803d813a00f602d803d807a124202dc193034d00f657b803d801600f657e803d95ba00f6012803d804600f6243803d95ea00f625d803d92b600f6015803d95e600f624a803d803a00f6570803d8d9200f61c6805a806f008c01bc01d006f00dc01ec043007b2b8401ec6c9007b037401ec3d5007b121c57a4037804600de129803795fa00de00e803795fe00de57b803795ba00de0128037805600de5798037806e00f61f6803d8d3200f60fe803d85fe) (ReplayFast.packedGroup 6 0x14e260805382760b92014c29f0655006601a801995e6006601e8019805e006605b801995fe00660b1801989b20066005801980c200662fa8019802a0066014801983be0066039801988d2006600c811e801b003457e40298bea00a657f8029868a00a61f080298be200a61b5810a801b2bfc006c163001b1364006c023001b00a4006c53f001b00bc006c0b7001b002c006c035001b2bcc006c061001b17d4006c01b001b2c04006c069001b01d4006cae9001b2904006c0d5001b2bac006c053001b003402cc0db00b3270c02cc31900b3038402cc71f00b306340f4400d805e003657f800d82c6003626c800d861a0036041800d80160036068800d8cf2003605b800d80c200362fa800d80020036219800d81a60036570800d8be2003613c800d801a01660aa814080a7058c029c02f00a702dc029c4d900a7008c029c53f00a70184029c6c700a70a8457b40298a7e00a60308029803600a65808029800200a601480538cfe014e1f680da805f0184017caff005f058c017c4d9005f0044017c035005f2bcc017c03d005f2bdc017c6a5005f121c017caf5005f002c017c469005f039c017cae1005f02c4017c019005f01b4017c02f00a702b417c401980c2006600d80199602006600080198032014e0b4867e807b2bf401ec91715ed00d601a803d806600f601e805382c6014e26c80538866014e5708053890e014e57a80e6806b00d401ec001007b00dc01ec061007b058c01ec4d9007b2bdc01ec6ab002100d657e803595fe00d60b1803589b200d6030803595ee00d600d8035960200d656b8035861a00d60418035800200d622580358cfe00d60268035806a00f601e805385a6014e05f8012806b2bfc01ac163006b136401ac00b006b0c3401ac083006b000401ac44b006b19fc01acaf7006b013401ac061006b10a401ac1cd006b00d4029c05300b306d421a405395fe014e26c80538036014e580805395ae014e000805395d2014e0358053948a014e1548053946e014e1bc8052807b013401ec163007b006c01ecb01007b2bfc01ec001007b0f6c01ec4bd007b016401ecae9007b01ac01eca45007b28dc01ec03d00a5018603e806182c61362029c1a505c9005600d8015960200560b1801589b2005656b80158016005201ecaff007b0f8401ecaf5007b0f6c01ec01b007b2c0401ec001007b07ec01ec07b01b9006e57f801b803600f629a803d801200f6299803d800200f633e803d84a600f6030803d801600f6029803d95ee00f657e803d84c200f602f803d816600f601e806780b20952029c07f061900f657f803d803600f629a803d95d600f6004803d8cfa00f6000803d84a600f6030803d801600f6011803d85d200f6033803d8a6600f6298803d802a00f6192803d8a9200f657b803d80b200f6356803d8d3e00f6579803d803200f601e805387c2014e2f880538456014e57a805381fa014e08c80538356014e0508ae080331b2400cc439003100f657f803d803600f629a803d801200f633e803d80c200f6575803d800200f6129803d801600f6011803d85d200f6192803d809600f61db803d80a600f6299803d80f200f6053803d807e00f203cc00b00f3000403cc25300f32bdc03cc33f00f30ba403cc14100d9019e57f847c80c32bfc030cae508f9006e00d806185a2018603f806181ee012e000804b95da012e129804b84c2012e576804b8016080200dc01b00972bb4025c1630097006c025c09715d9006e186801b81ee006e00d804b81da012e570804b8162012e02180f48037098400dcafd00372bdc00dc06100372bac00dc0ed00372b8400dc0b10037000400dc25300372bfc00dc0eb00372bd400dc0f70037002c00dc04300370cfc00dc05f0037080400dc4410037006c025c08d0097019c025c47f0097100c025c04b00f3020403cc11f00f306440ea401b8002006e129801b95fe006e1ef801b8be2006e00d807980f22ba2030c0ed00c32b84030c0ff00c303dc030c30d00c30984030caf700c302c4030c00100c3094c030caff00c3002c030c08f00c302cc030c0bd00c3010c030c05f00c32ba4030c10100c317c4030c32b00c30234030c53f00c3018407440ff861a03fe07680ff95c203f605880fd808603f607a80f782262bfa07ac26101eb000407ac25301eb002c07ac0b301eb017c08540ed81d603b657a80e795fe039e00080e788fe039e23e80e795ca039e36480e78016039a075caff08f5039e2ec811e81bb00cc06ec33b01bb000c12d40db80660c4a06ac1630cd5021e0dc8087810e18da069c0b701a700dc083409d95ce027604e834e804b009457640d18a3e034603e8836819f2bb4067c2c105e5032657a80c9866a032619980c9909e0872049c1cb0127024c0ea40c79a7a3512061caf7018722ec061c947072102d60a183a881030e9c040cae901030edc040c2cb01031fbc040c4a7010102ce0578af6812f01fc178403f8e8a00fa04ac06306c102061d38081833e020657480818596025203fc2c900ff0b04004406b95d201ae580806b948a01ae000806b8f5a01ae03a806b8c6201ae040806b875a01ae579806b806601ae1f6806b809a01ae035807f82c601fe080807f854a072a035cb0100d72ba4035c00100d71eb4035c07900d701ac572407995da01e6005832c80d72bfc23e404b80d6)))) (q (q (ReplayFast.packedGroup 6 0x3e7c6800f80fa003e716800f9b9e003e6da800f9ad2003e0db800f9a7a003e0f6800f8606003e6e2800f88ca003e649800f81ae003e119800f81d2003e698800f9a8a003e6b0800f847e003e6e0800f88c2003e128800f89de003e007807184ae01c621280719efa01c6042807189ba01c61df807195d601c66fa8071850201c606980718d1a01c618c807188f201c61c1807183ba01c603b8071818201c612080719cf201c607680719d4a01c62478071848601c60df8071843201c6111807183ae01c611d80719d4201c61378071810e01c203fcaf500ff018c06a407195e601c673f80718d1601c6173807180fe01c678f807080ff2bcc03fc0d900ff2bdc03fc91702f10036573800d8086003605c800d84160036082800d84e60752004caff00130174004c25300132ba4004cae700132b94004c00b001302fc004c05b00132bf4004c03300132bdc004c0570013026c004c01700130edc004c00d00132b84004c0b90013082c004c07f00130024579407f808601fe0ea807f84ea01fe044807f861e01fe242807f80fe2bd2004cae50013002c004c25300130174004c02100132bf4004c05b00132b9c004c0bf00132bdc004caff0013015c004c017001301f4004ce2d001336d4004cae9001306dc004cd3d0013324c004cb0100133df4004c00d00132b84004c0b90013082c004c22900130894004c02500130ee4004c3f300110036572800d80160036030800d8ade003657f800d80b60036129800d80ba003657e800d95ee003602b800d802e0036580800d81360036573800d9efa0036574800d836e003605f800d9a7a0036010800d992600366da800d80fa0036716800d801a029e57580a781b6029e09a80a78252029e2388008801b0edc006cae9001b2b9c006c225001b0efc006c7c5001b082c006c4dd001b006c006c08101c5002678f80099f1a002657f80099ad2002657280098012003606c800d801a029e57a847a802f2b9400bc00b002f2b9c00bc0bf002f034400bc3b7002f1fac00bc3cb002f099400bc20b002f2bac00bc4dd002f02e400bc017014f2b84053c2b5014f03fc053c24d0add026e005809b80ae0342047cafd011f2934047c9070a25014602e805195fa0146053805195ee014602b8051811e014606880518136014623e8051876e01463f2805185960146572805185ea014623d805195ea0146000805180c6014603680519182014645d80518d1e01465798051809e01461f680518876014657e80518b56014605a8051875a01464888051875601460848050814f2bdc053c057014f11f4053cae5014f01ec053c53f014f0434053c09d014f0644053410f831610a2086c063021b2bfc086caf508f5042e1f685a881cf0184073cae101cf02e4073c19301cd030e12e8af680f701ec061cae50c9901ee57f807b8ef201ee03d80c395ee030e07080c395ea11ea02ac2c905e9000e061800280930124001400180020152084c5750005028e051800281ff099c00140ab8156000a07ec00104e103ee00082928013002407dc299000503de00481f48197000406540f58012086a079c33f000503b600482b081d700240ec40e98012139a073c27d00050386000815e81bf1b3400140dd8a36000a06dc0010bf903562c8800280cb019400140d38b96000a05fc197000502f62b48002816700042b240b18376000a057c0df000502b6000839e814f0afc0014097872a000a04ac00106c9023e19f8002811b0d1c001407f867a000a03cc0010a2d01ce000850280db1774001406b85aa000a034c9450005019e49f800280c7251c00140618ba6000a02fc61b00050166351800280af1a9400140538c0a000a025c609000500f630a800280771954001403980020ec201ac00109a500c600085de805f0104017c03903a900a602181d4804b000c012c06f004b177402b402388e22bda00cc00300331a8400cc02100330064011c023004b2b94012c025005300bc014c00b005320dc014c3b700530bd4014c0f30053000c014c02300532b94014c6a100530084014c00b005320dc014c02900630094018c02f00630edc018c2f5006312d4018c0fb039500be001802f804600be572802f803200be573802f801600be0cb847e80532bf4014c91d15ed008e23e8afe8033006457f401b83e62baa00cc00300331a8400cc021003300dc00cc01100332b9423e400d800200360068af6802b2bf400ac02307510036460803a80130004662400395c60006000800395ca000e57f847c8003000c000caed0003121c000caf500030004004cae101cd000600180018096000657f800195da000633380018036000658080018fd6000657580018fde0006574800195ee000656b800180160006057800180020026129800980be002657e8009867e00262fa800980860026058800980c6002604a8009806200260378009823e002623a800983220c3a001c0010007000c004c03700130184004c16300131364004c52d0021000e01a800395e6000e57f800380c2000e2fa80038036000e580800382c6000e186800389b2000e0178003816e000e0068003890e000e01e800395ea000e57b800395ae000e00a80038d4a000e45d80038032000e004800386be000e0148003868a000e1ef8003897a000e1b5800380c6000e04a8003831e000e03780038006) (q (ReplayFast.packedGroup 6 0xb24176402d80fa00b6002802d80aa00b603a802d807600b6033802d80b200b600d802d95c200b6021802d817600b6019802d826200b609b802d85ca00b627c8662803700f400d400f8262003e09b800f95ee003e172800f80ce003e005800f80fa003e03a800f8076003e007802d95ea00b6099802d82ca00b6347802d80e200b607d802d815a00b627b802d80d600b6037802d95e600b605b802d95c200b6019802d87ba00b6184802d836200b6022802d8c3200b6016807280fb008403ecaf700fb2b3c03ec67d1601002e02a800b95da002e129800b801601f60798af680eb01d403ecaed00fb002c03ecafd00fb015403ec25300fb03cc57b407595d601d615d807595fe01d601082f280e72bd4039caf300e70dbc039c33700e7027c0484059806e016602c807880e30594038c68700b90156326805580120156576805580aa01c6575807185760bca035caf700d72b3c035c13100d704dc035c2e500d7019c035c03b00d70014035c13300d701ac038c0fb00e302b4038c5e500e300cc038c91d00e302dc038cae100e32bcc038c0450cad015602a8071960201c657e807195ee01c65678071826201c609b807185ca01c6033807195ce01c601d8071801e01c657a8071826601c6038807382ca01ce07d8073812a01ce05680738bca01ce05b807380de01ce570807395e601ce0c982fa80e31934038c00909b1017657b805d959e01aa02dcaf700b72b641e640558c9a0156004805595da0156164803e8037018402a400f801e006e572864c801f003c00dcaed00372bfc00d400f95fe003e57b800f8262003e099800f826e003e02b800f815e003a02bc02100af0aec179400f801e2baa02ac03b00e50146022805181520c9a023c6e5008f020c023c7e3008f14ac023ca950b6900fe57f803f85e6006a012c131004b04a4012cae7004b0234282402188fa002200dc47d0011006651a801980f6006600c801b95ee006e567801b9602006e148801b94ba006e39c801b80360086576802195c2008658080218522008601082f2802b00541c14021855a00860218021803a00860cc8021830600862c9802188d2022a00ec043003b00a400ec01d0395006e01e82948033002423e4017891e005e25580178ce239da00acdcd05010046230801188c600466e680119b7e00460db8014801f01b407e400d80622b82004c47f00132b94004c00d00130024007caf7001f015c007c00b001f003c008caf500232bfc23d400f95ca003e036800f8ab60382004cae500132bf4004c00f00130034004c00900232bdc008c05700232b74008c91700230e74008caff0023004400bc075002f0ea400bc053002f0fb400bc04f07c5005607682e0801f2bdc007cae5001f0024007c057001f003c00ac0b70021003e572800f8016003e57e800f95ba003e04d800f876e003e004800f95fe003e006800f817a003e570800f95e6003e023800f801e005622580158cfe005608f80158a4e005613f80158a0e00560128015807e005600d80158332005604081cc801f2b94007c00b001f0034007c0bd001f2b84007c009001f01ec007c0bf001f2bdc007c00f002b10a4579400f95fa003e48b800f82160052006cafd001b0034007cadd15ed0036573800d95ca0036005800d801a003e574800f80a22bfa006cae5001b002c006cae7001b02fc006c009001b0034007c033001f003c00bc0f1002f03e400bc1cb002f12d41a7400f95fa003e004800f95ca003e005800f95ee003e02b800f81e6003e57f800f95ce003e572800f8016003e028800f802e003e02a8b00801b2b9c006cae5001b002c006c00d001f014457f400d95ca0036005800d95ce003605f800d80120036006800f816e003e0078019804200660ea80198032016e0b280108033006402dc10300b709e417a402195ca0086005802195fa0086004802181e62bda007cae5001f002c007cafd001f0024007c00f004303cc57b400f81de003e57f800f80aa003e580800f802e003e02b8af6801b2b94006c00b001b2b9c006c0bf001b0064006cafd001b0034007c04d001f010c007caf3001f2b84007c0ff001f15bc007c00f0043041c010c16500430344010caf700431a1c010c1b300430fec010caeb00432bfc010c66300431fa4050400f95ca003e005800f95fa003e004800f81ca003e007802181e62bda007c00f0043015c57b400f95ca003e005800f81a2003e1db82f4801b0064006c101001b0414006c44504150026004800d95fe003602d800d80ba0036129800d802e003602b8af680132bdc004c00f00132bcc004c05d0013094c004cae900130084004cae50013002c004cae7001302fc004caff00130024006c00d00e32b84038c07f08f5003e572800f8016003e129800f8042003e02d800f80ba003e574800f95ce003e05f800f8012003e006800f95c2003e2b7800f81fe003e007807195c201c6580807195fe01c657b807195ca01c6126807195d201c6573807180ae01c604d8071876e01c6038807d844a01f629a807d8f8a0ad2038c04d00e32ba4038cae500e30184038caeb00e31f0c038c03900e302dc038c20b00e30314038c27303a9003e572800f8016003e129800f8042003e57e800f80b6003e02e800f95d2003e573800f817e003e57f800f8012003e006800f95c2003e2b7800f81fe) (ReplayFast.packedGroup 6 0x33c003caeb000f2bf4003c007002306bc008c739002319f457440078012001e576800795fe001e003801195ca004600780118012004657f8011819e0046575801180060046573801195fa004657480118f5a002a003caff08f9000e57b80038006001e57f800780c6001e57a847a80072bfc001c52f00070024001cafd00070074001c003000f2ba4003c005000f2bfc003c67d000f2c04003cacf000f001c008cae10023064c008c2f300231684008c029002309ac134400780c2001e032803480072bfc001c01100070024001c0070007033c001cb0100070074001c47b00072bd4001c003002b11ec00acaf5002b11a400ac011002b2bf400ac009002b001c00ac0cf002b2c0400acacf002b2bcc00ac429002b060400ac015002f0134045401580c6005600e801595e600561bb8015889600560e180158186004a008c011002b2bf400ac033002b245c00acaf3002b199400ac021002b112c00ac04d002b10a400acae1002b073400ac181002b11fc00ac47b002b10d400acaf5002b026400ac0630191004657f801195ca11f2003c00700232b94326400795fe001e00380118326004605c8011808600460148011812600461348011808210d2003caff000f2bf4003c01d000f0094003caeb000f1934003cae1000f00e4003c031000f0054003c011000d005656c80158036005651784cc80230134008c44b0023013c008c01300230dbc008caf5002327cc008c84d0091001e00480078062001e78f800795c2001e0178007807a001e6da80079c5e001e69e800795d6001e069800788b6001e0748007803e001e3468007814a001e1b380079bea001e57e80078c9a001e6b480079abe001e11f80079b8e001e2418007884a001e00e8007805a001e1aa80078056001e649800780ee001e0128007800e00460758011818e004607a801187ae00466e1801188ce0046240801189de004600b80118022005623c8015882a00560948015826a005623880158072005657980159cfe0056337801580b6005673980159d12005600a802782de009e06a847a802b2bf400ac9c3002b193400acd69002b3df400ace2f002b16ac00acacf002b3e3400acb01002b036400ac027002b0054117403180c600c657f803195ea11ea017c01d005f0384017caf5005f2bfc23d402b95c200ae00e802b809600ae070802b95fe00ae57a847a804b2bac012c01d004b0094015c039005700bc015c03f005700b4015c129005704d4015c47100573df4015cafd00572bfc015c02b00632b3c018cad900630334018cf8d006312a4018c031008f018c023caf508f500c600480319c5e00c669e803195d600c6069803188b600c60748031803e00c63468031814a00c61b380319bea00c632680319ad200c66af8031847e00c66e38031890600c62128031804e00c66e6803188ca00c6240803189de00c600b80319e3e00c61aa803180c200c600e8031816600c601880478b42011e64980479b6a011e03b80479b82011e0758047818e011e23080478502011e23c80478706011e20a80479cea011e1208047880e011e22580478852011e2108047832208f2015c01d005700fc015c061005700e4015c02b008f14fc023c07b008f011c028c09d00a30644028c1810479011e031804788f62bd2015cafd00570074015c5ab005700ac023c045008f0004023caf506850116514804e807f2b943264039803a00e657e8039922e00e6483803995e600e60168039821e2b92017caeb005f0094017c01d005f2c04017cafd005f0174017cacf005f00bc01cc18b00732b9401cc02d007304d401cc1290073160c01ccaf500732bfc23d402f803a00be214802f95e600be001802f95ea00be57f847a804b2b84012caff004b064c012c5a9004b02e4012c043004b10c4012c269004b00bc21a401d82ca0076004801d85d62bb2004c009003b11f457f401b80c2006e4f6825e80171934005c00900172bb4005cae700170094005c6c900172b84005c6cb00170644005c00b00370bb400dc2c900372ba400dc01d00372ba400dc64d0037002400dcaed0037020c00dc75f003728dc00dc3970037054c00dca4b003702c400dc0470579002e0c8800b95ce002e364800b95c2002e213800b95e6002e012800b8ee6002e51b800b82ca002e021800b8396002e1f6800b807e002e00d800b801600e65748039949a00e605880398072028a01fc01915cd00963268025801200965768025804a00fe0078ae8804b009401fcae7007f1b2401fcae1007f010c01fc191007f2bdc01fc03f008b2bcc022c917008b150c0e5403f832210a2012c191004b009401fc42915e5009657380258d9200965708025808600963268025801200963658025832200960678025839600961f6802595ce009639c8025804a00fe282803f851200fe046803f95ee00fe5d9803f89c200fe0d6803f81ba00fe54d86728077014c01dc08d00771a242a7402d80c2036a010c06d0043039c57a401b8042009a007c2c9001f0084179400b95fa002e3438510800b0014005cae50c990016002800b80162bf2002cafd000b00fc002caff000b0b24002cb01000b003c002caf7000b01d4002c03b000b0154002c0050037019c00dc0590037006c016cae1005b0144016caf3005b2bf4016c00b005b2bfc016c021005b00b4022cb01008b))) (q (ReplayFast.packedGroup 4 0x60268001809e0006009800180021472005cafd00170014005cb0100172bdc005cacf0017000c005cae700172bfc005c01d0017032c005caf508f5001e57b8007959e001e1558007948a001e5558007956a001e574800780ae02aa002c009000b000c002cae7000b2bf4002caf7000b0014003c7ad000f19f45744005800600165738005800e0016029800580be00160118005806e001664980058012001657f8005819e0016575800581a600166d980059efa001657e80059c5e001669e8005800a002e326800b95b2002e567800b95ca002e6b4800b8016003e7c6800f8d1a003e06c800f8032003e188800f95d2003e0db800f9e3e03da002c009000b033c002caeb000b0074002c005001f0254007caff01450016002800f8006003e573800f800e003e01e800f95c2003e029800f81be003e57f800f803a003e57e800f811a003e344800f801e00465748011949a00460478011864600461f6801182da00460228011870200460e58011833200462c980118aba1422007c009001f2bb4007c00f15fd0016001800595ce0016003800580a60016004800595fe0016067800595d6001600e800595fa00163b080058e7200165748005800a004604680118d12004605a8011864600461f68011808a0f8a003c003000f2b9c003c009000f) (q (ReplayFast.packedGroup 3 0x74000cafd00032bdc000cacf00030004003c00700172bcc005c44b001719fc005c00b001b003c006c045001b11fc006ca2f001b0034008c05d00231444008c03b00232914008ca43002306bc008cae900230674008c057002301a4008caeb002301e4008c64d00231f24293400d806600364b8800d83e20032007caf7001f2b3c007c097001f1a24007c911001f019c167400b95ce002e029800b835e002e39e800b8e86002e574800b80ae2baa003cafd000f2bdc003cacf000f245c003c9c5000f2314003c0070a21000657e8001800a0006580800195ee0006567800195fe000600e80018016000657980018896) (ReplayFast.packedGroup 1 0x15fe0006000800395ca11f2000c00300032b9c000c00500032c04000c00900032bb4000caff0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001000000000101022001000000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001000000000101022001000000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001000000000101022001000000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 96, 109, 113, 120, 128, 168, 188, 252] 0x1000000000000000100001000000000101022001000000001101020002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
