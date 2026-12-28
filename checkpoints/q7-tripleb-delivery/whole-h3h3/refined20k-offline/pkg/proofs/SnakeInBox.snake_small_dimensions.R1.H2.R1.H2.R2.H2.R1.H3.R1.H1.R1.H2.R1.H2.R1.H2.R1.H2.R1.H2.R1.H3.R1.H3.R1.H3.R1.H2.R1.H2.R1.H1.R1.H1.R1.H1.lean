import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346584d)) (.fork (leaf 0x10616d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10e1b9)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11718f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc598a7)) (.fork (leaf 0xba1542681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xd219c32849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1922a444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21742a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1be17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10e1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469895)) (.fork (leaf 0xf61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca35462845)) (.fork (leaf 0xf61bc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1101df)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21e42c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19626c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d432835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10317b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x104151) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1e23a472869)) (.fork (leaf 0x10f195) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32829) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0xe618c29833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239c728e3)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x10a17b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1c62ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1c61cc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239464869)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1181df)) (.fork (leaf 0x19226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc59837)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x117197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45688d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2844e895) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842c851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x20238460881)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a23346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2754369435f886613a21a6cb3708ee11fc06084a904ed0d2e59681910a1a0ac21a4c6170f6e1e6a1a3caf510550d165698ab8866b0f8c1ef82768663074c596432f95962a24586432d957a2cf2195ca11142609d2194c6d716510c9e4f389eb16910c9636d8b28864704fc0a0827686430dcc1b88272863f0dbc1b68272863b3f2c7ed42cf859e387a18dc2cf1c390c661678e1a862f0b3c70c4315859e385a148c2911a710c4e1488d3686230a4469a430f852234ca186c2911a610a5614a8d2a86170a546944309852a349a183c2951a490c1614a8d22853f0a7c6874303853e3432180c29f1a150bfe14f8d0885e30a7c68342ef801633fa15ac2b5194d0bb615a8ca485d70ad465142e9856a32820cec19d19090aae1558c7485cf0aac63942ad855a319a14ec2ad18c90a4e62b8293053a3122172c29318890b8e591866c85a32c9416842b396420aca021cb2100850b8620d813085bf2ccc28582cb066d0b763d987350f310b6e4658a6111ed0b6613e865f126e194a16bc13516550b5671a8e37059b0b3459942cf9c26000470a42bd907220ec41e883f04f224744908b488563073c59642a980b62cca049c09301190a9663e8c7f014719ac0518b34853f340c13f8d04852b347c69081938e9e2cb40c9875116710a4669682831a5d0a3e6778ced19822de4661400b995a002c15182b519d20a3c64b8ca71972002c15a819d19d20a3c6758ccf19a233046618cb5194a0af464a428f99b2335c6468b71191d002e16782d5056a32a41518c9b0562322c1558c7b05520a4414a829f054a0a3c0058fd91fae302a005c00b18310a3e1478c26854b0a94618429f853e30fa14ac295189d0a461488c5e85530aa463642d5997a32b2167c2b5054606746698cd51982330c6568cb9194e326415ecc8518fa2da463f4293852630cc13d8c3485270a4c61b42b5993a0a0464f42a3833a0ac4644419d856a0af4151829d0526316462d8c53188e31246218c37033a30d215ec2ad18d10ad61558c7685630ac415682a918d50ac61558c78855b31840018c62855731bc13e8c7085530a441518c5c85230a541488c4c852b0a7c14a8c3c853f0a9414f8c2e854b0a941548fd71faa3022154c00b182d0a961478c2485470a4414e8c4a85230a541488c3a852b0a7c14a8c2c853f0a7c1518fd51fa6301a151c00b18290a7e1478c22853b0a441498c3885230a541488c2a852b0a5414e8fd31fa2301214ec00b18250a561478c2085270a446148293052a3f3c7e68c00852b002c6074293851e3072148c29105263f447e78c028527002c6084291983e0a3e5928c1a80172c84606400980122eec005428d80122ee4005428980122edc005428780122ed4005428580122eac005400780122e3c0054005800a2d640034283800a2d5c0034281800a2d540034003800a2d4c003400180022d44001427f80022d3c001427d80022d34001427b80022d2c0014279964e2c8c5a24277964a2c845a1427596462c9c5a0427396422c9459f427180162c7c004426980162c74004426180162c6c004425f80162c5c004425d9626002a12dcb11001508ce54e800a845b2a6c005422b93fe002a110c9fd001508764fc800a841f23d4003420b91e6001a104c8ef000d080e476800683eb23ac00341f191ce001a0f7c8e5000d076e4718006839b22dc00141c9916a000a0e3c8b3000507164588002838722ac00141c18ec2001a0dfc75b000d06f63ab800683771ca400141b98e4e000a0dac69b000d06ce34c800683631a4400341a98c96000a0d3c641000d069631f8006834718ec00341a18c6e001a0cfc635000d06762fd80028337001c2fc80048333001c2fb8004832f001c2fa8004832b001c2f980048307001c2f880048303001c2f7800482fb000c2f6800082f7000c2f5800082db000c2f4800082d7000c2f3800082d3000c2f2800082cf000c2f1800082cb173c00441618b9600220afc5b30011056e2d8800882ab16b400441538a5600220a8c529001104f62928008825b148c004412b8a420022093c42d00110496173800482430b94002411f85c6001208ec2e10009046616f8004822f0b74002411585b20012078c2d7000903b616a800481c30a5400040df8522000206ec28f0001036e146800081b30a1c00440d7850a002206ac283001103361408008819709ec00440c984f20022063c1a7000903160d280048187068c00240c18342001205fc19f000902f60ce80048177066c00240b98332001205bc197000902b60ca8004812b05ac000408b82ce0002044c1650001021e0668004810b032c002408381920012040c0c7000901fe062800480fb030c002407b8182001203bc0bf000901d605e800480e702ec002407181160002037c089000101b6043800080d70214000406981060002033c0810001019603b800480c701d4002406180e20012023c06f000901060368004807f01ac002403d80d2001201cc065000900ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17f64868b308bf7085c5be821a8bf336e44208dba8bef3b744c98ede8beb36e44228dba884309bc21086fb026517ce4ea84ff137223ec13a45f19506244a2f7c2f7137117b659688950c461ec22f5cdf904de37da2f4cdc71b722e346dd45e7933e2d222f2cb2902162dcc08445e3912a217a2f0c87310c1145628a8b328bbf0b2c25045dd8116022415841d783ae2cb22ecc26f111a223c5968b2b0a32175e02d82b08bab06344468b2c8ba72aec4978b348ba31844485426f965e174413788991659174644e8b2a88c3118459e4525965a1d3429243ff87fe264c59a433d867a2cca24dc49b1671159628c8564879b09ec30342ef879a3b22151c745107620ba14fc937126609d209dcb2b05ae2dbc09d429587c20f745a342919d160d74746419d93762fd44db400b8ba2174c14882950556347414f800b195a067465a82ef051e332a005c2ef051e0a8c6678ce7001634022e9c5c31a8d17466a48d568607170c6a242ab860617441758ce705560a8c66845d199fa0bac6708cd719b233ec6778b7b19d90bae1558ccd195a0ab61498cb085570a4c0ce8cb685270bac2e885d305560ab42e782928ba70a9464145d18b6a324a2e7cb330ba2173c5958c530c5231422e8cb2d18a6017c62845cf98a2017462945cd9c0a001c70345cb9c86001472245c99ca20bdc72945c79e161074786457d8afa2cdc7b78a871ee115f67b784f91ee10fe61fc8f9b0ab63e621fccb3707f23e6c2be8f9887f30fe459e42ed9f760a347de42b59f8600247e242a3833a32ec15a85b50546325a0cec2ed0b8e0a940ce45c78b6a3252152cc7d054a2ca404f8c7e8b8734ec59787711a7916fe04d8097166a273c594434d966e10cc1a645bd8e9a223441945b7809e0cc2127cdb9049e36ea2dacc8d016a323a2d9cced19de1c7c38c827883a71d344468382839f2cc447d89d50c1e242a05bcb2d039e02dc0e945b1850209da2d7cb3113aa2cc430c88f9121516b616282f3052d153659e89350a9916ae309879a89833d4c2608f548b472cdc5198bf11469165676e8edf0972269459a4587967a2adc5fb8abc8b0701cc03b82148b03021c04082148afb15f42bbc55b166d159e2b38b3c8aeb0f3c08a83d48acb0b2c24b45619666106c2afc057066d15763b88b2e8ab72b442c08b3c8aa31c2c13c454d959a280c55f454b8db22ca22a4c6d104b2043a2a3c4a9095609da2a2c45508a609ca29ecb33083a0d0229dc91b124a09e229ccb35119e272c49a8acd0a6d0bde59d82f7166514de4b38b348a6715e421d856c8a5f28bc59b4239847209da296cf5314ca3d52295c9a1134e09e2294c21516ca086227cc4f91675149e17b84e88a4b1e9c59644e5967613ac5d084e48a472ce416184a90a4312845c0849a88530d9c214405d80ba2cca28fc65d0da5118e3e687d3169110be5968b33077e144c2038337039e03c41c0c0b704ed04be4a6838080772cbc3b687ef10c100de014802b004a09ec01b803b008e0184594812f08862cc42318b3a825f00dc594842f0a3a2cac0208025004e0b5c097813a885f2cac598803716520104012802704f610bc09c813b165e224c43c8b2f13aa108443285171375110e2218879165d118e5968b2907722cbc4ea887908c610741df4463965e26ec4de88f903522ccc13a84070eda118c431451d965e21e43b4889910c5145e3f287e30a1323e413a44ff929613fa280cb31038e13fe47c89b887f33e647cd83f915aa2cd2271c50b09c513f6597888f0fce219227dc87910c113de4cd899704f113ce19d8b3289df35cc6c3423d9b7208f46dd44e385960d0a09cc1391655137e597876910d113764b78b3489b3143426241c79662070c0e3890a89af1d1c41544c7898e2d1a26acb2d03b22e0419844cf8e621caa262c4e31675130e7c182871f0912e676e83e51dbd12ce7a98f5514de29c413c448b82762caa244c3670ac9121e1b38566826b2cac5b68134816b02d43438b2a890b3abc76244839e2e0a1478c44179f4a105a23ac8cf166d10be59d8b2d025e01840158025077d109e21d856288272cbc43243bf9666144c19d412f806e2ca42098427083a0efc343812f085e110e5978769070910be3678443085d0a261448fae882f0a247d6440988122cd21dfcb2d00c200ac01283bf082e2cea234ca5f14ba2d22231c89d165d107620e8b3288c315ac5c5856088af295459c4209966208241058908888b2ca443c86d483b72cc40ed81ef1211110e5e18702885b233c59a42af855e10b2217c6cf0e0110b64698b3688571e540df8792885315e42b24427966200dc01d839b165d109639b8278882f2ccc289833c88272dbc59544118afe07dc2b3440b8afe159a1e2cafb078910261c98b950729101e5968513066110067a984ad1ea90fe67cc858b1f350a267d482891f550fce3f887ef04e90fae1958ab6878b1d3441543c1965221e436943b987362cba0ecc1d916590ece41a8bed10590e863d38bdf0f510e7e3c98bdf0f210e2e59e81f707150e6e594887906e90d7e5418a8b06be2cda1ccc8cf159a28ba1c5c57b0ad10e264a687ed0ca50e1e24e8b9b093d0e1644a886287071f9c579882a8703252c13a437f96660cfc5cc833a867f0cfc599437b8fce2cf21bcc2890b6d05e60bc873d166d0d1e3f3834686ef159459e43759652) (ReplayFast.packedGroup 6 0x17862e786a71bad173e2e286a51b8117162e186a31b55170e2e185cf1b2d170e2da85c31b1116d618685b51ae90c36178830d1ac1024e13e8013063e024a178c30505e2353a2e0cb2f035e17821afc35f167516a620e89f08afb228434744c396162a521b1cb0912510aee2d482ba863b17141b142d38b8a0b4a129c5c504a50ade2e082b685270a4c35a42a585263374152857d19e90c161498305063a337a1fcc4c307f11ac626186b08d5b1ab435846ef9ea23d82376cf4f1ec11b867a88f5e8dbf3d3c7af46db9e5a3cfa36ccf2d1e791b5e77d83188dab3b6c77746cf9db23bba366cedb1dd91b2e76c8eec8d933abc76346c79d0e3a72362ce891d391b0e7448e9e8d830c4473845cb8b9639ca167cde1059d1afe6f182ce8d7b36dc6e546bb9b6a372a35ccdb71b991ade6c78da08017002c6bf46b599ba0c12149c6b5052632ca35accaf19910ad67d982b486273ec415a430b9f663eda181cfb11f6d0aae1558d6885cb0aac6b3400b8556002c6b542ad85ca3542155c6b506060c4c18582ad0556346a35ac2e51aa91ace1728d52856b3ed415a42899f4e0a221fccf9707f11ac67ca83f88bff3e4c2ff46af9f2217fa261cf6d09851ab67b584c2889b3da422645c79ece113218dcf6506350c667848318862f3c1c18b44839e0a120c2e38f108907120c78e46ab9cf217ae16a8e62862338c418845cb9c660c42187ce2f061d0c2671583088b93389c18342d5862a17242e58e2505aa38e22e5c5cb1c8d17262e48e54859f37d416742ff9be60bfa174cdef05d117366f582e6862b1aa418a85cd1bd217ac6fd45cd8b9a3822354cdd30d4f36f4352cda70d47364c2e7cd850b8735c42dacd5d061b0bc46a5430599e60a92178c57d0b6a0c341828d1519e20bc22dac5c31a7d15f666d831d995e331214ecc4305390bb6620829c856b0c7415a82ed1f810ad615a8fc8863b0c742be82ed1f7d15f615a8fc68987130c7c0857d1eed130e2618f8a889b11347bf857d1ee911362618f8886370c6c7be857d1ee50c6e2618f8686330c642e38f148633120c7904317862e171c789431789063c7a188c311062e0b5472043178b96393a188c5c91cb90c3e187831105aa38fa188c5cb1c990c3e2e48e5a86130c2418782d51c790c3e2e58e4a8613172472c4307860e0c2416a8e3a8613172c72443078b92395a167c2cf060e17ac70143078b9a384217fc31b05fe17ac70042ff8b9a383a174c31905d217ac6ff42e98b9a3832173c31705ce17ac6fe42e78b9a382a172c2e506220ab468c830885cb170c6a142a5854a0c3c18382ff1a2d0a962e18d40853b0ba42da82a505ce0a7417285ce8883113459c844114122cda32ccf790a2a3dea2e9ca0d0e661f84324418b8af616342c485d282df09fc0d5818b02dd179e76e8edf0b2a179a329c27d0cb2194a046c27d01220232350cb2f112a217a34fcb390b36177a2d6c0010b5916ae3db85aa8d3b217c597442988522cf2267c27f099d147e594851e871309f41c442db800a0b6a34dcb3d159e282c55c469987aa2e6c1eb42d98fba0b6234bc075010a0f4a34ac3d916de0f4a192cb290daa2f141924135826a04e2349c863165d033e14080ce8d231ec459645698ad22cf22b5c56b1679125e24b8b38800f001c453468d8f5e2cb21c7c38f16691a2e00088b88d1328c459b468794a22ce233dca59167119e65298b388ceb001447b4671949e2ce2087c10f165119be3698b288cdb1b54594466b90ca2cba333c861165d19864b68b348cbf25a459a429780020a5a32ac0b5164e1a22328c96b1669193e4898b308c9b2444598447788ee2cda218c27f02dd0e361c68b3487230e4459a439387262cd21cbc39716690a161428430872b0e5459a464b84fa0232084c1091651044e0898b288217042c594410d821a2ca2088c111165100d613d803483ab0754596447f88fe2cda23dc47b166d11e623c8b3688fb11f459b449989322ce2250c4a11671127e24f8b38893b127459c41d183a22cb203cc00300f113ae2758b3a89d313a459d44e789ce2cea324c27f0e550a2e003828a86730ce459944ed89da2cea323ca33166d191651a8b368c8724245984641946e2cda31fc90b166118f61468b0c8c77243c598434186822cca19bc337166518e655e8b3c8013002458a4637956e2cf231ac867165d18ce5168b368c632afc59e462f95762cf2316cab9167904ce0998b2a826304c459545638ac62cf2315c27d0ca5188e3828b2a8c3b1bf459545db90c62cba25ac85f165d12be00485da860312bc25a8b4685d7187459842ad86020bac67b8cf919de33b4147862305d633dc1478ced19de33e43878cd919ba331c1568cac8c472ca40a38cd719ba331c1568cac85d70bac311862b05d632b41568cc9195e0ba42da82a505ce0a742e782e518822d74621462b85d6330c6638cad0559188e6608cc7195a0ab230fcde710fa379227bcedd09ee3b7a30dcb2f10c22f8c432460d965e21e401d460985e60bd41394587967a2bcc3f385868c0f2ce42d28b3903221592302cb2d0356062c1584445965218642224603936e2fcc4de46019ada1eec6b7439987322cda21fc43f04e504de09b8b2a86772ccc19b833b057e018c13b45cf8b9e31521fcc3f91f3d17fe1fc8f9c85d70bac67142a5854a32022dac5b51921))) (q (ReplayFast.packedGroup 6 0x2ca430c837487372ca430c839a8dfb223437e4861911a1bfa42ec0b30265216e16b807502612166579863690af2cac09f80a9026d1c2620d80b3079d1546384855090ab084c05f821690a7064c3a6849a90a3050c0a28b46884f2cf42bc842680bf017c59943eb967a2bcc1f5484f851e0c140a38cd690872cd41c68ba3071d1eee59a83670f2315fc1c740d59dee1b7c18b86ad0c260a2479c88071e96105c7ad85c70d5d032606a80c906611e3614182788ee31c3439946598cb21eea176c2ed0f211b5e17687708d671e3436b431b85da0c6a241c78d0905173e32c86b28b931d9c2e443098ece0c2214ec659053a173c6ed430f8ece0c3a360c7670d810b9632c82e4855b196415642ab8cb20aaa2f5c659053a17aa2e2c659053a171216ac29d0cb21d9c16a8ea685e30a7432c82f08f1f0a7432c85cf1ba90c5632c829d06290c3632c829d06190c1632c829d06090a3e32c829d051d170e32c829d0b8636ba35bc00b0d6d1ab617686ac87f30bb41fc46b185da1ac2226c2ed0899171e17685c68db71e3c36d46d98f1e1b6218bc78d062d0c663c68efd06311c163c78f288c271e3c79542af8e0a0abc59a44a7966e2d1c25384f108f9063e0c784308bc7178c5974537966a09d442488c10a6d16ae2d586130f6e210a32fc41d13da2ccc16583ce8ca3197c5f78650909324ec49e8274908b14340c682b090872f5c3ca41d183a22e140ec48419676144c0d684c4907736e41268dba87e30fa41f88b4690732cf43f38af50c6d20de677870f19d91f0659a8eb509721f0241acb2f0fce2cbc27e888f17c2217a419cf5b1eba14b47a18f46905322043c948279ea61fd47aa4823853a196418684ef062a18046ad482191f6207e4e589b8821b2ca40868b650221207673b8e9b103739fc72f8e68902f1e3c3c68f31166e39dc7358e7f1d363ab47608ed51dd23bdc18b8f2b1e72204479a8f2909063bd47728ed11d7a3aac409ce971cbe1a92408c2ed1e9a1f2c37786b10b8e203e14486af082e201a401c82d17ca20aa149c88f0fca0a4a25eca65097a2ce23e9c879013a2ca2005c6591a92200c005478f96763c8c2208f248cb334440bc8d1285db196459d429d853a0bac17647678ece2cd43c78b308f1b3c0477f87d30f1a2cc23e9c7d31651201e7dc82b490070ab415548018c4a1d223fecb3905961fe62858496809b013401b80348acb159459c47f594f229dc13c47f3880a10345a347ef8e0e26e23aac7af0eaa09da3f6c41d13da0f623f5c2c307be1a520a3ccef028e33b23f0c8c30a5d012e01b804b006913e654284f9166d17f615087e083eb17f40fa863e8fc30b1c14b47d393ca2cc21d0c3a1165915be2c8856f0ad91e6e24b849f0586031413b415d82ba193a39ac35304ed0b763d9873505ba2f043cd47cf89e22d1a3e6c7b304f11f2e7ad8f5d08023d047a341e99ada07a46b747c99672061c25583868f8f36e44238dba8f8b18046ad82e68f8735e46a482e68f833af4152ced11dc90a4e33f882a851f0a4c14782a48f77356c1728d7d1ac6352415647b19cd239fa34bcd6d0f9235ba085c10f02161a5c02082768f5f2cd404c83e308111eb676e83f51dbd1eae2d282cb079e2ea41ed47a99672126c5cc849e8f4f3cd47a34525812e090c2fd41a1965a14943a681a08cab36446cc457d8caa15f44fb47a59b72212c6dd452b9dba14ac76f41bd906206f441547a1814e033a3c8cb391e86100436f8f4b1eb61dc23c7ce21055e388a3c6ceff081e3c023b3ce210e0a388a253c4a70ecd06860d0868c8f1720e43c5415d978219320acccef19da05640ae82768f1720fc5a447859daa3ba23c0cee91ded1dfe79c877b9e963d6a1ffc3ff04ed1dc635685c705121abc181841706251d9e2528b468ecb36646d647638fa21e423b0c5fd17de18ea3afc65b0c55182e30583cc834b18fc0d2864e8ebb15fc2b1475b96621864541863e8d031a0431546699652277430c8b290cd2220433747598a2613122c6c8790ead15de2c685768eaf1da4435471d8af21c723aacb35054e0f7c1cb4753896a2f84335460f8c1e0f323a8c7750ee609d23a7c76f0eda09d23a4c611079910de21c843704e51d0e0c684308e7f1db4267473d938e274c2344739940a281c13a473391861a2a2adc55b0af218ba396c1dd03c60cd2395ca6114c609e2394c55d09f51c9e2208433088e2cdc392cacf0c59028605080a381462ca2391c26f0cd51c862bf871d8ab618b221fc43d087d1c6e5798b3885930b2414b441188222cf238cc1ff03fa09ca38bc2a1052d113e228844f04e5162e04e838e8a43148459c455b8ab6162c59b440f881e277c59a4715813a2cd2386ca0b141a09d2383c9d716611c164688b308e073ba477584b91da23acc75e4701966a272c29b46ff965e1da443986348dfb2cbc3ba84b48def0934108459392362cc2197cb39094e164c250428d93a60a34441832e8de72ca40898b6702191ad659c85a5031e125a355ceb91da51aa675c8ecc8d4f3a4475346a59cca39ea2e6ce651d0117262e685c88d4736fc6ea468f9b7e376a2f5c5c31b5117866ca8da88b6b36546d743158b6a361a183cd4d1ac90bc61788d5e85cf35346af42d585aa1aac74942d585aa17ac73e42d585aa0b9c18383151c510b5616a8e6685cf178417386a91bd9) (q (ReplayFast.packedGroup 6 0x22444e8a030ff922760ba8b36885b280c2168b3890d3155c29a8039093e13fc3fac9cb0e2a21923a1c4ff137223ec1f94539813a14e207fc10701fe084a24fcb2f0fce2cbc594827f10f22cc44ea8893166626e417b89bd083a127c30d866b165a09bc3a1842f00b613f45954743937a1c064dc841d0fe912ee25d8a65167110b63a18b2d0c36228409e8701013a10b2328cb35054e0e5a29bcab315562ac455180390a6a154c2a185590aae21a429b8b2f0c06186c20e88b5013a027c59a86510c5602d44b883d48a6f09fc597861b116a027404f8b351396208429b486984fe2cbc5968743167228441c182750e9e199c410871511691c0604e809f0e010e0e59681ab0862064c0b78b2f0526180c3a98b2b083a09bc43480b50c56027c43289b905ee2ccc1c188aa90d310745958b3300b6219e0988b7302651d0e0d5874290cb1c1c4e5839288eb0abc1cb817508e9210e57a8ac087a70f545cb83d2855f0abc59847f585ee0cca1cbcb35072e2d9c1c844fb965e1d3c27d42d182d6059c1688b2e8dff223c41546fd80b60efa344c707137116de59c867b17b619e2253c0b307a900e659787e700722cd449a8b2f1662180c4e5841d13720bdc3a984a7070606ac4468b2c894f2cbc3a9826f166620d44468b2b165a06ac455449f965e06ac59688790c35119e59683a5866622aa1c1c26f083a2cbc446833396662cb4029851309e6019420342b780a204d2051cb37159a280c15b409f813e028a17dc7f5000609da17cc6fd165d0b4e279833f0a2a0b3433842d190e61d3c33342b78d122f5c32042878fce2bcc560425180060fbc13b417391f22cc20a8c18d092d04ae05a80b303a504260ba82128143000c13c40398072136c0508b2f0b7216ec29a85530ab2042409588a1165a144c599412b82562cbc0448213042a21f40668223165a1f9c30d412b82561f9c3a9826f111a223c5968b2b03c60942095cb330a0a0a52084c27f165e0424143833511422cb40bf843102e62cdc0a88acf02550a1e457833484a7237c3454251809e0742111c507052907b6596804f04ca07620a8cb2f10e6224a095c6ff165a143459c8af3113904263ef88af066900e609580a10b7216ec29a85530a8615642ab886509c22cc4434833510ca0bdc13f8039165e21e444988ac80732ca401c8141106a2caa01cc86510d20e9419a83df05ee005c007827f165205440848b2910d20e9419a83df05ee09fc59788b502ea224c21884fd137226dc0c9886716561c1c4e5841d042a084c4218039019a119c1e78295094202d411181d307062cb4137804f03ce0cc2084c2d315062ca4434833507be0bdc13f8b2f075209440448179092e280c1298be110fa042438389b9156a04bc3a98611113e228c3cb81ed052904261cc8b2f1086042415780470a5e227c553875284a70e6417b8017001e09fc597889313721c1c42182af056614bc15b8aa705f61d4c30d82f904de0b44596425187c20f7c434801704fe2cbc218849f10ce224c10a8213137226dc06682230e0e08744e589d3052a210c14387e7055e0acc3a982b904ba221c1298b49109a0942169c33315062cbc044817905a61d4c5598aa7156a0e6429789b90e0e0abc42143338862127c44984fd137226dc38389cb083a210c1e782af05660adc17d82f90666225c0994151965221a41d2833507be0bdc13f8b2f166e22d444989b702ea107445b80b5165e10c427e847d03262cac05987e710c60f741f08295094e054459c81d307062cb413785b6916f00e41e742fd86ba0ce2169c26f113e00f444682b085a3014c2ee403984fe2cbc59488b511260ea441a82f713721c1c1668017001e2cbc59588b7007a00e402780510bca2cb417c887d0ed20bf42ed82d3113e175416848b7912e04ca45ac87302ea04f21d2c33505ee25041d283ab166222b459489b9136e2ccc38389ed1656014419c806106b2179412a829491672cbc44687e70c691bfe597888d0dfd22c659681d516be075a434c869115f05c421880b9042921a659787df10d210c405e889f0ea522b64ea89b89157016c21748a982ea11da399c8f90e65229e2ae84e8914b0d645a348a1965e1f7c439861a90cb2cbc27481ab01162cb43bb888d0fce1bfc31a887d04251dc601c813a893f02245978873027b0964109412b81422cbc2dc85bb0a6a154c2a1855909a613442668865086204ac3f388a30ea504ae597829509e204f40958b31166e127c27c817914060e64450817b02d6252c3b848a1913e1d4c55383f30a5e23ec46987bb0e0e2282451c89f0e5a223459648a1956a26e244fc26f111a075a44eca0315812266023803903a9225e597826f0fce1d4a432c27f165e022444b8b2f0fbe21a419a8b2f10e61f7c43284f1166e219a44bc215042602e443e80cd09fa224c5988295025a180c20e8335165613cc0288b3291272cbc55a812f0ede199a441c76907091dc647c8771052a04b416683748fc32cdc13a870d0fc1219e5678b2f0fbe21a4439827f0ea6186c3338867165a1dbc501871b025e2b0243fc70713960e3a438c8f90d1521864308b2e90d32cbc0bf886116591c6e0c6871a90cf2cb41378b390baa21140eb8497007a045413b4865852a218c27e8b2a90c72cbc3a9861b04de2cb40f185b686eb14f430140a1965e2cc43e980a1013a) (ReplayFast.packedGroup 6 0x3820abc08111dd04b609688fb166104b647988f91661049e47984b480fb01f45978be111da234c1b38b3501c226e447c8b3081c3272c598407d965602a4064807d16560384125824316662cec2dc85bb166e153c0ab8b2f0ed22cb402d8b3b0a261dbc46980f9114e04b420e8126825b234c07c88b9118e13cc0968b4716620d5c4e588f90be1055e1b38b3481c32cbc3b4854f0432032459d85bb0b7201f45958b2d0ede2f840bc88d31666144c02d8157083a22e4099826506ce2cd407080cf073a0fc407c88a7025a0d0a0abc8d30c062cc2093c603166103e644e85ee81c32cdc140809f012e16fc194866f137217bc0d1878303920b7c2d1872b1671035e6b684631add03566b681eb1add01f62aa853111a614fc2ab8f8f019201f43018b3080fb01f407c841d0c3e373c6c88d81165e1da432c8d8d1b3a32b441983050f86362c6cc8db30bd2377417f883b0d6e1af4167830f0b9635240428edd00ea3d8c7978b3711a63a8c7788b331cee035c09f8b2b19ae27b44118ec907a216d41b382cb1b863acc59c8dd90a5a0ba41848e6f1d061b0c40e84851d5a1b2c76086b30db2035206bcb2f17c22ca438785371661032610c88d30a7e14c42a78175117e26e44de82f7166623f4106820702ca240c59d85bb165e21f4474855d0ed21dbc5968513114e05cc598845d08da13c43a783790192035c5a3815702c614da064cb33165a144c597887d083a033c05a88e311da23cc1378b2b0c56016c1df833710b603240708b47085a049c594865d07191c3e0a5870f165524161de8ec8920701ec042821911fa083446988bf137a107459989b90a6215544778b2f0ede22e40b948fd8aaa14c447b88d3117e26f420e8b331206025c03988fd1651240e47b89bd083a2ccc4dc821700ee23fc59849018102021c10b48ff91f623e445c48fd965e21e446888bb0fc622f459848f780fa020c10b48f590f223122a5cb2906522ef42a547cd8f6e1f3245ccb2f11e61d4c137888d1171035676e8fa11d920f4476a82cb1dd23d0406a48b7916e108245fcb31139622fa476c8ed165d23ce3f287e304e923be597808711dd23c6597808311df085c43e88c481f33304661808301f2085a3d0c021003e00643d0461f8c3e2cba3d0c2390f4123b644788e29067008400f8cef19da05640a58b29106e2caa403cb371e5e3cd47a686ef0d5a0a2440384170d5e20cc2e348eb91a626e44e788be91cf223c59542198a62155410c82150106084c47588e70b06234c597887d11da2cbc20e8b3311a21d3c47c8b3091db26e41b38b35113908662aa8531013e025c2df807f16520864442866f0c322cc2475c5550a6223ac03f88e9043123ae2aa853111d2084a31ecadb0c7923a6597887d11c9239e4698603166123962ed8beb0ccd238e597866b0bb61f943a747819daa1e0418b48e1880212cc59c48df9d160d6c74648db9d1a3a2c1ab8b3286b70d6c59943b5876a3b2246ccb2b0836016c09c48d7965e1da4446863491a724e446948d5833a234e1b38b3491a32cbc3f288ba918b2cbc2ed8beb0ccd22fe1b38b34917b22b4284c8fb0a1122ee597866b0c3609bc45cc88f165a2cac02d8132916f016c59648b5823e160413b4569967a158c5d385688f87173c6ad8d630f8522be32d87d7110122ae08f82769147084c03f8218913f36942fc8dad1b8520a630c8828909f2ca4661884e8eff1b046ee86c705fe121418786cb1cda1acc74186d91d321b7c75686ad1d820a2476a88071dd2105c77b86af062e171c309877e913b272c59847a186461e8211cc23704711d0659687b30e821a32449c93f128609d2440c9430d0618aa2eac5d50bb117d66dc8dbb0bea21345a4434d965e0fcc25a4301966e1624153834c8287050c0a2830106451f3e27a87ce8bd337242f48da51b5921de4e58935104213fc13a4869928227b4301481f96660cf45cb84f28e2b0b141b287168e032ca444085368d2b24d440f42c988920b222a9c7c70f4a09e229bcb2913aa186433644c7939e26e2256c259070b0e14597449f9ea63d5426084c688eb1c044de442d81a2034c13940a1895a132459c827714de02821cccee91eb63bdc7a583170707184c79c408b85961a5201cc49f00722cbc29a855716621f9c216838308ea0e640ba808a873305d459b4383966221a42ab85430aa614d45978039093e1f9c2ac83831662127c13f85350ab214dc49a8b35073209fc0978b2f0fce0b421ccc09d027a224a1c1cb3710ee180c20e827f165e0e0c45a8715013e2cd441082750c5602d434183d487072cbc333861b0e9e157459683830e3610c2045c17901162cbc3a98a8304de14bc1cc8aa5072e180c20e87f502e226e417b8b33111a2cb4199851304ee03b408b837490ef2cdc13f8b2f126a2cd444987158fa622d22ebc87714fe18f229bc8690aae14d401c849f04fe22745978603085a155c2a185530a6a00e424f87e70ab2227c4f68b2b0a6e2b3c5668715166604f4333861b0cd62cb413783830aba1c6c28985d68a6f2ccc301841d158214dc59c8af505960f6244fcb2f0fce2ccc301841d07aa0f6405a82cb0c562ce404f853715422b3c09e861b0705227613a88fb0fea26e229bc287165d10b62a185530a6a2cbc24f87e70ab22a8c558889d085a150c2a9849f113a14dc59b489d9666)))) (q (q (ReplayFast.packedGroup 6 0x17ae656890b0bd51716656890b0b890bc665682f08f1f32b4485878e862b32b44858314861b32b4186428f995a0a3a277c90b09dd170e4858cad0b851ade48586b68017242c0058d8f1b450a264948288882f24a420b495f8e263aaa4aec90b1b19256e4858d8a92b31c4c756448b84c6052424542d592161c4c6568e7705a9203e49486b1101d255e11e8da492a337146c885e092930cd459a4947959a027459a493d921632b46a48314927709145a3468f8d1e0ba2498c41d13da0f42497c1750979049609280c704ed22ae04280631155106620c84ae88d711ac237838e925b233c26e4463967a24d4231492992522ce47d08afd1f4524a67d085a71f45248e6d985e88dfb1bf4599472d84de19aa35cc72d0d720a5238ec579167a15dc38e8bff0c5d0936126824904ed242e6c08d830fd31fa459745939216196223fce8b0b263a3223dc47f16fa11ea490c2390bf51c567728714923f0e0c7a546a3967a10ec320cb3d0b3e10a22dbcb3714c21902107c6a30b9107be0f7820b0b6d07c60f8820f0b6d24766568b2b19b2051c186484f82ea05ba182ccad060a213a460cd9b1b5a2302243c59f090d24564e5829f1371244e1bf8e8290e324fc4384911928a109a208c59f06ce15fc1bb8bb30821243e4ea8b288fb71f6c3ee8274921b10ec32c490b8fd22cba182c305051e20dc66c44dd966a272c26e490990f2176a2f8c8fb0be1113e59c844f059605422a5c13f0296152a24bc3ef1342125a1c4c0b507111c2616585a50e11241e59788750c35240e1748dc31bb10d961b2827291ff0d9c17f471583463cd2314c3cf17460f4217fc3350fd60f54054827685d318a417442cf8c52195c6d982cf1b8e1b046ee86c705fe12141bf86cb1d0604b474c86df1d5a1c5436b45c98c52172247ec62905fd1afe31486be8fb318a416742d58c520b523c6caf50fb218da24bc78d04ed02ee59c82cb0d3e02ec24b48f7886223d619083768ba71d1c2e9436b86d624e459a47ed883a1fb447888aa8eff2cbc3b986a08a2f23ec28b42318c52367c32b8db1059e19543bf422f846208bc158462580ba189415848f187b201ec1e748ef825e09fc21f48ed9652277430c866e91c73a1440e4345967a24d41a248df967a250431b408d83f60dcc057808c91b717dc76446559b8e17a42fc8654918f2cac02d813a897b162410944bb897612f413b444188822cea307c6250c1d1f466b687d11add230611e8dc285f712f417d44f989f22cc245fc7d510c122e67a98f5514e2028244ece8b1d1a0a4439a48858d221a3402e8515066d21f613a88fb137d2116437887b16911ee63da87b9064d210e002827885f712ec17d423b967208ec28580bb094120fe28584a29033096442a47f9965e1f9c3b547a1812e1e8211dc7f9167108d611d8235168d2056599834116c20cf2400ce8b0a763a323ebcb330a321f0e02d83368c931d2c324479b95da20fc41746299bce09646f242ab8c520aac3cc8d6285570aac6bd47999ada35bc6ad8b871ab11c4e7518ea106d624e459a40a19ea602847aa47118e221c4c13c40cd8426033410a478386a62cca3b5cb2f111a1ddc25a476781da04541ca4761824a04741ca475d93961c1c4328119071d182e47d860a8ea72cf418f875c812710b4049404591ee240402280ce8e8b2ce42b2851905962eb424c47159d823d6c76a8f4b1dd208341c144c7853e131a004caf9001119c657e859b0ce11a2e460829f0d151c160d186a99dca3b9c2fb8ec90d51188e3d987370f31017e40c862280bb017c02e8b2a8c472cac3a288150c451b6e1b589351669189e31383368db3189c27946238aa2188a35ecb3111861d6a318c9350c611ae60ef81e706691ace6dc82491b7518c656686308cb32cf42bd85688caf1af435c8db91b7636c45c68da4836719b40d9866e8c632cf43168bed0c61088e28882228c271acc30943198632184a184c3190db10ba6174830885cb0b946bd4629855635f2309c6130db50c463098f3a861f0c3c3b383111ce5187e1878e6e86ff0c3c73643179df20c5a12cc259110a2ca2169c37f05a510be3cd8b3886670ccc2174111965205042168110887f1824139843f0e29162e59a85890b1517c63b588008b9706ac422437d81be036c1be83d88b1b2cf45668a031571024e00680928143132c050443d887a0d9415085ac83a30744596454f8fae195c33b862a8a931d84598453f8ea62cba171c09f05c50c1e2e783068a63273c4de448b9656029c09b448395e218c2231cad30c5d112657a862e877f1124225827286532cf42a28562852f151414b42bb911a1f9c2c642b3888e2ce210cc8cf1661083677b8316834f015c09c419f834e067c34842078fb2210a0b2c8cf0eb5055e595813716be04e2096c6b30db103862968b388193236c46f8b4680bf017c3148b2c80fb2cac09b8b61091501160398077042d010e2aa88d30a622cbc03e812d11e2059443e821700ee011403e85550a620384597816510fa21e40968b2911e2055c06487070bca152417580d3008501164dc89bd1666107447f8b3080871c1c01080191662010c4e58045166a0e3415d836d03d70abc15941c99dca068e3828ef50905059659785db17d6199a0b1c87911c904b6597809711ea2ca2070c07d16562cbc469888f096a04b44dc8367166a) (q (ReplayFast.packedGroup 6 0x27c45f0888f0cd621dc598444f8fd2223c29f40bb96720164029859b0596113c05d853d06421fb2516c8770ee927c63ba8877166123d607681170a7921de3f188210a2e24523e2c30713321f1447b484f83ee15ec427885b8b3e23d216cc93505b2111c21d8b3913e22cda16cca2d17c21db416c8b29139e2cc443b86190a3d1e3e59580b70f1d0b6649a8835165628b43b687690aba016c28980f9112e131429a8559166224d407c8b2b083621dc4b48337066602d403b80db10b60b6429485dd085928d659b81770a52031c23e4a33835607e40c6855094632ce42cd844e868703b408b8342945b28b441a8b31126a03e4595805b0a26272c3a1841b098a1ca419b8b2901b6023451247a98f522ce2510c0ed022e0ce23d4c18709561ea211bc237144128be0768117102928b641a88970fce199c25a8879111a2ca449a80f91656016c289841b011a25a40548039143b287419b42b7885a0ada515cb2b08361882514c55d098928962898841098a288e0d58272944305dc2944a1d81b609cc0d68332943707740f18276943318bc5ff862c942f21d43334a15967a280c2c349e59b8623f24d2c6c9102519ee147830519b222fc66145738ae6269222bc67b17ba115a385c37f13c9185659486150e1619b2500c3051401240648082768a2b145459d4a119652330c48e4a0f841e17e44ac4a0b967a10d42cd8376941325642f585f9041d2806183899893ff204c59b4219843218fa4fec89d050220024bbc8e312ed27ee44e852501911a662a9800312c90ad6057869885130a2415a49f9815204e233fc67f0c391f1e3e385b293ef187c74144c9899220024fac5450b5900264f780088e671ce4399827493e32b3414347bd965a1d340d0868d0f7a09e24ebce6b135e397a253c59f094d227e2bb8acd0ad10c4e59580d113ad0c0e181831288170d9c20547bf913e25f23dec7bd0f7e2d224f3c28f05cd279674189e39d32256a4f0c57f013a085a4efce5f135d276e04685ac93b3197445e47058d561c12143ca03050d275e057813892eb25744ba49a39b2236642da89a293a33b5c77449af8b9a257c73b86a486373d1c18d49599b22171410789570b9124ee12c81128d7f36e46dd824f12750bee7a982fb1ea9113e009800f089d024e009801501251a2e47c817d0d15132e0b384ca861f1afc18747d98fb20c3a360c6bf0d810c2e3ec86c085130a24185430385120c0a364c9590d9125764ac8ec292b7256476042e585ca2572155c2ab12b923f66ef88fc91ef35e44ad45a78b4e2bf459c4231801608c242fc8f716791fb64f687ec892f125c59745b18b622cd23bac85f165d12262448b3c8bc7178c597441188222cf2243c4871679183e3ba860e8c6318c459e43018042007418048bf935e2cba046c0d101191d2e45f8b2e870f0e1c59c45cb8b962cb239fc7e3140e1d2c39f4125810e0492460c8c112a1219e595885110ce2d1a4e4c7e50d0622341e242b79656050415b49c583f60244109471199de33b438881589387024409e492992523d5237fc6850dfd26fe2bd85628f1f0c8c16b408f814a023a2e4c78f0b9125be4b78f5293672bec44689b28917370c34742e989162caa14ec29d05d126d627785b486373d5c2e3831a93671d3440142a5854a0c5a4afce9712bd26be44784968bff09bc31a42ed87060bb220bc5f91b85053e677814f19d90c6e1fc831b051217fc18584170569232620d89948b6323244d084dc899705b426344c985062272259cf531eaa12cc26584c90b611c460028710935b16cc4b546218c422caa4d5c22b04ba1b9c2d449719e9620443778f351e6214b44b8485f911e217a4d4c3111e9508ce7a98f5514da08cc5a449a58b220dda4d1c951047a370a4cec5590a6a084a4cdcddd11f912ee7a984bb1ea9125e3ea88750cd50fd61fa8496933335dc4ad499586e626524c1c0a907ea0f42244c57f091119de74a895e8ca719dc3294157965616441e3885102ad207617384ee902f07e40fd827290273cc440e89591d823b2476a86d5025a3d0459c8813102e257c76e8edf0f5a260c4d388b8932b02bc1e7496f92de3d524c9c4ef1b35264627785e0931f3b7476f87ad092d26367358e7e892f269c24b498b9da2262674a895f1d790d4e74583531d19261e409895e930b2594002855292a3366c6d2889f1b5a25424c1cec91d8625d24c0ced1039125f66ec82e88c9713bc6cd8dac811f023c3254979858a0f3a4bbc9591d861b244baced50daa1c0c096820d0dbe0e0c7a589719eb6171c407477b8dbe0e0c3bd86d692df1324265827692db02a40ab486784ca0b5a2d6c5ad04e5188605988668c17188430548a9966e15ec45445e3912a178c5f385da92d70b5472f46a78d4a1a9a4b4c8671655168e59787e711ad15460ba843088f711ec59b43258aa20c920dfcb3704f21cac0df85a292cf1eb413b88cd9dba0fbc76f48139cee39ac73f881284a33b7476f87ad04a214aa2dbcb37119a16da4b2cdb9049a36ea4b1c28104f125863a584ce925329a45368b488b5b0c842d646af8d5e105a485c9cf12561c4e4f689be84631c4c4948230859f1c4c49482ce900f24a440348119252204240bc9290e26205a411c90b195a208a176c92905d91b5e49486d68d4f1c4c353429d995a242c14e46c98e261b22242c7130909) (ReplayFast.packedGroup 6 0x10860ab8b3d0fce1dd21e3c87910d50ede59e87e7089107860f082768383070459b41dd83ba2d1a1d4c1a313163b920e0c7370c6607043ce439d966223ec2e84379968e08d412a821686af0304108434b8bfe04c217ec8190c6903de07b885485b309bc0dbc1b7066508c64398666839f099c1a541cb93da180a0abc15710f2072c17b89cf1372132c499874f09f62fac2ed41cb82ae21e41188b2b08361b6421d805b055e144c59889dd0c320cdc06d81cb10f22cac20d805b055e144c0468a23149616bc0e788f30cd6186c1378a40839706cc28f82d90aba072c39442d99662186443c8a4b0b5e190c3a7881f085614ea0e5cbeb0bb506de054896882af08c4595841b0db215ec21d8cd9051e173c155800b00b60b647c782af0a262ca46618a45011a373c6d2835b1b3e195c6d8865513360c3c0ab835705ee037451b860914462cc472f865904fe28cc2a8817513960dfc2dd85b902fe26e44dd815d1ec624e44958933126e0b941bb85730e9e2a0c73b8a211d061b0c0db80a9078e0bf413b41b796563bc45b98cd9051e051c1ad8da51b9e25a42108265039606dc25a85db0192356c6b687d5027a3a6449e8d91013a352436489510b923acc4be881286af08c45958b2902ae2dcc046841b0db210ec02d82af0a262cc44e5833701b6288c2168a4b04fe0b944dc89bd0a2e14fc137888d143a10820abc23116562ca46e7808d1986106c36c857b0876016c16c82af0a26055c17b80dd146e18245118a330aa205d40bf8f6314422cc44e5815d03263d0466c828f0b9e2cac0a3835b148a36941558d9f1b6219544cd8e5f06fe3bc40058657061e016c7c7832311b2231c054826f039606dc13b889d1ab635b4001835d00f21b1449e82eb12a218fc6a4897d150617ac7348f31141e238c74289af0d920d5c05a85a705de200c41689750a52212c470435788520ddc75983bd1025055e16c823116561b645948a490b7216ec289805b08360d0c046857b08760cdc06d81570a260abc595805b08362cc44e5833701b62ca42dc85bb068615ec21d87e90a82205c0d6804d006a0bac525863f0c86149c40f845b06ae091c1bc83a9026209bc29f41579446217c293845b09e2055c1bb839d076e23640a08a4d10a1217e28986d908762cc41188b2b011a016c20d82d91492272c19b80db144615ec2748513055e2cac02d841b066e16e42dd83430876134c27c84f108da18fc0ab82eb06ee00d41db832110be23640bf8322949b091c1bc4a23835a288a525c4f909d12926046841b0876016c2898a2501b60cda0aec15d16611e8e0c987a30561092e439813c848f092c1238276948f1cc43c946d9966e08c459582af148e0bdc5988a8313961b64594808d0c1209fc17289b886b735243e243579656016c1ad835710cd291e1188b2b08362cdc02d82af0a262cc454189cb066e0b2c59c8a4716520e6c0e786190cca197440f86430e721e2429d4a478a2608c4595805b08360cdc1658b39011a2cc44e58a8316560abc39f82e51372145c29f826f111a2902522cb2b00b6099c5154a4192d228760548285943a06ac1994145828a0a124bbcf630b8d23064168beb105d08c61188b29098f21e444785db0a7e1dbc3b688f302e6131a3f6c39b16611e2659b873714c6191a36cc2f70eb517d659885090eb509361268528889f03b408b833c808b025c0224233859a0cda118c2af0fda08c4223843b16721892118c7ed12720b64157823108c229042cd8b3716721cfc5224231948e39dc4f789e90fda26c41188933126e1d3c4958ec917ea24e41378ef105b23e3c15785bb0b72176c6e7853f089e23a443c887310f621bc3f188f31986364413d83050d6e173c1558d9d0cae29242bd86d9109e282c1bb84d11b4a2ce47a085911662397c1728f631b6217c43a4830b150629f411987891ab61b8c37c8f31146a17d46a48d6f05ce33bc66b89fb1b8e1f1427789590bd61b1c4cd88c10d1e0dfc7348976949308c43f6826f0a7e1f8c1578b37148925de4eb8976948f08c4137819d0a7e145c5984a4596622a0c1724a439672166c3fe47ed84622cc41378a3884630abc3f68231088e10ec59c86248de31d2402e881e8c4b2cdc5988a830e7e0b965988bf5126e0a7c28485d084631fb45fa893305b20abc52182f71662291c72f8b31146e0bd417b893712661d3c4958ec917ea24e47788f8f0a2615ec427865914160ddc6d285bb0b72138459c8f410b4e16446e7877511d2223c51e8f630faa23cc2ed89e913de39dc3a486110be221e443d886f00ba1bc4312863f1ab6330c05b8193150629f41198789060a27ec4168f310bce21146a48d6f0f8a213417285fb148a08c2523cb37150618fc308888f11e614fa521c2af0fda290c05d4a45813a3aca05dcb31126e24cc3a78a45166e2cc45418bf50a2610744d8863f0c22245439f80ba948b067447d88f30ee902ee59c80bb05bd290e16c87ed127224cc5fa89370e9e1b645988a3d926e24cc3a7819d0a2e1dd236cc2af0a2610744d888f50c9b29043ba88f31662193454185d08c9b2cc42bd85bb0b72113c3ba88e906ee1f5447985910c221d2431f864d0db213e41ab835b06ba28d451e8b469483113c32c4a3d8a4a09da51dc1f70b3e0dda20cc597083128e643b853e946f07e40fd860893e321cc3ed86668fdb))) (q (ReplayFast.packedGroup 6 0x184410c88a8879b397c6e78d910d6e239443c8cc3060a173c1558d9d0cae0c2c6d88b310d2a3e3c0ce89cb1de22cac66b877513d227bc4798e770c2217c41e68d5b0dc633bc1ad893d0caa268c2f0899b12fa0dfc7348e8311c639fc36186c905220864798847b12ea3d545348a6d10890b965988b37119e2a0c39f82e48a83028c17982f516620bdc34a8b3d102e03e449b89330e9e24ac0ce841d1272144c59c8a310b360b2c3048377132a15ec5958b370eea233c54187e305c908665988a8304310b7e2ce837684670a7c13f89da83a7151c16084a08147028c59e81d304662cc20e9c1d301462cf42cc8b2b112e016c5154233965221e449a803b0a81074e59880a3167a1f9c2cc8b2b112e016c49a85131042106c19b81d30b322cac02d841b05bd074e59c858707d6284c13e854112d202d40e980a9058a08ca2e4c41b05bd166605188351679152632e88ec81e708dc02240eb81d603cc0bb82108a8b1afc1a782448147028c59841b7927224d451d40a5887624d442740a381462ca443c88e50ede1db414f8540814706dc3ea8b31036e1fa4051857b014a2cac20d843b0a2e144c2a28a4b13961f943f1805b02ae26e4499829f0e9e09ec30888e913b615242a8817509e605fc45184c68b1b05d4294456381ea114a263c35d0e6902960528939036e21dc59840a5836e1f5459880a3036e029473b841d0a9a3bc428985450876292c4e58d910d6e15ec3f487e710ee145c3f187e51f1e131c1bb85631476282c499829f1b9e330c2cb85b91b4a1d3c37886110be21d241828d5b0df21b8c31385cf19ae33bc15f82ab06b624f41228d9d1b32268c2f086bb1b6217a447e897d041e0c3c30f8e6b1d06238c36186c905ca08644a98eb31ec6204a2a2cb31035606b4190855d11ca06ac0d680a30876055c2a281b710ee028c0db8873014a39dc20e858d1ec616e42dd82590fd2055c21d81ab035a15342d6857b099605dc4ed8cd71de2352415682ab1b22367443c8cc3060a1f146cc8db30bd2002c32b8dcf13360c3c4e5855d0a2624d449989b11f1e28ec50585731b4a27ec47986c70de21d2437186271cbe33bc15f837f104619341228e831346178446789531d3225f41078eb313491636051857b036e1fa421d88350ac515164ed8b2a814b272c51e89bc80fb2cac1918277014a01f2047c08f04e503c607886fc89230cac324408f902e10b4047424982ee092410842099656016c2ff82d681e303c419b41b7836e1dbc3b68b31053e15040db855d0ed21244595805b083608222a0cb2913b20e6a248c88f0a7d06de3338879165212443ba81b68a6321e4333451f84de1e8a0dbcb2b00b6106c0db44918cce06ac0d687751656028c21d815710f2276c594445381a600d21e3c0970ded0f065418b30864b223c3f383c68637121436542d99e8212447a1426d8fd2199a104c2d90a7d071e40b8752838309b425741bf87063b947a581a31eb63cd418d4173911e1662051c1731656106c59880a31652277459b8a83119e186402d82df1672190c37e8925123621e428f81bf16622ca44ee88790c32147c59b8a83119e0e741cd87390cca255419241bf917a0e6c3b68731140e19940df879c82e7028c59481731662277422288790c32147c45e85310eda1b9c2ed417396522cc44ee88790c32147c59b8a83119e071c1e0874f038205cc10486330e6217d2051cb370a26028c2298b2b00b6106c50a8b3905960cda229c0a3167a20d2119ca23066502ee11c83550469028e59b8b311506028c4e588cf073a144c1198bb3166202ec4478a3884672cac02d841b011a114c11982c50596288c59c873f05ca1ccc3f281b78a7e09bc44681b688a7016c20d8336848b36e46dd824f12ca09141aa88a481472cdc0518b3716622a0c4e588cf073a144c2c6805b0b921104223845308aa2ce421684490f12106c0468541046615145118035103e0bac321853b0e7e145c329873281472cf449a80a3088218c2051cb31166e2a0c4e588cf073a028c59c8513145228b4595841b00b60b7a2e4c58d00b6144c20d808d066e0b14512458d9662272c595858d088e2ce422489b91662145c447853e8b1b2cc42898a29145a02ee59b8b31119e02ea2a6c92b0395028e59e8b37119e15342c680a3140628fc34583f28b6f1cc428445998fca14fa2a5c74f148d150621d8b3708aa114c0b2821916520bac046842d0a8a288c01a44cb90f2270c5944449966e2cc44678624852319dc4eb835305222594107442b84ce1812211c599084612ba212c817137d059659889dd02ca2cc21e0c955129e0f02210c8f30dfd0c9659b872b0c8a16dc2124173965221e4192415782ae2cf40b982f716621a5207ec10101f905ce0ab8b3d084224d42158b2b148a016c20d80b304ce2ca409989cf13721f9c4e7887900b61ca4333861b02e60ccc3a7865d0a95011611c804504ed10ae0ab8b3d106903f607e82108843055c59e85130fce10845f0876f0ed21db4424844907d609f45988603083a20d4595805b112e0a142658969026610ac59444498a2610845f0815716720b2c2248b3d09f91126595805b08360cda215c70f0a6d10860ab8b3d0fce1084595805b083610ac44b84cb12d2112459444cb8836016c28980b5015e02a40e98284889321e4333442b9656106c02d82df1671) (q (ReplayFast.packedGroup 6 0x29459787df0ab214d405f825d1652092c03b8b37059a2cb459882310aae16e42dd8bb30cce170406c8113054e0a8403d82a1054e08c4301841d165a2cbc3ef85c1112e0d1c2ab853509a21334053815f10c9029e301841d165e1f7c29f8b2d0b82225c1a384ff0e9e2ccc1be827d00b602d43c782850562147c2ff842d014e1c6c0ad8ac080f701ec4dc82f71666144c453407b8462180c20e8b2d112e0d1c2ab853510ca2ccc1be851300b601ec3c780390859057e5968b3306fa016c03d833282b71fec41741138c06107459b847708f20e5c26884f102b621440898b3300e6016c32640d981462cca052cb2f0ab214d405f825d1652092c03b82cd16622674052855d11d1029659b8bb30b7616e429a85571652156429480cd165e092c052815f054e08c4301841d112e036427882150e0e101423a82470f9d085614a839281b328d406c870708ea199459940d9966e2ecc2dd85b90a6a155c59485590a520334597824b014a057c1508b2d112e0e4c2c0822301b200e40278111008e0cc20afcb3708ee11e41c784f102be10145a34207966e134c17e8a2281b32cdc092847908fa0a9c26984cd04ee030c32e4077966209745948231165e036409f85c300ee1f9c08940d9965e0b5c2ae8b31059a2cb405f82310aae14d42a185590b7216ec1038b2f05ae157459882cd165a08c42ab85350b7216ec10a8327112e2b3c1438b3905fe036426a42158a6a155c1188b3105ae15741668b2d017e15642dc85bb019a225c17f805b1665081e10a8acf064e081c1438b390a1a1fac44b84d5016e1ae413b886508e9044e0898602868f180c37d853e864f016c59942ff8c06107417f82f706650bfe59689b910ca088c35c833085af2cbc3f38666859b097459480bf0a6a15643a5813d0b45097659787e7165e183443c80bf046214d42ac861b08262cb4137825d166222f4301841d0df60df405a875f0b0509765978879082609bc298855d0c3608c410b89d51661085e59689bd1372107459982f7074904a6306865b1179044e0ab8b3281bb06cc3e640bf965e0f040898b2f07821da441a832704ba03742ab85350a8616b405f809d165e0f8c054808707220f6c59882af059a1f9c438834c817f00e421680be82272ca415d40bf8ab2150c29a809d017e16b40498557042e147408983df0bca0e4409480ed022e07a210bc5ad0ab2024c04e85570a6a150c2dc85bb1766215c01c8273042e0b5c0a08b2f016a02cc0958b390e96168c446825910aa0c8c17f814305860d1a16bc5e50a5d085e597876905ae00943f385a30a6224ea089c323007209dc1398037022609642d140bf965e1da405f88b304b221cc10b45e587be0e4407683da8b5b106c599452f864602fc3a585a304b227821eacb2f0c1a14c43f885f2817b02b405e81d0878320d419380dd04622cbc59887e7112e2cb4599841b0a26016c2ee837d015202bc511860906650df6599805b165e25a40998b2910f2275439485370bde052c3264327965620d212ecb2f0fce14fc5978b330146223459640dd8462150c5d983c1154e16b429f8b33055e0a845988b371506191c5618ac901ba036c59783d5064e1da43018b2d04ba144c1be8b2d00b618ca1becb2b111614ba193c2a1166e2b0c5648b2f0a622ca44a3866716620a8459b8a83055e09644378603083a0974193884506fa271c4f482211656179432145ad9766005400b8b33002216b2297c9e916910d3659782f9111a0d321e0cbb307822ccc00b8011002a16b2118cb2f156a08c4446853e87830abc150852f07822cda17ec2a108ed08c65978ab5129625343a78531165224d459a8b2d013a25042ab85350a8615645998513106a2cac02d841b0126021c01c8609022a0cdc162842d0462288c139878f009a09bc17e82768d172cac216827300aa04ea332cb2f04ee020c03b87e711750e0603283808cbb02e44584115945e0e5c08f8115102908d61a782348c9b186c335826f06650d1e42983468c930bdc2744645965604fc4fc4093815e024a31ecb3308361f0a31acb2f10da221c33545e585d61792212c425165d18ce20d8336884b1d4435043d594ba29cc59c850b09410b7e5408424814b24d44e587430c362ccc0528b2c857b0b7c59e41b7926a06dc59e41578cd6186c45b408582ae245c15e4075810a01d41ea46279b3236cc32a4087803e0064054833507a901ce039807b072101fe043807f0721170e1f180a9027e033a20bc2cb11e10a7618285cf1ac626646cd85c3082e0a72312c5c7101d181630c8a830f3917fe3ee862a8bd72cac09f896c8bd324a47a945d1965633640a382f086bf14341af41e996660ce45d0833e83c335b46b78601165a07a40f04131816a1bd40984599967a1f9c42c4587815a02f44584541967a2bc446f44ef866a0e5a224ccc316522cac66c814712b110964e6863c879b1fa446b429d860a173c6b1899905ce13bc4d18d910b8a0a744ab868e85cb1fa429f42338d661c42051c0a31662272c17b89b9126e24cc3a780a510e6239210cc59b0596232430441578f16246415e40a581462cc417b80f90d2a2cf4052843b088e112459c40a581460bcc17a8b3105ee1a5459e881701f224dc499874f12563b2449c89cb02ae150417280a5084a15ec6d284d1141623947b18f4110f22ca41e6823313b6) (ReplayFast.packedGroup 6 0x1d7e17983368eaf2cb46ac86010e651d46313899a81bb03743ca45679256251459a857f0a37159c5d9837681e303c42f044198a3610621a6c34d05f91d2659c82c109520bfa3a1c9410db61c22361c6c31cee3a0a39bc59b11fd191e02d8513066d0a6659a82990e691486139832112f10b9e59d85130c8d074e20d80b3058a074a09dc30505cd03ee07d813a85871fa433541438646050c16185208e6b008c00e84ef16691cce6b189988cff2cac33f82748e632cd414a83968e371fdc402862a8e27220c597442f911a1d5a0ebc03d085e075a29cc09f0a711bfe59c851914611bf66d88dc68df7053c4c2463d8c522cd2192c74f064907c63e8863c83df2ce446e81f103de0b6a0dec88f0d0a06f237bc05106711bd6596805b165a063428c82b08c7709d4284863a8c0b1cdc30246f1966639dc44e86c68dcf26ec5fc89b88d3f275434f46dd8e9e2a0c39d88288db321cc3e9892e8daf242c4ea8b3512221c4a25bc1e3168d12c632d866e87ff1db4163432b86560ffa0afc2c502bd04262bd8108831f05d40c74143828612c425b88508dab091c36a82470482141a36ac507048609da362c729165d1afe59a85790ea916ae4a5894d165e1d3c11d4541807216aa281c5411671073e59681ad00aa073a252cb390a06129417f469f8a1226ea34ac175002e205c2bd88a28d1f2ce428584470d3d049e44681268ccb3d0424a8f428cbb06341c345e582ce14242f2464d85ee1794598446788ce2cca323cb3b0c12131231ec69712c6078222bc457167113de27b800305f918ee44980be8a23013c09d45078a0e14445a346399666106c16587d68c672cf42bc84350579085675e8ed70daa04b436f82150dad0ffe57883ff17d218da311c1a30bff12e477245e58ede1d222baccc301d233021edc2cb08360f6a03acb2b0b3e02cc1338575026601d413b45c98e9e1e4a2e1c88d09bd16b659d82f5108116ae59d850d088e13aa21bc4370aa10a76598829d0c9d160e0978b3c8ae72ce416586b483fb07f40ff860881e30c1407843d3803e006436d893512920f4a2acc61b0cce19ac596826f00b6157415845578a162cea2a1c9bf167914f630c88790db9062e2bd818b167914ce01c85328a6b0aac6a482ac8923213c59e431582d2124203bc31500ed14c60518b3a85230a44599452f944a2cea293c85b1679026e04d8b34839f073c59640bf940a02fa052c873014914762e48b32885710ac596417382e62cba26cc531165d135651d8b3c893b15cc59e4483942e2cba228c4511465002644d80088817102c59e447d925a2cd223cc5151525026604c85c2826309bc098447591ca2cba17ec2fd1db90ffe2418b3c8783007400c81e0876f008c00f81e0874b25343af42ed966e3cc4176403f868200fc19b425390f2094a1becb3d167628643168b39088213621a6c28309ed0d1e43c8384867f286459e4327965e1d3c4f842ff967212845c1849c85fb3b7c3d683fe85af1f7c5678638859b014c19842c78e5e20a214ecbbf0c750a5e1508478807b075c01e82b08137026c1f18392850b1074301425d90f21da42d542538ed2188a11dcb2f0fbe0b444f84231967a25041db8bfd1071088e14b8272842f3b5c36a812d0dbe1ab414486af0b8e08567ad8f4b0706083425c8ee8840f15dc2bf863883a7005c00883210b3e0f3a0afcb33083a14f45b1833e82b710744dd41298eee2cba078cd59165a3524300881c81b3288c2298272817b02f410880c30172074205fc8c304a5029e50487c7041d00e601c8b2b1069024e5018b3680732cbc3f38038810f2ce40e98276807300e429f407b96720b2c11d4039965e00e44468b2c80ef0a744be4039965e00e459a80a31665012e41d81e080732cc4118803904fa012c01c85590125012e594860d0be500e611885570a6a150c2ac804b007201dc3018897083a021c4348b3300b602a44b4404b80962cbc3f3888d0a7d01de0d5827f165e2ca41cd88790be62754456861907aa04a430188970cda1fc417b8769083a1bac599815f0a26016c2ee404b965e036405f82310aae14d42ac8b2f1766012c03b8ab3068e01ec1038b3701e214d42ab8231017e012c03b8ab3040e2cdc1a3821516661824289805b022a225c1be8333042e029a078cb29073622b43948129112e0bdc0788b3302b6144c2368526842f0a840394215966e06b421f8b32840f0d1c5018b39112e1434103821509c2288c59982c70c7908562868b330c1218f408a82c7014d081e44b8347165e2ca44ea8729042e02a41be407b813e02741cd404b965e044c02581790e76267403d855d11d101ee025853502f21cec2ac8897017e08c403d834701e1044e04f809d073503c6599860902bd012e0bc80bf046214d42ac8bb30096081c55980f10022044a078c27300aa0d1c0bc8b2f1666182428980f1042a2ca41cd8129112e057a10ac0a7112d048e0518b32817f106c599407b8fce2cba025c07b02f214d45978bb3040e2ccc30481130fce08c45988347166e02fc2ab8535112e2ccc59780a302b60a9c10a8b330a26016c05b80a904ee0ccc091804a842b106c1be415f9666016c199858306f9056e59983910836057a089cb33087e2cda05fcb31165e027c04e839a814f10b413980550f1d029612c87d3042501ee03b8b2b106901de12e8b29013a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9459e4129835e04a4596419189be2cba0c4c59b082d05264008b30826f227459940df81021b0a067c9e7132102c60f8899081571f4c040ce771cfd01be0c484a280db266c489402d967210cc28585730b4a01b459e802d05ee0bd430481fd16620c840588429166a272c0408b2b0e1100b65988b39005a106c595841d00da01bc5f989bd0db60af2040c65f033900b659c82cb08660bfc01685470a1600fa037cb390b4a06445968b2f0ed201b459e819d0d42235459a87e90c6501b659c82cb08660bfc01685470a1615cc0368b2b083600fc59582f705e62cc43a188ad056e2ca2036cb2f167216940c88b2d112a1da43f3869c805b2ce42d28191165a142c2b782cb003202ac0168b2f112a01b41e987690d3a1a4c2f187e904b2248404085bf126226f2036c02d167216940c88b2d08662cf4597876900da178c02182bc80db16941c5402d967200b459882f7165601bc0168b3116720bdc595806d166a272c384406f921e1c22016cb2b083602ac00c8b390b4a064459682cb08660bfc3fe850b0ade00b42578b2f0b761da459e836b00de116422e8b3111420f545948239045214a2037cb390a1610cc2748b2b005a169425785bb167a06443fc8b2c805b2ce42d28191165a142c1658433065e1294016806f07d20fc43e784ed09d216e459e87f880df2ce42d28191165a2cbc3b4806f165221e4462406f8f422caa036cb2b027e106c0558b390a1610cc2b985a50ffa10f404c842d043e04da016cb2b0156052411f80cf1656106c17481490156098c099802d167216940c88b2d059610cc17f850b0ae60f8c03686db064201bc59e827301be0b2459a82810866116422f8b3106822b4c2d882dd165d0d0622e84590032160428887e904b2186a164c7f909d101b61f18b350836006459c82cb08660bfc28585730b4a126c3cc845908ba116c59882c9085a09cc1a0866900da22d23cccb390b4a064459684e90ff20af2067c0cf013e2cc404b839b165d1dce418851f1181174e3b985d28ecf2cf40fb851a8a23151c09280810421050659581410a211d863f4826f09690c16182899911ee1e6409d44998ec21d9c24c485f8faa218242ec20f03c2264242dc9b512061e0442cc23d101d215e6a4828e900f0c444b8880690a735242e7484f9656099c42e42ff9672142c17f484b9666182431c4219843218e2244cb3d0b36122444682e490932cb435c88b088fb15dc23e44df90f2137a420c509086120e62cd82cb1191206640c8b2e8c7b2cc407c82850c791ed61b3859b102e1ed2417c2af073920a659e859b0911167618f859c90470b2c20d855e8bb31564473866a86b321cc29f84750aba176205dc0bb06b208e211ac99b0f1502ee11a80ba8e1326e437386db0e11157e59986090abe09ca2cec59d03ee1ed240ec13b132112be20f84ae90331d3c0b142e180b60b82409c8cf1396193a407cda513211fde20e86028fe32cbc3f384b48fd736b44f2419183222ce23eec935167a15ec0db428f851e266447b879913cd1f6639787568faf35243008a008e8b352418346b78d6e1d120bfc17f16551f4e74d895a8d933a6c4ae46c39d361b2230fc61f0d851f1e30f8e8486ff0dfc36147c386fe3a123cacdc511f91e066e2897c8ea336c46e445358a6a3672005c53500150aae1558d9c8db30aac6cf45e18556002a2dac8230b69173e41185e0860f208c6cd4305860a0c1a2b3c3050b9d0a3e147830686570cac59e44378ace2cf2093c127165d004e009843682e306ac0b8436b92820daa34ac7c3165915062a08b3a8bcb096436c42d785ae2cf20c7c1f3031d175e56e85d68a37243459e44cb82d217921e9c94107a50dce43984ca83ff2cf42cf81ff06e6146a33dc51b1679195600786948c8f224c0e540bf91f224fc05f435b9b9e14d46d286470cf61f641ad86548e8b195c3a887d88cab19544cd472f851e173a0c8c1910e890c566d285f90df905b63ea816d0eda1cbc18a474990e61f5421746559b3e36c432a46a98a6a36440058d9d0cad191e6d2800b0d76195c2fc8d911b3915be59c84330e910cee59d856f067517162e28a0e85db3cc4366812d0f020bb2218c9d50dcd08de0fb823681ef191c59940079112001a077c32301de03da1efc0c70a5106d61ef8b34836306c40da883087bf0f7c328433b8a0e1f3c27542978d561aa20bfcb33083609cc30480570c8a0cec09c4135852e2cda024cb2b04ee0c8c024813482e305c40bf845508610d264f689c085bb1f343b4887305ba09e430b83490f2a05e427c847689df2cd41b384ee8bff3ad459a86ab0bfd1dc659486190365139e2ae84e6897b027425e404180821dc236dc8d30db62cf215ecb3d0af610d40fb82bc8f6b15fc3acc51b0072111c2b646a592be39dc3524675813a2152138c20f04d30f043e8898484c32cec2e0875884bf028c596400784e209a4130825f0f6a211400343e5919619d44d083e516691f162cd83ce8cc72ca4331839a8f87016c2034163965e058a159c1930e9a0acc521449b96720624255849a8f472ce41df87fc82bf057c599416b82d6059c54186110b911e7676e899f1dbd1e4e06b80768f171b0c72f837e895f09ac257478986a208d231fc2af0c7d183e47d860e86d70dac49a83d707c62cd21f9cb2f07e610923afcb33058a1d7a3bbc879165d) (q (ReplayFast.packedGroup 6 0x12c466180d7100a2754115853c81172cec59e808b06ce048c59a408b81162cec59e80e9088e166c230408b96762cf40458367166a028c599408b96662cf459d885f01f60c9c59a80e9165616e42dd859b059620e4045805b0836143431c875f0abe13840c68848864f2cec0518b32835f0e0c79a8f63102103a65998b3d167603a40518033166903ee3ea84a481d303a43ea888f0a7d02c6058820e81d3373c72f85f91b4a352415685e10d760c2c66c828f0db20c544cd837f0faa3d0459c8ec91de2107c26f8b351d6a12e424286cb01d22cdc797852d025a1b7c7788f8f1b9e3b2473b89131ec618947ad8f4b070608347748ed513c60f540cc819b064e1efa074ce5f1a92137c6e785f91b4a0ab42f086bb0616336414786d9062a266c1bf8eb5090a3b2459a84b90d962cf43ea8b3b083e3bc459588731f1e01d45998e770a2610f402d841b12263d8c1a987bf01d206ac0d78a23085a03ea1a9cb3506ce15e40da8b2b028e33644c9838907820edc0f086bf0aea17aa074cb3506ce12e475a885f1ab62cac0a38cd91e822ce46e78ec91cd20f5473f8ed51dd2083418c880703461f0433b83530936330c24b826f016e03a226fcb3b01462cca252c88f0a7d107e66c8a1113ce12920e0c41f038112c614783071326330c4f384a5920e356a1cccb3509723ad472f8f4116723b240c287bf07821f4405584b30731061659a84b91d923ad472f85670bc20c1436c865706160c544cd837f090a1b2c0968da519b23d0459c813b13261efc73480ab1daa3ba410684b1100e20cc0d18a09094901d603a87df165221d41688b3113aa13fc0c240759652137c59e8075082e2cea26fc8bf165501d603a8b32859f3b2477882ce80eb1d2c03a8b3d0fbe16ac1688b3d0fbe2ca41f5865b0fd90f5e3df80aa80eb01d459b8b2916620e6c541865b07ad01d63ea8b3b0876028c59a8513165221d42e08163117e18d42ec849705a21db4595819304de2244598805b08360e6c33189d50e02186432d81850d3e140411584f9151229f42758b49135601d42be879a88f71a5c3e8847a897f27a44e389ba81033b243818ed501021b2225bccef0e3e33b2258ccd916563694764820d100e0e0c0d18f4b0f821bbc4ef862514123d6c0a7896e87eb3b7476f849b03020fd2257c88f0cfd129e59c84390cb912964ef87c0893f36ec4238db88337008c0108136830306040c18148833306640cd81488937006400d813686fb2cf456787df06f9037e59e8af301bd12362d5860288ff204c598447b908607820a6cef110d2053222dc73f050d11664e985d6885308347c7877a882f2ccc59c88390dfe212a208c99305e221846ad43ff876e1c421f8c22f12d10fa63ea867d107a1dca1f1c92b06910d4e33b86a508fe0d4c0f88a08819f352434b80ce87c304bc4dc414d9f1e05321eec6a51d790f5e4ea86dd07fe230c2fa43899a920c1a143c12f159e0a1a1abc6770d9101f6216807c869b1db442040878f52021a1a5c9f707a902ae73480aa868f123424982b0864f07c44c942159dba3b7c1a6840307f612da0ecc993136903a607486be82672cac054870f026502ae3e380aa830b18642588326829b2cd475a821480eb213c2dd85b916560d9c25383e107ba1ae419881d90a0e06140a6807485af2b3c2d58286854f196c1c489690cdd03ee057834a81d303a407d4217967a166c223856a81bf2cf450182d681072cf416b862f129a1c32019c1f7082100c62858b3a805f2cb43db85ec80532cc410b8b2f07c6037c59a811306ae0d9c59b857b087606b45968031005e00a40198129112a0e14350890905ca096459489e110aa1bcc0da808304ee1fc42c9806307d1085e5958dcf035a2cb46a482ad0eae1b641eb899b1ab2002c32b830f02520d1c1c5861f01be3ad424283e3166a0d5c1b38b370af600c4014816316520dac0da8e6b13be397c3e38ebd0b9a1f4c3b58b2f111a04a43f88f8f16522cdc2bd843b1e621fa42c988290b7616e42698ef11e8228d47b18323054e085c0868255080a127a1f4c4db103d037e09481ad165a3564597827b01be058c1b5817f0d41037e0d68b2d02522cbc13d80df02fe1a8206fc1ad165a037c3f4876a82ff145c3f1891481bf3bc459783f110f22ca4014803107c62cac12c8dcf035a2cb46a482ad0eae1b641eb899b1ab2002c32b830f02520d1c1c5861f1cd61f1c06f8b3706ae15ec21d8033111a1fc47c7851b0b7616e426984db146a3d8c1538eb302fd0a9e59483670de61274153417f96560044007800d05d20fa40bf43f1825211d2153cb370646214415384bf08f50fa62b083cb13fd0f8e0d6874b165903ce2bd80f2868f2cbc09d89e719860d1c66c43d78c4e1d2c6c843d590361f4a1c5c60113260e2a1e9c7e90a7d0e6636f8ed5073218921c5c6011b9e1d2c1c5423d847a240a1c5cd9110b5098e13181a286d718046e78d490e9611221abcb2f167a1f9c1ab4365888210cc2814357835a04a45978b2d111a12d21a0c5f71d923b4217fc09d0f21012659580d300910ba6599850b10450b7617b841d136d0b2617b870713710af673487c2856f0f445d383d6852f0d9c21d85330851050e0a18b3882df003c38c816e850339ac2e64263852e17fa11fc36906c908a659d88a71766139a0fec2f71375031e0638356833b) (ReplayFast.packedGroup 6 0x199a03ec021003e0064595807d05cd0c1e18387cb0b8e0a1c19d828886cb1cbc36c89230faa104210ac2870511050e59e8b3506ce050a0eec215000607720a1cb3d010a2cdc59d8b3316722cd41b28b39165618e417a814286cb2cf459a8579042d0d6617985fc828716e42dd8b2b00b62ce4286843b0b361bfc20d843f0f92050c18943559b9e1efa1a9ced1030226221a7cd49051d0d363658785025a10a2181c2a91eb60c0c2e38286864f1e14193433b87f20cc6376831708023d02197cf35060d077676e8edf05fa100c1fd81dc864f1b7c10682d7123e0a247ad85c705910c4618886e0862f0e0c370430787063d32180ced71dd50bfe76a86ce85f73b5477542ed8bc21aea170c5e10cad002e005865685af3e3435642cf9f1a1ac2164cf8d0d5d0aa67c786ac854f3e3c35842879f1e1aba10ec9b7043a26e211dc09f0c5508ae2ec8b2e838f071c59e41e38c122cea0ebc5c3165d06be21d836483470bfc59a40bb8f1202ea0c7c909165d06164a084368027003c009403380662cf20b8c1f902e105be0b085b482db10e40c74161860a0c1a043cb390a32021a0a2c4850d9904c63ea88af069a136206fc88f0a7d022e4e583e2810b1d2c01d8231166221cc39d816b007604c405f87db16762ccc289808b0e7e016c32388930c06170420e808504ce0fc2042c03b166221cc39d816b02621cfc59d808b017e09d4449860313d61f6c2e0854f0d062ccc02d8afb0a262a0c22c82a30ee602140a280df04f223744b982da828b0754198819304de200a098cb3301162cec59c86ff011a212a074c05b035a0bd422940df8c2e1d8a045c0fb1655020e6d285f90fd502065958b33109602bc170407599b2279c2178d5a807700ec045887309f900f622a816e807700ec03a8a45166500ee045887309fa022c59880e900ea2cac0a28b35026200f456787df05a2020c7b185a71f1a21cc39d8081112e12e475a874b1b9e336439788570db2397c5418f2f08b617840a38b3b01be14342fc803b0a7e17042d587e1104a1c9c1be827d0a9e0e9417b8cc30712058459580a9027e26dc0ab8b3282c3075c0c38f430a1a04dc0eb82fb031a0b3c3048e7481d3022c3ef803d05a2116c59d8417165502060458075028a2cd43ef82d1007a116c56780df167602040458b2b0fbe0b4401e845b082e2cea040c0830b4e0584599403d811600f40b68185158e02047c681451d6a01d45958b3502620d6c6e78cd90e5e215c36c83151336397c1bf848516620a340a384b90fbe3b2429f8f631122352477880e9091906160408f8d1676037c2868b37086600f40a28eb5011601d45958b3502621d2c1ad8dcf19b21cbc6ad88570db20c544cd8e5f06fe1214598828d0fbe0b440a384b910e63b2401d853f0b563d8c26288910c5e0bdc6a48ae91de2123445683e105da08746618793015503a617680e907ad05b604587df16761702040cb2b1676105c01ec0df16762cdc219850d030a00f40c384ab09460b2c599403d811601d45958145166a04c43ef82d102da04bc25c8ec91d6a1d2c1ad8dcf19b21cbc6ad88570db20c544cd8e5f06fe12143658b31051a037c59b8b3b08663cc40a3850d1b4a020459d80df0a1a2cac09881c10116051459a87df05a205b4097874b10e60d9c2e088970fee150439b84f509e2218c01e8295092a0f62040cf8d067e0fac563817b047614fc514889105ee3524778848d115a0f8409680e9043a330c3df80d7141239a44ef87c70f82020418b81a3035d061604587df01be124c1ac8b328263217c59d808b00722cac0a28b3501be1f7c1688131159e020c2d38b330596106c02d8629015e225c2e5884a82c32cac02d841b0a1a10cc3e48523064610f41158b2b0a1a10cc3e4852306460b2c20d805b0aca1284189818d08be18242744131828a2cd459d8b2b01be143403a8b37086604c43e48b33083610f402d81e3166e10f4595841b0866143429184a906021684253816109a213c4216818483c70c8c115885f1656051459a88731676037c286808b0fbe01d421e81e3085a06341ac41e39656016c20d81e284570c4c51141e38f1e09bc2094131828a2cd442f8b3701161f7c1688b31167600e403a8b2b01be2bcc0b6812f0c5e0fac29f85c10fee225c599843d00b61bd421681310e35061628684330f9217ac59582cb00b60cbc271886706aa0d3c13b41459676028c5994123815e18a206fc08b01be21cc27e40df9672022c06f8b3705ad037e1158b3501be0d9c0918b3281bf061404587df04562cd459c8af302da037c168812f0ab62cc442f8873112e1fdc5998b3b01161f7c2e0843b00ea06d45958b350a2610f427282610832016c2ec869509ea0b2405b878f0d721ebc3aa842d0702078c04a814506750616599812381161f7c06f822b167205b4168812f07d614fc4488b310fee16642208f63067e2b1c7c682871e620a3442f8d5b10e6373c13085ef1de212340918d49043a330c06b818484572cec0518b3281bf022c3ef80df09fa223c5f0869c81bf217c1ad8dcf19b21cbc6ad88570db20c544cd8e5f06fe2cc40458b3902da21cc03a8b2b028e2cec01c80df1e622cdc7c68af30fbe3b2423182d1166a3ad409784b9090a3d8c1f586cb0fee3bc4096812319860e246a4839882472cac44b89d50c320aa415340e98712))) (q (ReplayFast.packedGroup 6 0x2ca459889d510f22a0c30c839f01ba272450f85f481070c64041851b1e5d0b465418b290c320b442db839e81bb2ca443c8a830c321da406e42919a92397c598896b0d4e0edc34b89fc84e336446a48da50b9e09c44ac41ef965e2ccc5948b3113aa029c54186190a0221e429b8b3b106a275415d8b2d1656225c3f387290836016c0998819129a17bc23340dd83de037210cc49b048e0322105c2a1102d065e2b38d910556352418286271b320cec4f2847b106605ba053cb2f014e0c1c59980a31675034673b8e5f01a239a473f8cd91b22330414881971066173a0cbcd9119820c146cc8dad1cbe2cc45998b29032a19dc2e78199032d029e1058b35165e08645948b37014e2cf421a8879111e0b0c41442ed8596166c25142e382e6206210cc8350417082c59e8b2f062a2cea105cb3b060e029c5958b3708a2082c5988307014e2cac594843105ee18e2105c219166507366c88d49060a36640b7830d0387240c41d8d9110b6240c0d9c7a508f5029e59780a7166614c418340a785da2cf40538b370af6017e59e8b3b165e223c5948b3113aa2ce430c83b905ca14fc2218879088a05cc0d982e30fc6145c40c86730d3e22f447581cd0a02070c0e284c313de1bac371867b14fa057423c867108ae082c02f42ed814e20d20f2cb3d167610ec21386d706de0db417b852e832b39dc3c087b10521053e768849b1311052e6c88cd9051e36646d28dad1982159c155862716562ca44f28795032a173a068cd9119b20a3c6cc8dad165633040f289030f0200144b2814f0b9d029e1938b3d16660c1c59b80a703ee2cbc59d80a30d462cd2053cb291662186472f8d4916562ccc20d8327060e3bc44ea8b2f10f22cec05184750a6e1dc47b18b351d6a373c0b184b91ab6029c6b7847b0efa1de4054814b0a0223442e440a79e6233042b38d9106060c2c1558cd9051e189c4cd878b090a36646d28dad1cee244c16686cd025a2cac09d80a705da216c4c38ebf01a10cee6c889b5047d07961478d9919822ca46d689030f02127c0f24327965e2cec18acb2910f211d43b783070fce1ca45998b2b00b61834598841b0e5a075c4ea8537025e17bc0998466860f2cbc5968163165102067988f6301023bc438a430385560b8217ec8bd0c1e04ba176ccd905da2caa0b4c16902ce17ca169c4c705a50bb60538d9119822ca435382a303320a0c35989ac85a32ca42a441978992065c2d942a39b221a9c0cd849b026e259415142cd93c60f540cd849b12ca240a0eecd5903ba2cb2151c83305a90a366c887ad119a0a3442e40a79b22330409d8991014e2ca2146c49f0d660942041cb391e82020a130c29f0ca508fe4f288590f29063e3b4818e83bb3524300881c832b12dc37d40a7814e06540ee41638ed2058a10ec3170dda14b47a141e58b66173a070c40101c107766c8820f0df617120dfc5670ead06be59e894b0d35052659e89410f1901f676484b900f9050e0a4867680fb1b2c03e40879ada35bc06a81e103ca021a068c9d10d56083406841318d720b3419a40fb966a0a543f9839481d3352418240d79cee1c2a041c91f0a5a020a068c7150101021e1fb83fd168d021617e81e703b9020e36f830280d72cec03580a3166502067988307166d01f6096832680d701ac07d803b1282072c598406b966203ec599806b0fbe21cc3918b2b00b6106c059896880d703ec03e87491ab6369401d8941166a021459b87df0e3a2bc45958b3300b62cec28981af051a051c66c88731d6a3cc46e782d106b6225c2e0853f083618d41f480b71ec6147c44889691cbe02d415187730f36052427b8087007209840408b2b00b6172c4b487df0b82144c0428b37007606bc17380d100d6050c3c740819a920bdc7788131043a3d041478075198639dc06b85e913260d5450483650d8e1a9c04180ab1cd2277c2428080810f0cac19f87fb110102063668ebd025a274435586df041a06fa03ecb33148a03ec01d8085166e2ce42008f4316762ccc3ef8cd90e5e2cac0a388731d6a3cc46e7835b0102021c3d6813f00fa00e4778813119860d3c3a28f630db2248c04187bf0c3e121472f80ab0d9a04b436f82d705120b242e38f5b123e08343c28905076a22ea03ec08701f61d2c59c8b3b16661f7c439807d01022cec1768b3480fb01f4137841280fb021459b8b2b00b600ec3ef81af0b9601f400a82e6810f020407d874b0076021459b8b3316761f7c0d78873010e2cd40d681ab047d021e3968b39166a2cac02d85cb080e021c02380e9047d021e59b83bb010d0bb60d681ab047d020607d8081112d050e32882c1023e07a2040c085166e2ce459d8b2b16662cd407d803b0e961f7c0d7835900b6172c216808081f703ec5988b33148a21cc3ea872d16660cec20e8b2b0286016c054896882872cf459a83670faa050c137853e8287050c0428b3700762bec5958b3300b62cec289833b06fa0fa445c847b099239dc20e85f919b21cbc6d282ed0faa051c59e8ef1166a15e475a8f3112d202d44d982a31ab602dc23382b10e6613dc17b82f30db210c472f831519861b043a286c701060d54242834b1cd21b3473f812d0cee3af44e8820d062e3d8c1548289050e171c7ad891f1e8219942e583470abe01a433d437d8faa2cec43981290ccd0cee01d87d510e6180c4a1893f0e9e) (q (ReplayFast.packedGroup 6 0x1b7c48f83478352070c1a0c28705110bee3d88ec905f50cfe76882150a5a020219dc2b51cbd0bee19d8183029f3b247598b350f0a0bec0a7898e86773acc05587b1065b3acc59a878505f60d4c295432b93ce08f2193cb390a16177a192c50b0596205218acec909722602180c9d106820c0207dc09d0e62161407d40cf99ae35244f380cf062907d612081f4862b335c595899107fe214a0efc1df04ed0c365968edd1dbe16543ce85e7134e268454687bc860712e4764835701ba083418c898906050a9e14680b1075106660558169025a1b7c0cb82890592070c153891e8163066c0cc82c701610c1e163820e86073b440e489a90dda065c14482c905ff070c12e81b30f4d0b5e06f8b2a842b3b44180820d0632072418889a9042909a6481826904790986479826104e90b4648f81c2836706cc798400b8a6a002a167c147002508f60ec823d101e1e02163c19b09362592152c785032217dc15242a7841a1e1417d828d054d0ad614083dc82cb059446d816e855310047a087a6842b070c0fe8214854f0a041ee8ed0854b3ad44c442798972059212fc7a704b908c67ab823080fb23cc03e421786ce085a12ecf5d12ed08c67ae844c84333d6c16741fd9eb60a9a0e1cf5b12ed06a67b182a8832f3d8c16b416f8d860bfa0b4c48505fd059636186cc82c3058449141638d4a1b220abc6a51d7d050e33b8ebe82670964333413182622cb206fc0df165d00f600b803c8107058c597407d80fa09d201dc8891691004e04180130fd22cc45948b2f0c320ee4241865b0ed21db459688410075029e17a80a70c11037676484b90f09029e04a87a281072cec59780a701ba020c59640dd9652004c3f486c501ba2cf45998a37165e029c59888790a7e037c04181330a6e09bc59582850285052606d871682672ca40098b2f014e1fa4598839b04a606a427d40dd96662ca459780dd00261fa443c861a81bb2cec5948b2f165a004c3f486c50a26037402d841b16622754053861910f2094c44b84fb0a7e19b42ac827d0dd20254304813308cd037641a8b2a80fb1d1c267405f967a086431b401396762ca402f8b3d165e0aec02f8b3d165e2ca459889d5165a004c06e8b311652275402f8b3d165e13fc0098a030fce2bcc2cc832d129a01f206ec0a710ea00ec4a081690c32070a03ecb3101ba186443c8a83144e1722009cb2d16522cbc02f8b3d16622ce400987df00761b140a4401396662cbc0538165166a356c6608d4902762cc4594887900be08c45968b3d0fce1b1472f856701d21b641708d910c4e1b046cc8b390a1a275416580130836225c02d86f5016e147442581e903fa02bc0f788ab02ad004e0538b2f00be08c459c82cb02ca3ad459a8f63165221e459889d50ee2094c6a48d910a1a3d0c59e8e5f19822cac66b8837064a18540b7827d129a209c18685ef050a121401f8337130a01640cb83bf0c0e3bc46d28853091602ac03e8f2f087e06ac0c6801284a72cc454188c30b5d08665fe862e83eb066c10c41b9859600fa0b4cb3d02d20caa0a4c8af167a25044ea81490bde17cc1af81b9058d07be1b482b483cb15c42c7875883b73b2425c82a480bf2cbc02f8b2903b6017c5948b31165a00ec21888f9165a2ca401d88af1031076e597888d092d070e594865b0da506ce0708f2e832b1aac3114191897227420a6c4af1655052e1138da480132a3c0044083911a2ca459889d503221da428b86bd111a2ca459889d50c322a0c0c888790ee2020c28b88f303ea182c13c40838f66181202fc08303de029c59d8bb3165e059459a8829014e2cec5978165166a15fc0f7805f16622ca430c83b9014e2cc45418b290c322754597850110f214dc40c84750fca058c1718b330352157429f8b2d083617bc137814280bf017c595414380b604cc23340dd90f22cc44ea8a830c32152c2fa40d1907606ca041cb2f167607bc0538165166a020c223882881072cec0f781db16522cbc43c8b3b014e2cc459983071652029c5988b2f16722ccc0ca80a716622cbc594887916760c1c0f78083166a00cc59d4083965e2cec0f780a701ba2cb46e780a3014e2cc459c8b29017e2bec73b8e5f1a92330406e8d5b027636441828d991b4a36b40e18e691cfe159c18182ab0c4e1b044cd837f165a14b47a089d510f21dc429b8ef11ec62cd475a80ab090a020c37281e509963cbc479814d037a050a041ceb51cbe33042b38d9106060aac6a483050c4e1b040a5837f090a2cd46d280a701a23af425c8082832b2cac41b8d491982335c2968f411ec62cec0f78b35032a029c01980dc832b2cb40f28f2f00663ad46c8816f1cee397c2b3830305560c1431386c11b4a214c3ca837f122612146e7819483b7146c7978ec9165e3d8c59a8eb50afe102c24384b90ad211045998d91198235241828d991b4a36b459c80a70b4e14b47a08b291662275443c87711de2397c2b383030556189c360825f16722cc4541861904a6097415982790e56076c33c425f9ab604ec18a837f090a0d340558dcf03850596594887916620594168825f16650c566c88cc1060a36646d28dad0ace0aac313814b13ca0cec30a83c113090c3673b86c70f16066c0cc81f10675065675a8e771cbe2cc4166819502990c1e0b280a305a22cb2041cf6316761b344e8820d0105037659c8afb0e7e) (ReplayFast.packedGroup 6 0x1f21a0c43b007212420c7c18f165d02462bf809116790a96503896084d709ac1a04289854a0372068cd9101a108d631386b7046900c66a48030850f0a1c1444365965a01ac35442c9965a01ac6c88534850f0b2401c8286823300e408c40a7814e2cf2118c039046107ce0f98b3c8017002c59e434d80720d321aac03906a90d1e01c834684f300e413c4215807208520d4c039035107f601c81fc842f00e410b4081807202020e3c039038d00ce01c803286a700e4414435180721d9a0ffc03903fd0d3e01c867a868b14e459e43438072146a095c12b16790cae01c84d4865300e424e43278072282a189c0390a4d0bf601c864085f300e42c942eb80721d4a16ec0390cb10b5e01c83288577225c59e42a992962cf2122c94d1679081e01c837682330aa459e40db965a06fc3ec8cc319b21ddc1c2406f8a160b2c2a3806e807300e459d407390aa240201cc039165e2cac3f380de80e304641c9404d81b601ca01cc2071666016c289841b0576004c597808d0fce028c06f8a23166a15fc038804d00262ccc1038039165e028c59a83670afe1f9c06f8b310836016c289827f08aa07e42b68245112e17744b480a5075a11d43fa876f14520bdc1f0404d885a09cc30485eb009a09dc1a184ee8577081c59985130836016c3af40b5911a16f44188b39016a1f12153c7071379091659787e7111a14fa103cb2f165a1da40f9cb2f0fce223425a414d86a6004a09cc05d029903ae595864508a604e4075827683af07cc2c641d18f6202c20dccb330a1606e2022c019003e008402241bb9b220a9a0a7c0dd029d03ee07d8b34823304640d141af92822cf20cecb350afe0d9c1c941999666106c07b418d80d6364466b88570eca033c3c040b19b2202c20a8c7e903ad04be175864281632624058833a81a3076406841258376135a091c97f1059042e59984c70dee09da062cb3d0fce002c49a805e815b096446b40a780e22cb43b48071165a22343f84093817202b4108407180d601c459d406b80d6004a038c51300e22cac02d87e70216144c0388b2b00b60274053857f0125029e04e851300e22cac02d87e7014e002c2bb8589040e02443178b370882283459c812f030e0be41c380c5112e0742085cb290d8a0aec44b80b6814f144c02d80938fce225c049888d0a7d024e05e80b70aba04ca048c5890126081a038c7e701bd01a612c866a80172cbc0058b2d111a2fb43b484b48017002c5798b3917da18e406f8b2a80cf15141a8824480630a3c5968d590c020caa005c067166e0d945798b3915ea2ccc165834f00262fb42d38b3b05ea00b42198b310ffa064c005806b068a2cb459a82f90062252c4a688ef084a01c2018caf3002601ac57a8b2f165a22345f68365069e0d1459a8b3916660b2c2d3862d050a18a405a87ff0765002e5998b3b1cbe373c6c880a71ab2002c1858af300ce2cdc57a802d1b4a2ce42d38433064e12a459882f7165e2cb408588ad1986159c025899b0f160a145f6807b00260564179803100d210047988ef105960d3c7648f4301be168c5958cd90ba2096419181cd0122157c2f28b351d660662048cb2b012202bc18985fb07a2014409240a780ce2cdc5798b3916662cec2d38af508661ff459782cb17da063430480a301be2cd4038c123165501a65798af51666169c0348af315ea2ccc5f685a7126a2cd459d8b390596029c09182d680d32cec59c82cb014e2cc40348071050a0f3a085c935166a2bcc4a6894b16722bd459982cb17da169c17c83f3025e2cac13f81230c122cea033c36515e62ce457a8b3305960d3c5f685a70c622cd459d8151165a2cbc0ce8067014e01c4091806905f22cac1e7877f025e0b72033c151165a2ccc59d82f306ca0d3c3188b3515e62ce457a82cb00262fb42d3809d05f2019c0858bed01bd042e595812305d209fc044812f0e4204f446b406786ca0d3c3188b3515e6004c04e8b2f02a22cb45998b3b16620bd459c850b15ea0b2c5f685a70f4609f41b4812316560db4212877f09fe252c31e82fd081e1c84033849910aa042a0cec365069e2fb40d7819d0ba60be44a6827482a32bd41b2834f0c622cd457985a716662ce41658b3b02a218240918b2b17da037a091c41b02450db612c84fc86cb2cec5978af30b4e2bd45998aa917da0d941b68b2d111a14fa1b6cb3905960544304863d015e037c595436595e62ce45f683650c72037c5954365965e2fb4596888d0a7d012e15586270dfa012c399415196721434225815085e3335c5958d91047a240c1788233893e08ca068cd9113ca034411f435f860a1d943258d9106be04ea03bcb2b028e33640e6807706bf01ac6ac435b8156397a1a7cb3315e6004c5f680df165602341ad86ff03c6106c1a78b390596016c19b435b965e2fb4596888d0a7d0d3e57985571671030606083de83bf079c0ef406b80d62cba154c43b0a8508c648f823084f3278c4c4827884bb070c154825c84f309e40c8834e82c726340b143599cee0d2a0b1ce5f02c50d563c2820d123e070c143828903fa1b7c096827910350d062dd850f084508c60fe87a704620d021a9cb2f00d61d2c596434781561ec43c28989041a3b441a3434d96723d0c200834c868f07241a342fb81ba0bea0d0cb2d061a263c54781a0868f0c644d48311068d0d3e096820d069b)))) (q (q (ReplayFast.packedGroup 6 0x1fc2048865041e11b420286e703ba1b5432440cb8336262473b87b0809b05240268e5f166e004c0a6809d00d22cc46a482ad1b220aac170857b10aa084c2fd8b3b08763ad47988ef106ce04641a78dcf0b7616e40aa830b08ea1da43b7876d0252356c06588931cbe3524156814d1b220aac1708dcf061608cc4cd837f02aa2cdc59d843b1d6a01a40098f311de2072c3018b2b19b210740a3828f166639dc28989fb00b6244c11289e31b4a0dbc23a8765025a1da40948d5b13ce074413480e70f6208340e48263010a330c4ea8431067e192407b845d05b23d4c16b40cb9d920d4c17e84b9036a2ce47a08da5020e266c1bf831b025a032c59d85b90b76397c59b8eb500d2004c0a68b3313f6278c73b891281970374106891f00720cc40cb81c31ea63d540a0846514de1494065839103e21a6409b873313121d9448187b11cea144c0984149965a1da423a414180262cdc7a984c108ca1fcc0d1404d82a22cb459b8b3b08762ccc0a08151165a2cec5998513146e07e43f48b370af6004c16180df04da09bc595812900b6045420d89690f1e0ccc07b804d085905060fc85550b5a0c7a083cd910096352415640779cbe0ad475a80a3166501a603b87e904b20f34596806903f207ec59b8b3b08762ccc17381290ccd039e1808191166903960728eb506b20dba072cb3b01462cca034c077165e2cec12c83cd165a01a40518b3280d32ccc59a801300ee1fa406f8b2b04b20f345968555040a07e40fd8b37167610ec2bd8a3700d22cdc2698a23029211da034c06901ca10b40a4858a80d301dc3f480e704de01a2073c013029a01dc3f481f701be2cac12c83cd165a016c5978b3b0a263bc46c88d4900ea373c66c828f1b4a1d9413482ad055608046dc86fd1336356c0a380e7198609c475a8359166a2cdc2aa8e5f056a06441068f3105c20c3c30f836f025a07e405b81c9032a0b541e082b081cf004c03b87e901be2cac12c83cd165a15545978b3b166e039c08181070e522ccc51b80a300b600d459a820b0b1501de5998076810b36940b0407780260534598807702e6099c6d28b2b028e3364117825d1cee373c59788e90ed21dbc3b68d5b1126021413780690a2e22b46618160810b004c0a68b31028201dc0b98b2b165e23a43b48b2d00b62cec289841b02523bc411781db166a373c75a8e771cbe3524119899b122633641478d9104ce36943b282cd0322083479882ad05560b84185837f06de04b42dd8257166e02dc34a8969010a020476882ef052d0586138816082e705cc597426783b62cd459b8b3b08760bf2117c1db1d6a01dc73b88e91cbe2cc40098b2f167605346a48dcf0ed21dbc3b68129165a356c32385131656336402d828f13ce07446d2822f04ce106c4b441d19b221d9413481d084bb01dc5988b2f02e609746d281db166a3bc475a81951b9e05346a482ad1b220aac1708e5f06162cc403b823313360dfc73b89131e6233641478765059a0dbc0c8812d041a07220b9c1cb02e623a449f874e84bb076c59a8b3b166e10ec17e4233829a364415682ab0c4e0a3c1828cd91986072c49f82e283b72cbc59d80a3165a1da447441619cbe364435382c7052101de73b8013165e2cec0a085bb166e10ec12a825704ba0d4c14b82fd1e8216446d280c900ee028c596876911d101de0098dcf029a35241568d9105560b8472f830b0d8e12e41b38ec9167616ec5b2825504ae2cdc2bd8f311de23ad40da831b025a08cc6e7814d1a920ab46c882ab05c2397c18586c709723b2418d82591de218043898083165633646618a11028e0a3c0b0807706fa266c1a582fb03b606ca119cd5b0096266c48989e301ba083448f83310366065c14381c319861304083823284bb2cbc59d8b3501462cb43b488e884a32cd414b83af033908ce59a82950339050659b8b3b08760b72086c33b0429033e6a483050276033c03585f9165a240c300864a819f3644143406380a60ce4030835d00c60a7408640a19b4a364406780a0822f09bc447814081db03b408b81e88143335c595820f046609c2043c601010e2cb2037cedd1dbe1eb412889a70036028418b81970386247c7a084330b4a01ba0e4cf31166e0cbc198825d032d06ee0a68da51b9e397c7788e771d920df43d88ed10e0a06ec0e483f50d4d0df66c8823d03a10c9e2bd8b3306ce0c9c21e87e903f207ec06f82e916550de659889cb119e2a0c39f839d0c75086e2bf8674827328bc22788f5027108461088b8b0435062620d8188808b07dc0224145815605121a3c35702c90cb676480dd065908965958267044a25a2126c023003620ac41687e9049905a60b488db028903ce0798da486132cb46ac836a813f027c1bc42b7882a0f9c15b42d1841a0c2412fcf4116722cdc797852d05a106ce3d889891da2072430989a9068e1bb40d9825f032d0a261ab828886ef12cc0fe436f9d6a2cd425c8144850f3524182813b050d0ac65958b350afe106c0da84ef04ee0a843228057011d03ce0fb80f28077211416f803b0bb5025615885dd012a084a1b6c8f301bd0b5e59a8eb504f10b4636f82d1032d0a1e3b28268843307e416b41fd8386065a0d4c28703fa08620cbc2870352065a087c2590da2043a19fc2f713710a461488b328073184c01c833e86d3111c01c848885e303a4178407d8ed2) (q (ReplayFast.packedGroup 6 0x3564025899b0026051c0c78cc3039a27dc24d8e5f0f620aac3ec8235068e2a0c00c841b00de2cec024888d16660acc01a80a3166200a424d8e771b9e369400e814d1b2200bc66c872f1ab2012c4cd8013028e063c66181cd13ee0aac3ec82351cbe1ec41a389cb119e2a0c1ce80f100ae014400c841b1742142c0428f410fca145c0458dcf005203847648ef10b4e203414b8dbb1d66083c4f1810c81171ce4169847e810b223429f406f810a3d040dc82cb00dd02164fb8e5f0f620d5c01480e11d9205347788215010a050a039cb3903720b2c285806f85ee042c23f4057911a0b9201ac0491666106c017814d002602342bd8b3b005200d43f481f9015a015c09f80a900d2148440b89f50642169c1628473078e02d202bcb3b166600d451b81f90566223420d8013011a00a413b8b31057e01bc46789cb0332015c2b081e90a2a1da454183cd098e1a343c38642806b2ccc59d82b3083600bc21d857b00520d0c59888cf139600d4599841b005e0534009808d167615ec0148097027e02a43b4806908ea23a4125865508e627d201ac277057e00d413f817500e6017402d8081800a272c446876909960e84348829f045a1edc3e6826111f2270412d815d1666131c11085a9124e0d8c4f9407381da07a40908481099a134419b403596660afc20d8013011a00a4304806f01a6015c2b081e909b62a0c263812f006901be4fa829b04e501a606981a680932cc459d814d06a216e421d87dd166609ac0e9857b065607dc17e8013046e106c017808d0052233c4e5804301f201a4024827704e601440eb86210176087c27984db0aa101a659d8b3304d602cc2cf814d03ee106c00982bf056e0f4408f83ef07da0dd43308505013d0156759810c809b07d409b4045864a2cca017c02f005a2cc2017c14d00261da4256889505ca2cec389808d0af600a459a809d097a0d9c1b485e504360a5c59884731672013454185f107221d341b683a3074e2ccc28081e30f0e0664442402d912a17c40394029965e015472f8b3100523acc59a8069029a2cdc2bd80131e6236447788b3b087602f466185670556373c0458ec9005e08dc0228351036e07fc09b8b3301460a140df86271cee08d44cd87b1057a02ac4c4816f05f63b44096802d041a02047a08967037213840b68608805b3cc4778812d1d6602ac59b802d029a004c2bd823700d2011409b8ec9166a1ec417d8989041a00e448f8edd1dbe01bc19889a70306065c47081c2805f2ccc05e8cc30ace05346c882ab1cbe2cec6e7805500522cd47598ef101462cb46ac81bf0c4e266c05580cb00522cd459d80a31ab202f46618d49027601547598e5f1b9e05346c88567055606fc313899b01562cb415987691b4a022c7648ef1005e031c1068785029e0a3414040cb86d60ad4073820d018f00a459a8b3b0146356405e8cc31a9204ec0a68d911e623bc42b382ab05c2397c6e7830b037e189c4cd837f1d6601540558169025a2cb4300808b03760722045cb3b1b9e05346c880bd1986159c15580551cbe2cc40148eb3166a004c7988ef10bee2ccc73b80a30f622cb46ac81bf0c02031c313823503b208fc0558145025a032c073820d0392098c0458b371cbe2cc4034814d0af6004c11b8045026e153418486a68117035c4468f31166e022c342834d0a2e0f1206bcb2b19b2051c04240cb80523acc0348013166e05344c480b10336126c07940c79a9204ea05ec0bd167600a459a80a3166502f60418b2c80ab01545988029166a2cbc59d8b3301462cb444a85f100e5015666c8b3b165e2ccc0148b35014605346c88dcf006100a6009809d00aa00a4599405580d22cdc0a681f9021100a65978b3b00aa09ec01480a3165a2cc4446807382fe14fa02ac029165e2cec0518b2d1662015444a85f102fe14fa02acb3b166e10fc595808d002500a65978028809b103c43f875d05420c8c216810e80532cdc00983670af606d401481f903f61fa459d804d17c20b943b08775111a2cac596805506461a2c21e8b3280ab2cb459b843b0026053404e80690af605dc06380bd026a015440b402986ce013443c8cc300522cdc0a68d49060a364459d843b05fa36943b284b91b9e159c15582e11cbe0c2c313899b06fe3ad4764831b1e623bc40968b37167610ec0a683531e822ce4009857b036a12e47648069013a17ec1a78155023216e42dd88550426397c6e78eb500e60374106891f0662065c0e18f531eaa050453785250d3204dc73b8903036501ce72f8b3313f6035a014c14d166e15ec59d8367009a21e4661801317c22cc4034809d0bf60d3c047802905420ebc1c84029829a0d9c6e7804d10f2330c2b38d9105560b8472f830b1a920c14313899b06fe3ad47988ef101560dbc096802901ce0834039408f9a920c142d38dcf029a36441138da50eca0a1c48182691ab636ec48e86a11012072c2f8893f084101ce59d814d166e15ec1a7806900260274109843b1e620d4c1d78f41072e247c23283311ea607f2014cb3b029a2cdc1b380131a9201a404e857b10aa24bc2fd8e5f1b9e013443c8cc31d6a364415a80cb02b200a475a8e5f0936262473b87b0805308e413b896500e6369410780290b9e023c66b40739676053459b81190b7201a4009809d0af6215410985fb166210ec6e78d91047209dc03989651b4a) (ReplayFast.packedGroup 6 0xc4446814d05ca004c3b488e9005e00a45418b350afe02744f0821302f200fc0048b34807f2ce439f874d15f600d428484cb0c2205ac373879710de21ec39e87b90f3e21340918686806b00d4014403b8006223459d803b030a0b9201dc013000624ac59a809d0afe1b6c598803b11f61b9c1d788648077169c001893f006222340178029112601f44bd812480632cc459d800300622cac2a68033166900c60188033167500d639f863a80632cc40018b35166600a454189cb119e0e74495802f00262cec0468285016600d4223850b059600c4174827f0c761ad201ac003166a00a40178379167100c60fb80290022005c1b883130f5611f2017c769009900b64d486ed05fe065a004c3691675001e410812680072cbc0148b3115061da40018b3b1666142c1658369166a233c4e5839d009a001c0048933024d001e59d8003088e2ccc598802906d22cd44678a8313960e740038b3b06d22cd44e5888d00521cfc14f89b90a2e14fa003c035005a001a004c0f9050a00fa003cb31166a272c01488cf16662cac009808d00062cec1598007001200a45988a8316761e0c090864f0d1e1cfc284400980422cec0518b2b08360b2c02281e90c12017413f8080800f2cc459a8029119e2cec595841b029a004c165859b088e0c8c13b81890152260c36d837100d2137440b889f0085000e599814d1b2201446ac853500063cbc7788049025a2ce43b48601111a2cec0098dcf0106036c66186271336097c10680090026051c77880031e5e0124096876904be08346e7814d1b2201446ac853501b6189c4cd808319862cec0178cd9039a001c01980dd1b4a39dc184805502c5001e0418cc300a2004c0a68dcf005e35642e887691de2000c7978049025a097c1068d910a6a036c313899b0c023acc73b80071cbd00265958cd700120e1473b886f10f600c401980dd1b4a1d9417889f70142058a018ce771d9205346c88b351d660c343c28031069500be3b4847510f621bc446814d1de2000c7978049025a2ce412f820d1b9e36440288d590a6a036c313899b0106330c3008ec9001239dc02b8051167239dc3b48ef100063cbc024812d04be08346e7814d1b22356429a80db0c4e266c0418cc30c022cec764803301ba36943b28055059a3ad46a481dd027600bc73085f10075015e59a8eb3061a1e141a5823d1a9204ea02accc3019e27da028c0031e5e3bc4024812d0c022cec0098ec9029a36440518b351d6a00cc25c8da51b9e020c6618e771cbe159c12f8d490fae0aac106835f0c4e1e1403682cc809b059c0bd812680933b240248b351d6a12e418d8dcf0106330c0a68d910ace0aac3eb823480932cc44e58b390052233c541839d007700a439f829f13961da44dc88f9024d00be6c8823d0f62058c1838288800f244c6c881d9047a0b3417d400380062cac003802d1661001e59d8b3500262cc41b38003165622542bd80290e2617c4172853f06d221bc43d836d069e029428b8b39140a169c23984bf00121d340d184690fde071433c40039676373c01480e1029a3b246c88ef1005e336439782ab1cee0144024888d000600a459d8b33000e00ec7a08ef1050639dc6e78da5029a36440178cd90e5e0aac35986fd1336028c0098147031e330c0e689f701e2083c0b1898d065a083407082e1061e1e2c0b283190dbe065c0e189a900aa001c0178cd90e5e05346c882ab05c201246d280030d661bf459d8dcf13360c3c3c58e771666028c0098147111a063c66181cd13ee03c41078163131a05947788283065a083418c8d59005210ec0bb83b7003e03842bd825904ae02b41e68d4905f20304294829712d616ec05c804d1d66050c1318311032e070c4d48f410a160bb202acd590ba20edc02a8049111a000c0148b3b08762ccc01a800700763d040178cd90e5e05346c882ab05c2369435986fd1b9e266c187878b1cee028c0098147031e330c0e689f701e2083c0b1898d02ca35643b483b7003603847648ef1079a21bc43d8d49034225ac10a8e5f02ad015610d8eb30162098c6a4896a80a32cd475a80330972397c6d28d49111a18040c78327051e28447a08627046a0df41c580d106360d2c10a403b829a05dc00f801b1666004c59d843b0af60b2c2a3883f017214a417240079de2000c1418e771676373c0248da5029a36440178cd90e5e0aac35986fd13362ccc0518013028e22340c78cc3039a27dc078820f02c62634196820d05c20c3c3c581651ab21da4014843b006a05dc1db801b056615ec76485a70b22165c2cd824d1e8200ec12c825704aa02b416f8d490192202c4b58143007214ac0d0819f000d00ee2cd8f410b4e00bc66c872f029a364415582e10092369400186b30dfa2cec6e7899b061e1e2c73b8b330146004c0a3888d031e330c0e689f701e2083c0b1898d02ca35642e887d90ed210ec01a801b005203842bd8ec91de200ec3f483cd0b7a21bc43d82490342027402a403b8052038477882831cee05343598dcf041e2634196820d0632166c7a086df076e004c10d8eb3032e070c4d481ba806b2ce42cd807a800700d400e801916662cec20d802916622a0c0398b331676028c3b480350006223401480510f3a16542958741151a2a3c01d4051967601244468b33006a028c59880291cee373c6d2801d029a36440178cd90e5e))) (q (q (ReplayFast.packedGroup 6 0x1c0468015166a000c59d8b2d088e0d4c0fc884a8043005459a8b3b029a00cc6d28d910006356c0068cc31b9e0a1a003c0091e5e3bc400a8b3509723b2475a814d1b22000c1648d5b001a330c0748dcf0d6e2cbc59d80331b4a00142b3804b1336397c1bf831b025a004c5968b2b031a223c05580dd041a097c003801d87a60d4a006c00d002a2cd4009809d0f760abc5978029003a1f8c3f285f4803b003400a8b35002602743dd82af0afe0d9c1c98b3b005200841a783a7003a1d6c59d8003165a0bdc0cc4021803a05340fd8b31001a005459a8013013a1eec157857f06ce026c59d8003165a00a43ad8a830c320bdc3218b330332144c02d82c5103e205c51184c708a6161c01781030421007606f8b2a801b005459a857f06ce001404d81e11662397c7788015166a373c59d814d006636946c880031ab6275466180e90eca3ad473b80050ace012c4cd8913059a037410680091e5e12e476482c9046a0c6c09683670afe00a46a4813b06fa0c54197821d003a00a40048f2f1de2005459a84b91d923ad40a68d910006275466180e90592373c11a831b025a0cbc10e8b3316761fa451b8021167600247978003165a00a431c800d082d008606f8b2a803b0d3c2cd8b39001b3d042968230800b373c00a800d00262cd41b3814d0afe1cd4157809d00e21c1c598802915060e7400183651cbe0c2c08e8b2f167600cc6d284b91d92008400e84bb033600140118eb500123cbc1648d911de22ccc73b86f10d1e0c6c39f812d004a000c5968b2f16762ccc2898b3105ee23e409c40258eb60694661855301d21bf43b2899b1206244c3d8898905120c54106832f0622070c0d4400d802a2cd41b3800d00262cc400a8b35013a15fc3ae89ed00232cbc447853f0a2e26ea006c013004a0034001814d1b220b2466c88571cee08d40148021003a12ec0048f2f1de200540cd8eb5029a364400182c91ab6215c313899b1cbe244c6d28765166a35244f382690f6209e2006c015166a0274595857f1676000c5968f410a1a2ccc02d82c1004e0034007801105ea157c08a8a2f067a107436d811f054e0e32013c015166a15fc59d87b506ce0a62012c015166a00cc59d4015965e000c5968b3b01462cca004c01316662cc40048b3b029a15ec014801504a6275440c827d004a0bdc51b8609067e1d6c0ba86db055e03fc0d140258056009a00accc3004a002459d8b3500062cb400a81ab006200540128009166a2cec0018b2d035600e40fd843e8073005401d802500122cd459d8003165a06ac18f814d025223a423a83651cbe373c1858d910592356c66180e90c4e266c1bf8d4902762cbc598809d08763ad42bd80291de20bac09e89e110aa081c2dc85bb08e6052c047887f072e01fc07280ab0dce021c47c88fb1cee0db40e88cd90892039c151820d0632098c0168f4305b200e41114031806210fa01dc0091676000c59681ab004a10ec59a8a3709c20baa00accc3007e2cbc0148b311506000c59680091676144c59a814d013a009421d857b002a0bdc51b82f30076002459d8015146e0bdc5978b35013a09fc2f284750ede00f4449868904a100f65978003165a0d9472f8dcf061605346c882c91ab603a4313899b06fe002459d8175007a369406780e51d6a0d6c59a84511e82352409d802901c23bc476484b9042a39dc0e8403b863e1824103827d006200ec37389c50a521c1c43f87f50eba23a40b9802f055e16043b78b2b04ee00d4216841b02222ce4031848f113100fe00183651cbe373c185814d1b220b246ad80e90c4e266c1bf8b2f166200940048b3b1d6a2cd401480e1165a3bc402e805b09962cac1b6817d0002191c764834109721ed46d280a106363d0406780770156085200acb3100062cb40048b3b0a262cd40a6809d004a10ec2bd802900560c7c013801503f6071c2dd803100722ce40f2803b138a033447488a709e21fcc235403b967610ec2bd802908e611c443f86490dcd00e60fd827d165e15ec014873f017e14243a786e708ea21fc23983728063053400a800306ca397c6e7830b1b220b246ad80e90c4e266c1bf8b2f00122cd40128b3b1d6a00a40708b2d1de23b24046834109721ed40508da506363d0406780ab00ee0852015cb2f00062cb40048b3b0a262cd40a6809d087615ec01481f902ea179449780cd08ea095c4538a2908de13c42dd836701f5009e0048b3b166a10fc012cd4900122cec21d8eb5166a00a40a680030592356c5968d911de2003413d800f035a0094599860900b2373c0138da5165e004c59884531656335c1b6888f10ae279c0be82e50c4e1adc3b28647133609a4764861f01ca12e41a98e5f04a62ce47a080ab19861e14050820d00ee00e2013c009166a00cc59d4025804a00dc015802700122cec0018b2d035a003c59a814d0af600a4009809d06ce06d4599851300621fa406f8b2b0562106c2c380b7005e03ac07e8211023611ac12c8229041100c60018b2d00122cec2898b35029a004c04e857b005200c40018b2d00122cec2898013166a053404e8029087615ec080821308e213a2018c38f072601c423985810a5209dc017c0c301720752004c003165a2ccc2988b2e800f10ec003400380062cba003c44704bd000e59880030ed200ec00489cb0dce23e40034009800600ec598860313d6) (ReplayFast.packedGroup 6 0x219443e400d965e2cac4478015166a0d9c59d857f003200045978015166a0d9c01480070e7e0f241d783c3001a224c00b401985ca0d3a00bcb2f165600044f68685111e187402e8015166a15fc59d8003165a2ccc2898b3100260cdc3fa82f70691003600083af002a2cd41b3857f00522cc40098a830fea20bc1cb4007801a2cac0038b39003e006400a8b3506ce166c19a80a907b62cca006c00d1671001e59c800716560036597888f1676111c00a801d1669001e00281e116722cec0018b2d0052005c00d8171030e12ec6a4800d1b4a001c6618b31165e2cec0018b2d0a1a21e401140079e8600247978ef1165e001c0a68d9100060b246ad82ad0e66189c4f28dcf12062cb41b28e5f06160dfc072812d0dbe005475a80ab167604ec4c8820f00ee039c106891f038606a200bc00306ca397c5968dcf0616001c481800503c22ce47a182c91ab605346c88277026e013c00b8da5004a1d444f2837f004e083c4c8802119b235244f3402780123cbc7788b2f00062cb4072812d002a3ad472f80ab167601dc073820d005a098c73b86a6804b2ce459d8015166a111c01280270fd20d4a013cb2f111e14fa012cd4919b200247978ef1165e001c0a68d9100060b246ad8cc301d2189c4f28b3b165a373c48183651cbe0c2c1bf80e5025a005475a80ab1672001413b804f002e369416781e11e86112403b80e7041a0b54131802c801b005459a8b3b00060032011c9d500022cbc3738b330a2e08aa010cb3113aa00044f68010802f2cec0018b2d0a1a005459a842b001b073c2ce4007800e003459c8b3b088e005459a8003165a0d4c3f481fb03f2037c4258b2a801b0004006894316622ccc0018b2d000a25940298b3b0a26005459a8367000215fc00b800512ca005459a836700521a64530800111ba004c04e857f06ba0b6c1f2897310ca26f200bc81f146e0d3c1e483c3067100360148001001a02fc598400d80522cbc39f80050d32004c359883b04ea005459a809d002a2cd41b3800d000223742bf8b2f1676000c59680291662232c26582db073a2ccc02e84c710ca144c40f83af001f28dc1a7400d8002005459a857f132e080c1c987070739001e0148a8316610006002814d002a2cd459d80031ab636440198da50002335c397804b000e373c4cd4007801a2cec00a8b35029a15fc003821700060d9472f8d5b006636946c880050002335c397804b0d8212e47648eb500123cbc778837f01560c6c06e82d0801b373c0a68015166a2cec0198da51b22000c6ad800119ae215c3b282691a92279a003cb2f00022cac44782e51de2005459a8b3b1b9e000473b814d006636946c880031ab6335c42b87651d6a397c002872f0096266c48982cd01ba08340048f2f09723b241648235063604b45d9835304bd000600a8b3506ce004c2bf8b3b011a0004003800f0431001e5998b3b0026023430480091e5e3bc400a8b3509723b2475a800306ca397c59d8b2d1b9e0c2c6ad814d006636946c880051a920ab4025899b06fe0c6c096800703c21ccc3b280011666144c00b805b0afe085c12f881f041a003406e40078002005459a8013000e101459d80050132000c596840d00321b5400b82470afe085c6a48020802f000c596859703810006009808d002a2cd40028b3b00062cb42dd80170002006404c82471a92212c0104001802e004c0468b3b00062cb44258017004e005c009808d165e000c596800716621c1c00280e301ea0404011826514360a2c1208277006e018402082730022037c37c800102be1934479402380060d9400a8b350026001c72f8b3b1b9e0c2c6ad814d006636946c88005020a330c2b3804b13360dfc074876500522ce42968f4109723b2475a80091e5e3bc4011824f120602ac15e80248047004c003810101c62cbc00b8b3b0b7602340018b2d002a2cd45988405081a1c1c04e8005168e141c0ef80230056013c08b853f0a2e056c3af402b8006005459a8013000e2cb40a68005020203d4071827704361fa417280df04de231c59940278026023459d8003165a2ccc289805b083618243af80d8804b39dc1aa4023800a053400a8b350afe2cec0018b2d144609cc4588037012609da00bcb3b0b762ecc00a8b350026001c202840d029a02741b380050afe000c596800f002e07e40b881ab0f6a0ca46a4802104ee008c02381010426022444c81ed0a0d008e0098b3b00062cb46ad8015166a05340198da51b2200146a482ad000e15fc0fc80ef06ce2ecc19481710b76078413b8733009e1d9401180091e5e3bc400a8b3509723b2475a800306ca397c59d8dcf0616356c0a680331b4a36440028d49055a012c4cd837f063604b400b800f0f6a003406e820d04bd008e03c81e714361fca010c0091e5e3bc400a8b3509723b2475a800306ca004c0038e5f16762cb46e7830b1ab605340198da51b220014156804b13360dfc18d812d080a103441d809904862d1c06a87330eca240c05580dd041a097a006c015166a004c0038e5f081a3ad459980ab00ce240a003c0031ab6005459a8b3b029a00cc6d28d91000a003466185670096373c4cd8eb51de2397c01080ab01ba08340048f2f1de2005459a84b91d923ad40a68d9100060b246ad800d198603a46e786b7167600cc6d280050ace012c4cd8e5f06fe0c6c096825f0026)) (q (ReplayFast.packedGroup 5 0x1da400d40018026397c0358d9116760014798800919b21cbc15580071d922ccc73b80a3148a2cd475a8da50972373c0068ef11a920a3c31382350eca266c18d800b025a02ac3d880dd041a000424d8989062a0722000cb3301462cd40008b2b0836144c02d875f00060cd40f7884b1446175429f400d9b9e004c0358b3b1666028c59a8005166e00347788f41167212e40048a451b4a3ad473b80071d92364466c872f05563cc472f8d49051e189c11a876513360c6c0058913025a02ac3d880dd041a247c376801903020dda006c0131e822cec59980a3166a12e40048a451b4a3ad473b80071d9201ac6c88cd90e5e0aac72f849b1a92373c1478627046a1d944cd831b12263bc400587b10031002e0098cd91a920a3c5958147000636440e68269198621e403a40078026002459580071662002c00187f7001e003459a809d000a2cdc0c58b3b1666016c4b483cb07620ef40cc8865067d003659d80a31665002600180de800b000c00280df1655001600980030016005c00280090e9e007459a8b31002a2cec00f8b3901220a940068133001e09ec26580110006037a008cb3300260174035851308361d7c4b480af0022288c04a8272803f000c06f801316762ccc31c82f30006106c02d800f12d202bc51186090baa14fa000c001014d007600080c4803700040f9400b8002002a00cc0010605005e000805e802b00041a24011800204aa007c001057500360008582801300041544007800206ba002c0010489000e1bd80019662000c0008015166a2cec0a68d91006636943b280e910ae330c66c89d513da0042001c001002a2cd42bf8b2f0052001c39f83670006250c4498b310026044c54186110a120024432863f072d000e0008005079200240068015166a0d9c597857f1676000c59681991662044c432833e800b0024002800d002a2cd41b380010afe2cec0018b2d069e1fa40fd800f0d0608ec0ce80131666144c02d841b146e1d7c19b881714460f2c2b18068801f2cbc01480070e7e003c2848b30801f000c00a8b35165e2cec2bf8367069e00340038001165a26dc20e8b330a26016c3af881704f600d459840099676005459a857f06ce00041d7834f075600340018b2d166628dc0cc4005801a005459a8367000215fc59d8003165a2ccc00283ab075e003c0cc4005965e2cec0068b330836000c596805b0a261d7c4478015166a0d9c0198001000e2bec002857f00122cc4009811310ca005c1cb808d033a0d243f28681052607ac511840505ee06f40d881930572207c29d88b1063a054c0328360802f00044f68015166a0d9c0148b2f000e1cfc2bf8113017e) (ReplayFast.packedGroup 0 0x5978001165a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008004000008020000400000000000000048010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008004000008020000400000000000000048010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008004000008020000400000000000000048010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 87, 90, 154, 173, 183, 206, 219, 234, 250] 0x400040008004000008020000400000000000000048010000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
