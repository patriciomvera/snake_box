import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd8daa248)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13d673282)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x10a60d264)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1776e75cc)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf0dda256)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xce19431823) (leaf 0x156ea6290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x122e3e272)) (leaf 0x1c632c61883)) (.fork (leaf 0x19a2b44888d) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xe3dc037e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x148e8a512)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x114e2226a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x2bf)) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xff5f725e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x164ec2582)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x132e5e27c)) (leaf 0x1a233464851)) (.fork (leaf 0x1aa2d44e895) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 25 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 32 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 14 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 43 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 28 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(start h 7 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 22 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xdedb624c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x142e7e284)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1348b8)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1857032aa)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xf8dea25a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x15deb4566)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12a64d276)) (leaf 0x1b232462889)) (.fork (leaf 0x16228448889) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe9dcc252)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x14ee9628c)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11ae2e26e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x18628c41803) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1318b2)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14f86e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x137e684ce)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1422644a889) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 13 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 20 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 34 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 45 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 30 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 38 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdc5b124a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x142854)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10ce12422)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17e6f52a6)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf4de2258)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15a6ad558)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x126645274)) (leaf 0x1ca35462845)) (.fork (leaf 0x11218f) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe6dc638a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14c69128a)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11762744c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2022043e841) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1025fd3f8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x168eca592)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x134e624c2)) (leaf 0x1e635469893)) (.fork (leaf 0x1ae27c4b893) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 12 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 26 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 48 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 15 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 29 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 23 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xe0dba372)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x145e84506)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x111e1c268)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x18c7112ae)) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xfc5f125c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1616bb296)) (leaf 0x2023fc7d8ef))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13d84a)) (leaf 0x1ba3344684d)) (.fork (leaf 0x16a2644a893) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xed5d33a4)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x152e9e28e)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11ee36270)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x11e23445883) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x107607262)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1736df2a0)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13ae6e280)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x17627c4e89b) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 13 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 27 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 21 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(prev h 17 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 39 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12589a)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13ee76282)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x133836)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x17aeee2a4)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12c828)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1498e2)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x124e42274)) (leaf 0x1ca334648c5)) (.fork (leaf 0x15e27c4888f) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xe5dc4250)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x149e8c516)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x13683c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021f43683d) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x130830)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x165ec4586)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x133e604be)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13e2644b893) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 33 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 15 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdfdb836e)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x144e82286)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x110e1a268)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x188f0a2ac)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfb5ef25c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15eeb656a)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12c651278)) (leaf 0x1d236464889)) (.fork (leaf 0x13625449883) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12a824)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x150e9a28c)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x138840)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x19224444809) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x106605262)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1706d929e)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x1408d0)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1b22e44c889) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 13 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 42 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 24 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0xdd5b324a)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x141e7c284)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10de14426)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x181efc2a8)) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12d8aa)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x15b6af55c)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x128649276)) (leaf 0x1a232463889)) (.fork (leaf 0x1a224447889) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xe7dc838e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14d69328a)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x118e2a452)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x12622c41803) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1035ff3fc)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14e8ec)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x136e664ca)) (leaf 0x1b235462895)) (.fork (leaf 0x13225c4a889) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 41 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 26 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 48 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 34 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 15 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 29 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(prev h 23 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 38 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xe2dbe37a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1448d8)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x113e2026a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x2b7)) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12f8ae)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1626bd578)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x130e5a27a)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0xeedd63aa)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x148860)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1398c2)) (leaf 0x18e31461883)) (.fork (leaf 0x15a2444688b) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10960b264)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1518f2)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13be70280)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x17627c4d88b) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 14 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(start h 3 (by decide))⟩,(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 36 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(prev h 17 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 39 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd9dac248)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e675282)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10ae0e264)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1528f4)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf1ddc256)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x13a844)) (leaf 0x1ca354628c3)) (.fork (leaf 0x15a2744680d) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x128820)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x14968b514)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11562326a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xffdf83ee)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1656c3584)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13365f4bc)) (leaf 0x1a233448851)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 25 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 28 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xdf5b736c)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x143856)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x110619268)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1568fc)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12e82c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x15e6b5568)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13c8c8)) (leaf 0x1b234464889)) (.fork (leaf 0x1a22c448889) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xeadce252)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x14fe9828c)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11be3026e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x13224444809) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x105e04262)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x10216d) (leaf 0x16f6d729e)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1386694d0)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1722844c889) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 13 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 27 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 49 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 16 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 30 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 24 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 38 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xdcdb224a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x140e7a284)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10d613424)) (leaf 0x1722dc598a7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1548f8)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xf5de4258)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x15aeae55a)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13b846)) (leaf 0x10d1c7)) (.fork (leaf 0x14224447889) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xe75c738c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14ce9228a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11862926c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x20220438841) (leaf 0x1f23dc6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x102dfe3fa)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1696cb594)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13666527e)) (leaf 0x1e635c69893)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 41 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 48 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 34 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 15 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [107, 108, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 23 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xe25bd24e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x146685508)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1358ba)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x2b3)) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xfcdf225c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x161ebc576)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12fe5827a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x16a2744a893) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xeddd43a6)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x153ea028e)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11fe38270)) (leaf 0x2023045e8b9)) (.fork (leaf 0x15623c45883) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1328b4)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x173ee05be)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13b66f280)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1762744d893) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(start h 1 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 21 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 17 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 39 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xdbdb024a)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13f677282)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10c611266)) (leaf 0x1e62ec59833)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1538f6)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf3de0258)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x159eac556)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x125643484)) (leaf 0x1ca354668c5)) (.fork (leaf 0x15e27c4780f) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xe65c5388)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14b68f28a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x116e2626c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x101dfc260)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1686c929a)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1346614c0)) (leaf 0x1ae35469853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 12 4 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 26 3 (by decide))⟩,(up h 89 [93, 121, 25] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 19 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 48 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 33 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 44 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 23 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xe05b9370)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x145683504)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11161b268)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1578fe)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfbdf025c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14b8e6)) (leaf 0x2023f47d8bd))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12d653278)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xecdd2254)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1478de)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11de34270)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x19226444809) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x106e06262)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1508f0)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a66d280)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13e2744d893) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 13 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 42 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 27 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 21 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 35 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 17 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 31 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 24 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 39 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x12681c)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x14267d284)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e615428)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x1558fa)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf7de825a)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x15d6b3294)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12964b276)) (leaf 0x1d232463889)) (.fork (leaf 0x16224446889) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1298a2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14685c)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1378be)) (leaf 0x1822f45689d)) (.fork (leaf 0x18622c41803) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x103e003fe)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x16c6d129c)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1376674cc)) (leaf 0x1ea3646a895)) (.fork (leaf 0x1722644b889) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 26 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 34 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 38 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe35bf37c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x148689288)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11462126a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x2bb)) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xfedf625e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14c8e8)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x13e84c)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x12b8a6)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x155ea4290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x121e3c272)) (leaf 0x1c631c61883)) (.fork (leaf 0x19a2b44688b) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x109e0c264)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x176ee65ca)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x141852)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 14 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 43 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(start h 5 (by decide))⟩,(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 22 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 18 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 47 3 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 32 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd95ab248)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13de74282)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x10a60d418)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x152874)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf15db256)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1576a7290)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12363f272)) (leaf 0x1ca334628c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xe45c124e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x14968b288)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x114e22442)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x63e)) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xff5f73ec)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1656c3298)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x13365f27c)) (leaf 0x1e234466891)) (.fork (leaf 0x1aa2744a815) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 25 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 18 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 32 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 14 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 28 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(finish h)⟩,(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 22 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdf5b724c)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x142e7e4fa)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10fe18268)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15687c)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xf95eb25a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x15e6b5294)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13c848)) (leaf 0x1d232462889)) (.fork (leaf 0x1a228448889) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xea5cd252)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14f69728c)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11b62f26e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x112a23) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x105603262)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x14f8ee)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x13866927e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1b22644a889) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 13 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 27 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 20 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 16 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 30 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 38 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xdc5b1360)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1428d4)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10d613266)) (leaf 0x17e2e45b8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x154878)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xf55e3258)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x15aeae292)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x126e46274)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x12223c46889) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe75c7250)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14c691520)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x117e2826c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x20220438861) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x102dfe260)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1696cb29a)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13f8ce)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 12 5 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 26 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 19 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 33 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 23 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12781e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x146685286)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x111e1c436)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x18ff1862e)) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xfc5f13e0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12f65727a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1aa2644a893) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xeddd4254)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15369f28e)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11f637270)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x13623445883) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10760740c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x173ee02a0)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13ae6e4da)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13e2744d81b) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 27 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 21 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 17 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 39 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xdb5af24a)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13ee764ea)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1338b6)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x153876)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12c8a8)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x159eac292)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x125643274)) (leaf 0x1ca354648c5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xe65c5250)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1458da)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1368bc)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1308b0)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14d8ea)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x13466127c)) (leaf 0x1ae35469893)) (.fork (leaf 0x1ae27c4c897) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 40 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 15 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xe05b924c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x145683286)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x110e1a432)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x15787e)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xfb5ef3dc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14b866)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12ce52278)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1a626c49883) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12a8a4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14785e)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1388c0)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x15226444809) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x106605408)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x150870)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x139e6c280)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 13 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 42 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 27 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 21 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 35 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 24 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 39 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0xdd5b3364)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x141e7c4f6)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10e615266)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15587a)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xf75e725a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x14a864)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x128e4a276)) (leaf 0x1b232463889)) (.fork (leaf 0x14224446889) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x129822)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14d693524)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13783e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x14622c41803) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x103e00260)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x16bed029c)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13766727e)) (leaf 0x1b235462855)) (.fork (leaf 0x1422644b889) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(prev h 12 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 41 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 26 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 20 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 34 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 53 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 38 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe35bf24e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x147e88288)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x113e2043e)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x2b9)) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfe5f525e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14c868)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13165b27a)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x16a2744c895) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x12b826)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1488e0)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12163b272)) (leaf 0x19631c61883)) (.fork (leaf 0x15a2744688b) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x10960b414)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x176ee62a2)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x13be704de)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x17627c4d81b) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 14 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 43 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 28 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(start h 4 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 22 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 36 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 32 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 39 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12581a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e6754e8)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10ae0e41a)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x17a6ed2a4)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf25dd256)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x149862)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a8c4)) (leaf 0x1aa334648c5)) (.fork (leaf 0x19a2b44680d) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1288a0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x108159) (leaf 0x149e8c288)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x115623444)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021f43a86d) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1005f93f0)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x165ec4298)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x133e6027c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x111195) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 40 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 25 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 18 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 28 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdfdb824c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x144681286)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110619430)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1887092ac)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfadee25c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x15eeb6294)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12be50278)) (leaf 0x1d234464889)) (.fork (leaf 0x340580a012223846010) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xeb5cf252)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x15069928c)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11c63126e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x15224444809) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x105e04406)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x16fed829e)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x140850)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b22844c889) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 13 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 42 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 27 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 21 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 16 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 30 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xdcdb2362)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14167b284)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10de14266)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1816fb2a8)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12d82a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x15b6af292)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13b8c6)) (leaf 0x19231c62889)) (.fork (leaf 0x16224447889) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xe7dc8250)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14ce92522)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x118e2a26c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x20220430841) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1035ff260)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14e86c)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x136e6627e)) (leaf 0x1e635c69853)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 12 6 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 26 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 15 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 23 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xe2dbe24e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x144858)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x11361f26a)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x2b5)) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12f82e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1626bd296)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13065927a)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1aa2744a893) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xee5d53a8)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1546a128e)) (leaf 0x1f63cc718d3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x139842)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x19626c45883) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x108e0a264)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x151872)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13b66f4dc)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x17627c4d893) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 28 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(start h 2 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 36 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 17 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 39 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xdbdb035e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13f6774ec)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10ce12266)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x17def42a6)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf45e1258)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15a6ad292)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x125e44274)) (leaf 0x1ca33462845)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xe6dc6250)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14be9028a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11762726c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1025fd260)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x168eca29a)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x134e6227c)) (leaf 0x1e6354698c3)) (.fork (leaf 0x16e27c4b893) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 12 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 40 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 19 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 33 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 15 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 29 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 23 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xe0dba24c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xea15429845) (leaf 0x145e84286)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11161b434)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x18bf102ae)) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xfbdf03de)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x160eba296)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12de54278)) (leaf 0x19a3144684d)) (.fork (leaf 0x13a2644a893) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xed5d3254)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15269d28e)) (leaf 0x1ee3d4798b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11e635270)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1922a444809) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x106e0640a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x172ede2a0)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a66d4d8)) (leaf 0x1ee3646b897)) (.fork (leaf 0x13e2744d88b) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 13 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 27 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 21 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 50 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 17 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 46 3 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 31 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 24 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 39 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x12689c)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14267d4f8)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x134838)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x184f022aa)) (leaf 0xde1ac33863)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf85e925a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x15deb4294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129e4c276)) (leaf 0x1a232462889)) (.fork (leaf 0x1a224446889) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xe95cb252)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1468dc)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x11a62d26e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x14624c41803) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x131832)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x16ced229c)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x137e6827e)) (leaf 0x1ea3646a855)) (.fork (leaf 0x1b22644b889) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 34 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 16 3 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 30 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 38 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xe3dc024e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x148e8a288)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x114621440)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x2bd)) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xfedf63ea)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x164ec2298)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13e8cc)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xf05d9256)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1566a5290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12263d272)) (leaf 0x1a632c61883)) (.fork (leaf 0x15a2744888d) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x109e0c416)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1776e72a2)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1418d2)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11219b) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 14 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 43 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(start h 6 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 22 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 18 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 32 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 25 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b435e4d09850a341e19b830a9a0b0ce435186c299ff17fc67f4d038d96097c1258d01844608946254cf599ea179c67fc60318a133f621886bc99f71b0426786cd050a0bc41694cf98b8e172c6264cf784be1af267ac6c90bc630ec2f34cf38d9633bc678c21d0432312a677cca30d9533b6103820d189d33ae5998b429937326c4c14ce999362602673cc9b12fd339664d897c99c7326c4bd4c87990e2252670cc871125337e643889099bb321c4474cdb990e223263fcc7f110d336663f888499af31fc4414cd598fe2202669cc7f10fd31c6638886699a331c44324ccf98e2218a666cc7110c1332e638885e9993324442b4cc798fa200a662cc7d1001330e63e87fe998331f43fe4cbf99161fd265ecc890fbd32ee64487dc9907320c3e64cb999061f2a642cc850f7d31e664287bc991b1ebc6468c790f4132de646879c996b1aec2c94cb38d7611fa658c6b7078932be35d838e995b1ae403c4cab8d6a01c2654c6b90095329e13086ca994b1a541e08510994709641254ca185da1b3264fc4d508de12ca64ec45508ae1b7264dc97718b225e264cc1050d81325e35c8c7b01b13256259872b0961324e3ea87d718eb0f0c03786c898df1f941eb87e698e3216c62b885c98ff21ec43e8c7b98f611f436180d70d9931ee36080d50d9931de45288b498e7225c44c8c8181ee12743604c879112317c4454bdb908e211440e86ff103d32466488833108532466488bdb18fa201464587f7190e1f8c64187d3190231cc63b8c7b18fe31c46378b41167e1d8a637cc6f0ee131c6638877e98ff31fc3c44c7b98f61e5a63bcc770f4d31ce63987b6990332043e24bdb98fa322c6448c83190a206440d880910061fcc3fa87e70fbe1f343df8bdb18f231d43cf87a10f361e3c5ee878c97b71ebc5ed87aa992331f46458c89105e20c440e881f191e205440187f50fba1f5437a87d6991f207c40e88070dfa2022646cc8d0f16314c3c64c8d98ea1e3a5edc4370d7d31f63fc8c5d0ff5322e6448c870fc132266448c8b18fa31e463a87b10f661eac3cf87a10f361e3c5ed878c991732143e04c8999061f3a643cc87190a32043e14c8799061f42642c7b918b61eea641c7c718aa1f22640cc7318fa1ed2639cc7718e61e9263bcc7b18ee1e5263dcc7f18f61e1a63fcc7f19022cfc59e8760990331bc3b74c7f98e21df263ecc7318f21e8a639cc7718e61e4a63bcc7b18ee1e1263dcc7b18fa2cf459d875e98fb31bc3b64c7b98e21dea63ccc7318ea1e42639cc7718e61e0a63bcc7718f22cec59c875c98f331bc3b54c7798e21de263acc730f0231d463b8b37166a1d6263bcc6f0ecd31d6638877498e731cc63a8b39166e1d6a63acc6f0ed131ce3bb8c718d721dca637c6b50ec931b60048729001531ae0048727001531a600487250015319e004872300153196004871b0015318e00487150015318600286ed000d317e00286eb000d317600286e9000d316e00286e7000d316600086e50005315e00086e30005315600086e10005314e00086df0005314635d86b70db1313e35c86b50dad313635b86bb0da9312e35a86b90da53126358800a988f1ab40054c458cd6002a621c5a9000d31062d38006987f16940034c3d8b46001a61dc5a1000d30e62cf8006986f16740034c358b36001a619c599000d30c62cb8006985f16040014c2d8afe000a615c57d000530a62bd8002984f15e40014c258aea002a611c495000d30862498006983f12440034c1d891e001a60dc48d000d30662458006982f12240034c15890e001a609c485000d30462418006981f11940014c0d88c6000a605c3e9000d30261f38006980f0f940034c0587c6001a601c3e1000d30061ef800697ff0f740034bfd87b6001a5fdc3d9000d2fe61d5800297ef0ea40014bf5874a001a5f9c3a3000d2fc61d0800697df0e7c0034bed873a001a5f5c39b000d2fa61cc800697cf0e5c0034be5872a001a5f1c393000d2f861bb800297bf0dd40014bdd86e6000a5edc37100052f66003836f00092f5e003836d00092f56003836b00092f4e003836900092f46003836700092f3e003836500092f36001836100012f2e001835f00012f26001835d00012f1e001835b00012f16001835900012f0e004835700152f06004835500152efe004835300152ef6004835100152eee1a6800897730d240044bb7868e00225dac34300112ece1a0800897630cfc0044baf860200225d6c27700112eae13a8008975307a40024ba783ce00125d2c1e500092e8e0f18004974307840024b9f839e00025cec1cd00012e6e0e58000973307240004b97838e00225cac1c500112e4e0758004972303a40024b8f81ce00125c6c0e500092e2e0718004971303840024b8781be00125c2c0dd00092e0e05f80009703022c0024b7f811200125bec08700092dee042800496f3020c0024b77810200125bac05f00012dce02e800096e3016c0004b6f80b200125b6c05700092dae02a800496d3014c0024b6780a200125b2c04f00092d8e018800096c300bc0004b5f805a00025aec02b00012d6e0028029000d2d660028027000d2d5e0028025000d2d560028023000d2d4e0028021000d2d46002801f000d2d3e000801700052d36000801500052d2e000801300052d26000801100052d1e000800f00052d16000800d0005) (q (ReplayFast.packedGroup 6 0x29b45128b1b1ab626f45b689e713622d745aa89a31a7235fc5708201059a0b44366828b04f60a8c5dc81df15122ab454d82e31576265c23a847318ce04fc47a8aed045208bc19588f9146e26145828d2a9b071b0c0e0869f172a346c2fb81950a0e146428f84791ac135ce6b98d469b031b1c17682009a97352c35e4d738ac60654093814f1a321b0c23d84790d3e35cc28f4d2b921e34aa6bfc2ed0d9935f631883d71aae065c38781929aaf1af42ab83f11aae126464b8cfd0c3e18ac2eb8449088a35a433084ae9af70fb41d64cab99561b3a6bccc21183a12aa6bbc6c705ea0802695c9251a5535763168d5984961b2a64bc6bd1aae1b2c316824a99571afc01b86c5006a1af401c8b6116be32ac35f8b4516a20f5c656807f003a036c5b58b6116ba1b1c64b8d1099571b446a5cd351aae352c6a34c97992e1b2a699c6c51a6630fc2d94c13863e0c3a695cc69128a25044ab895512ce25944ba8973193633a44c989911342267c4d789ad137624f44dc89cf12a6272c49c89e312c6277c4a789f912e227d44b08ce7141e25bc4c78a2119ca2674519898b1356291c4cd89b714b226a44e38a69136a276c53b89c313e22a144eb8a0b152e27b450e8aa7140e28bc55b8a1914862b1c5158a5515a628fc5338adf14a229d45748a6515062bcc5398a9315022a8c5478ab3153e2b0c5588acf157e2b745668ae715b62bc45728b0115de2c2457e8d2a9a6730146994d118d820bd46884d6d95760af455e4d718c1e1b72634cb1318d22c5264bc6c1036a1b0c0de86c718a609cc64b8d710ba635b26b1cd630d7d30466088c13095531de17686cc9aeb142c2848c4c9a7f34fc36386bf07ae00d435e8c750072316c5b08b5f18a61b2c1398d750d9e2dac4648b61112e2da44228cc918e22d7c4038b5d0f5232346428c83197a32fc6638815006a207441586bd19261f6c3f88cc51022209c420885319a221e463f8c87114600e43cd8cb70f5a31e465c87d90fda330c4068823107a213c667887718ee229466c8ce1114222c446388db106620dc4258ccd10ea335c66f889f115a231446b88f30d7e31bc3f48cc11016208441a8849199621c466a8cdd113a22a446188d311de241c5aa8b6d07ae34fc36386cb04e62d145a88cad00fe007401b86c51a6a1b4463a807b003201cc655862d0496087c30f862b1ab2036c64b8d6b116e22f446788eb120624742b9895d126a08ac51b8231130a27fc57b8b2514ba188c50986f716060b941378a79144a29b45258bbb1656274c6ad89bd13ce268c4d88d5d05da1b326aecae104021b340ef89971a6217c455687550d3e1a8458a86c312162c2c388814b035e245c46f8195123e25a4499892d11ca158c09b81a7027225144a088ff129621a447a895912aa244c43688f912ce25944948cd3121e25d44b9893d19b6249464d8ce912a6226c49c89931322258c453894f1342267c4b888bb12c226bc4d68ce7119a25bc4dd89b9131e238c67289cf1396267447b898b13c6277c4d5890d133627e44fa89b7124626a45068a09138e24dc4da8a21143a276c4a689c3146628bc4f8895f13ae291c5218a0512da27b452c8a551432338c5018a6914ce28ac4c48a1714ee29d451f899914522a145418a51134e28f454c8a651366293c53989c114c62a044ea8a71152a27ac53f8aa914022a4455b8a15154a289c5598a3b159229345308a6f14fa2a345508ab1158a2b5456f8ae90d8a19845708b1b1ab62b2c16682d1159e09ec56e82e315ce319c57a8aed1ab935d66ab8d470ac6352c0ca86d10232049c361856f0d3e346428f8c151ae211ec6b9cd511a3635842fb4d518baa35426b8cc7b0d8e2dac5b08b5d0d82042417d86cc9adf1afc205841d087d35b66af8d189ad71b1c08181b504021b0c366869f03be17c264bc6c716da2dac5a98b6116ba2d1c36081b50d861a7c2f88c9705f61b3264bc6c10d8e042410081df192d35661eb80370d8a00d435e8b6b0072316c5b08b5d0aae0fc42b58cfd089211146ac8d65093235aa6b2c6c11aca042269fc6c70d7e0f5c01a86bd18ea00dc3628b6b0072316c5b08b5d16be1b2c69f82730aae0fc46ab8cfd0c3e188c316862b1a6a112422286c904961b4410f8d67093235ae6b48661095d35a626d84d51a6e346c6284d678d8234446b2c2f50d9d358e21c8737087535866058c509abf14142818c4c9abb2bfc5788b0915f634ae5888b071a55356e56b866915b1351e6a386bc9ab331ec0aa8d209aaf1af42ab83f108512fe65fc8c4c9aab127c6a9cc0d095935462e98c4c9a9f04343604d4d8d86148c3a3851a9a97158c09281949a9309243654d4788521cdc2134d459a4e1b326a1c2ed03be08026a0c24d0d9534fe0c98131032d34f62b18d129a7730246284d39895a1d042554d219a421b0a69bc69b0d3a1b7269ac6cb0c4618b4364821b049534ce61d8c509a6317e43a985f29a5f310c6284d2d8b1a1a3c3224cf599ea1b22695cb19161e2c8458b8d2996522c7c5988b27165e33aa693c6c71a4e1c5c0ff4d2784061b1a692c5010da1348e63483449a43140468c4d1f8d82034c1778c989a3b0e0426c84b49a3717c461a85f69a331b0c34f85189a2f034c1544d15834a04940cc4d1382320672688c1070d81343e35e806b034a02a2686c5f71a0a1b3413e83129a17) (ReplayFast.packedGroup 6 0x6e446f891d19a622dc4b4895d11d2336c45e88fd1136233c48c88a711ca24cc45d88f9128a233448a895711c624bc4b388f7128225d44888955193624ac4b28993127a25cc4d0895319d226bc4b18991137625c44cf89cf19ce26b44f1898f137227e44ce89cb141a26ac4ef8a21136e27d451989c71412276c50e89f1145e28145248a1914b228ac5348a4514ee29545428a67152e29d45538a83156e2a4c5638aa315a62acc56f8ac315d22b3c5798add15fe2b9c5848af116222bec6348b071955325e3638b5f16c200d435e8d3d1ace2dac46488a5112e2da44228cc918e2201c5ae87a9191a32146418cbd197e331c40a881d1056324c3ed87f1198a2044413884110a6334443c8c7f190e228c45a80390f3632dc3d68c7919721f643f68cc3101a208c41e884f199e21dc66c8ce1114222c446388db1aee1f943f48cc11016208441c884b199a21d466b8cdf113e22b446288d711e600dc3628b5513462db462d8c530932325c35f86310d9609c441988351092332c4388cd519ba227445488c311a623bc4838c3b183219a43678ca105a130ee36286610ad21af41f88d9518a2126469e89bd0d8a232469c84af09ae136c61d8d6f1a6634fc2258d691a5234da6b4c5fb08da354264bc6c716be2d8401a86bd1a7a359c5b588c9114a225c5b48845199231c44038b5d0f5232346428c83197a32fc6638815103a20ac64987db0fe2331440888271082214c668887918fe321c45188b500721e6c65b87ad18f232e43ec87ed19862034411883d109e333c43b8cd919c2228445888c711b635dc3f287e91982202c41088391096333443a8cd719be227c45688c511ae23cc01b86c51ab626f45aa89a316da316c3658a4b04e609c435f88331a96351c64b83f1106a2bdc30f86230c5a18ac2eb8cfd10921b245098a5d08921114665887119aa337444e88a91186234c47789070cc235a26cbc2cd0d9d36565fd8c03087d34a663586a70d5e19bc2a74c3b9a7a126425784d70d96356c398861f0c5a18ac69a8d5d0d92284c52e8a4b15ee087c6b44d9395d6319c5764d699b0a25ac4ff8b250ad225741f88b2b144a29b424c89d30d8e252c58d89e7136230642578c5109b635a45768d3707aa2c34485891b1b26130445b88bd119e23ac481891712661b3455682fd15c208040ef89970bf63594305860d18762af436e8a37130e1aa42a786cf15960b3427a850d04f618dc15382a511ea2a6c5448169195a23f40bb8913124224bc49489471286255c4aa896712ca25d44b98c9b19d2264c4c889a1133e26bc4d689bb1372273c4e589e313be27e44fa8a0d1412288450e8a33145e291c5218a5914aa29a45338a7714ea2a145418a9715262a9c5518ab715662b1c5618ad3159e2b7c56e8ae915ce2bcc5788aff15f62c245838b111a51364e69b86c70d9a364c36e860b0bf6077c6c086ce9b271aa43594d3d8aae158c69e8d918e2206526b2cc011a5d359e36386c116d62d845ae8d670e0635926c7cc510b0e17aa6c6c6810e921a1a6c5c6cb049a1c641244d8987ae1afa6c3ca0d144134a66348cab961e2c846558d289b0b29e46328a7a984f2c3c6554d2b850a0c2a6a2c5230d8535de6bb8b6d16ba35126b5c6c705ea07fa6bec5d71a9131a66348b18995731a458b4d778d7e18c401b86c50cc21b3c01c8d77006a1afc6558c5318b62d7c5b080370d8e35f436886cd05da0a141664d7d8d7a35f46b585691a5535ae1eb8d6b08e234e26bec6bd07ae35f46998c271a6134ae2b98c6e9b07360c21f4bb98d8a30f462085b29aff12e426184ae984f1af41eb8d7d0d8a34fc6288c03075e35bc63785731ad634e42368c4d184e30a42da4c6f832e1c3c0c94d6f8d7a155c1f8842a9a7f1b146188c330b6535f620284151afa360e39784409ad7100c209843e977709ec1664c19895e30642564cad96060cac5824d779aee1b3a6b9cc670db534ce6028d329aaf307c60d84aa9afb101420a843e9aef1afc3608b6d16d62d845ae8d770da21b1c17a86cd050a0b32699cd3318a135de31886c107ae314c3638d771a220bd436681df021231ec0aa86c30ade1a7c68c85f10ba6357a655c6bf006e1b1401a803916c22d7c6a586d10d9e1afc1eb8631195600dc36280350d7a00e45b08b5f18b6314c6be85731aae35cc62d8b5f16c200d401c80370d8a1afc1eb8cab0c621af45ae8b6d168a2d446568d7d0ae6355c5dd807d0036070c6ae85d71ad6360c62d8039006a1af401b86c50d7e0f5c655863116be2d745b08b6d1a7e2d145a88cad1afa2eec2b98d6f1aba175c5b588c9114a225c5b48845199231c440e8807192632ec65f8cc7102a20ac3d48c8d190a320c3ed87f1198a2044413884110a6334443c8c7f190e228c45a879b196e1eb463c8cb90fb21fb4661880d104620f44278ccf10ee336467088a11162231c46d8833106e212c666887519ae337c44f88ad118a235c4798c6f0fd233044058821106a2124665887119aa337444e88a91186234c47789071ad622dc45e88cf11d6240c48e895d00f600641728711029606bc0ac815b11be247c585890b11ca24c448b88ff125a244c49480370d8a00d435e862314262d7c6ae8a4b0c562c943168a5d0d92187c53d8661159625a448f8b6118b62d7c01a8039006e1b143638d57032a252c49a89d31656))) (q (ReplayFast.packedGroup 6 0x322c3f94cc5998a36cc6498cba9b6736ac3f74c938faa324c35e806d0fad36c63638997132a077c3664daf82ca1b0a6d6c91f030624826d5c7e51b121f9a6d4c845108e117422d8c5098630dfc25a4c37986e30c43214da7877614426abc6bd04c209646ab8d0a9b4b0fb41f78c4c9b472aec1608abc9b4319243a6864a9b3f1afc6008c09087536762f086c89b371b0c0668d769b331b4433e87510d0934a60b686c29ad31b3c17682d29a8715a421c4c0d84be1b12698c2270d95356e34983210da12ff635f843d17fa35762238c509a6b046c08e8c4a9ae70b6416f86da977310bc35e4cbf864605d40a04d4b85720aec6274c3b811e024c6254bfb8b8217146284cab8d92179c3a685e897fb1afc21e8bfd087132f667681f0992f178c3644d7782e205aa6aac173189d32be2ab855b0d7a09a403580a49aa7185c30d8c509a2313ac27486dc96c31a7c3668d1f0d852d76309860d18a12db65b68b5d16c2349c3664d57877a1b226bfc1ff0d8d32ce46788e49a9b247c0bb8920982317ec39a85f496c32d8460886d10d8e1b34690c6cf050a0bb46cb4b5f8bd61b2269ec6cf050a351e1778d96982330446a38d3d0d8600dc36280350d7a00e45b08b5f0d7e15b41ea86c30d3e11e428c851b1a42141c60d81950ac6198469c4c11806e1b143308d3d0d861afc1ea8d470ada1a7c3188c53182217dc62d8d1b18a2302c28f85071a9a00d435e844516be2d8401c8d63087e0fc46598d7e98231b0c34f85d31aa2357c23d85189967158c0ca4d47806e1b145b086c11a8e19a436782d105ea1b1a6a3cd3d16d62d845af8b5d006a00e462d8c531a8e1afc36086c30d7a1a7c1ea8cb30ac606540cb81270ade146463d81090d8e0bec3664cb38d860f5434f86c1196630446ab8d4d0a3a06f4283819299671b043638cb3037a34443674cb38d860f5431886bd19661b0c34f85d31aa2357c6a98518996732cc2408363072232bc6b14cb38d861a7c68d85f718a2302c6a6851f18f6140c6594d53981e354a6a3cd3d0d86140401a86bd0aae00e462d8c530d3e1afc31883f10ace0f546a38519087e11146288d1b1aaa35426a3c6c31822355c2904d67893e11b42334d3d806e1b1433080350d7a2d7c5b08d3d1ace00e469c84710d96351c5af8b5d1aee325c35f86310d8e2d8401a86bd1a7a359c01c803716da316c5aa8c5304e209bc65e8cab098a12f42574cab9a7a32ac69c86cd0d8e0bf410081df1ac62fec6288c3b1a66352c25784d709b632fc34e869b177132fe2fd846d1aa132f65b588c9114a2d8444b8b69108a33246388b5f100e2d743d48c8d190a320c65e8cbf198e205401a881d10561af464987db0fe2331440888271082214c668887918fe321c45188b500721e6c65b87ad18f232e43ec87ed19862034411883d109e333c43b8cd919c2228445888c711b635dc3f287e91982202c41088391096333443a8cd719be227c45688c511ae23cc41988351092332c4388cd519ba227445488c311a623bc48386bf006e2d545b68c5b18a635cc2b98c6e9ae7268c35e88c9137a1b143668d3d1a7231d43638d730d9a2b8c5958d3d1a722894536894b114a1cc4202862d0c5634d46ae86c91426365452e8b2514962bdc10f8c5113fe356a6b9cd331a9612bc26b84db1ae61af469e8d3f1a62303434e869b177130362fd8d51181a31bc0da8d43099935ce6288bfb077a0eec69886c903be31bc23a8119040206bc0ca82e9034e1b6c1918d72995b32b43674c3b880a105421e4cab897e131c2574d7382ea04fa6a1c435086e10aa5dccbb90d8a1b3c5dd82ed059a162431b85b30c9a16f434586dc9a9734cc3638d3d0d8a125c3a086cf177635441768d81059a077c15382a50c6e17e42fd8bfb07aa31bc08c8c5102d206bc5dc858902ee16ac32685bf0b7a1a2c69b84490aed351e64b86bf0c621b1c6b380370d8a1b2c138826f1a8e19845b08b5f006a1af401c8d3d08e234e26a3cb6b119222945b0889716d221146648c7116be201c5ae87a9191a32146418cbd197e331c40a8035103a20ac35e8c930fb61fc46628811104e21044298cd110f231fc64388a3116a00e43cd8cb70f5a31e465c87d90fda330c4068823107a213c667887719b2338445088b1118e236c6bb87e50fd2330440588211072212c666887519ae337c44f88ad118a235c4798833106a2124665887119aa337444e88a91186234c4778907006e1b1435f89bd16da2d544d18c5b0cc21af469e8d470c461b243658d5d043e18ac30f8d4b079611146a186230d921b2c6ae821f0c56187c3638d3d0e821b3c36682ed1b020b340ef82a7054a17e42f88c0b0d3e31bc08c81af037206540b48577034e05d46b98d369a8712bc26b84db1a6e17c436386cf1a861b326a5c6bd1a7a34e45958d470c461b243658d5d043e27fc5128a4b0c562c943168a5d1426352c57b8a6d0d8e252c4528c5119561b3417e8ae11ab532ae62886bd1a7a34e45958d470c461b243658d5d043e27fc5128a4b0c562c943168a5d1426352c57b8a6d129622945718d5b0d9932b6166871d05a12eee36782ed1775356e6c28d93126a274c3638b1b1ab6279c44b89b10d9e2b2c1768d81059a077c15282a304f618dc4cb8aad16162aec54d8a8908e611d42c488f510d2261c6378119195a240443681b5035e) (q (ReplayFast.packedGroup 6 0x24c275bc91d1265334647889049b7f36fc46e4cc3906e336a667cccf1986203a667c80b104933ae58e8cea99b32c6c6754ce1963a2c82642cb1b16413ad675a88c49b7f3ad46df88c699bb33744564eb59d6a32146708cd9199e334443b4eb599ba22ca759ccdd115d33ae58f8cea98d32c446344db5960236d2758caff1b6937be57e8dee9d5f2bec6f74d9395aa364a756cad31b2536f65688dbc9b732b3c6de4cb7959a32da63cca6918f132e65338cb89b0b29946c28db914e536166c28a809d5727546d8cddb138133364c98ccc99ab264466a4cd7931e335a6ddc98b19bd376e6718ddb1b7626246d889989b7736ec4d34ddb936226ca64dc957193533a64aa8ce899cf254c6734c63929e3392671cea919c6318c4a68ddb12bd318e631896c9d5324dc753c9231d4b2434751c8f71d43238c74fc8cd199722ec669cc73114d336e4258daa98e736dc6398cdb19a621b44248cca98e731cc44d4db7906a32ee405882099831e6c6604db38f323302675cceb1b6632ec5944db39b662cc2675cceb1b6e32ec5934db79b662cba6c9cd9315d236dc56f4d939b262bca6decdbd15ce36dc56e4dbd9b262bc265bccb715ca36dc56d4cb79b262bba63ccc791b7229da63ccd85150932e665c8db914e932e66c28a829927324c6dc8a709927361453f4ccd999a324c6d889a0992736ec4d74ccd936226ea66accd5199a36c44cf4ccd9b7626b266ac9b11371335e66b8cd51b62267266acdbb1355335e4d889b699bf337c66b8db11335335e6dd89a899bf26c44da4c9b9936337c6ed896699bf318c4ba4ce999d2337c6ed896499bf318c4b94ce799ce337c6ed896299bf318c4b84ce599ca337c6ed896099bf318c4b74cdd99ba337c667887319ad3376639889e9b5736ac66e8cd5199a21ba6d5cc73113933066608dab192632e463c8cb71b793a761c28c830d793a6e14586cc9d332b846e88ae29d2f297c6538a5c9d2b18c435f4de784b6379a749c25b0d921a3c6f34e9198aa0ecc1d64c3189b230c26bbc6c3019235da747cc551af53a36366869f0d42345c3614d13834a344a684cd090da13a2e16686ce98db0bcc6368271069d33f635e842b0e6233f2744c1950e0e0662635c25d18d60b7c1a54e8786221b426cacd950d7d3a1662e808c9d07133c3604e8189a61b0273fc30b0da139f615486cc9cf714843614e798a3a1b0a73bc51f0d8539d628d86c29ce713443604e7184761b22737cc670cd939b6635834a9cd702a435e4e69849e1b2a733c4290d79399621386bc9cc710ac35e4e6198ba0faa72fc5e90d9139762f286c89cb7362435c80769cb331640e84e578bce1b2272acc5b074d394e2dd86c49ca3315c0604e4f847a1b22632cc6504f1393662a80609c9702b435e4e49814a1af2723c0a70d79391605586bc9c87314c0194e4185561b3271fc2b30d9938f615886cc9c770abc3664e3998be03b271bc2cf0d9d38d616886ce9c67315c2334e3182d21b0a717c1670d8538b60b586c29c5707dc3624e2983ea1b12713c2d30d9d38962d986c49c4716d43624e2198d61aba70fc5b90d89387610286c69c3707f43634e198d021b4270bc6850da1385633e86d09c271a1c3684e118d061b42707c67f0da1383618686d09c1710fc35f4e0998aa0eb2703c4430d7d381621c86be9c07110435f4e0188761afa6ffc43d0d7d37f6636834e9b8319846ad8644990700fc1c386c4999f333c641884f10a22f6c6e08c83109e2114423844d0d7d370635e8833106e208c6e08dfb900e202404c86ca990720cc6414b5d946e2d7451c4df984ca35026b7c6bd070635ba6fbc8c909ba232a6facc8b071a04042694df398da0d3a6f8c6150c321b726decdbd0f59320e641883a9b6b36d45844def9b6a2c1a649cc930fb136ae6d587e89bdb1b242c686250bc537ae2db86c49bd3050438081449bcf1b2412f82650d8a16342f54de593ce083c4f44de3923e14ac4904de1946e181451c4ddf8d8215a41c484d29bbb31846274ddb92ba322c4ad4dd9925a24bc48f892112261c4c4854dd78a321b0a6eac6cb04921bec1274dd383e61b126e8c2f70d8d373e06982b09b9b1b140fb86ef03e5372e367828905de0b326e4c10b0d81371e30085fd0db937162e485cd1a0f341c3684dc38d7a02b437780a899931b0c0b7816a991f1b2c129826f049d31f636183d51a31322e0dc86c30ade1afa644c2730d7e32461ea8438998b1b145f58bf30b65331e11f86050d9131c61c68c7f84021b1a643c2ad0d9932364f3821713d136fe6df8c8d190e31fc668887918e2331c6628c911912322c63e885710b2323c6648809100e211c42287d50fae027c20086bc99931f743fa8cc91012211c3f384330d7d332640187ef1002205c4158833107d3316662881119922f6c4134cc799922f6c663882b1082324442c4c8d98e6228a6dfc8a51169321663988a099a333446428c83108236fc663882c990b215464188331075320e6df8829104e323c6e0ccc3101936fe6618cc51025330e6618dbf1b82320c6428dbd1919370664987da9b7f36ac3f54dbd8d8e36f435f87ab071a1ea26dec6c10f5601243d44c6392d2318c4b54dbb934631844d24db98d7e29ac3188a6c9b6f2b5c3328ad89b6b2c146ad8b0299772c8c6358b249b672cac6368b2c998f331440b8cc71b56) (ReplayFast.packedGroup 6 0x112c36e4f878e622d7a7c2cc3f187239726facb6d0082390a5fbc2ef05a93a3e1e78e8e9ca719842398d3897df075472c4e238d82011c36082fb01a603cc64c4e5983ba3962726ce4d0c5a09ac3624e4d8c521b226b1c6bf07aa358a6f6c31506253d66228844f0db93d6e36084d508f23a0279cc6cb012e35240d286cb012e356412d86c91e721a3c36786cb012e3d6c3638d5904be1b1412d826304e209bc7ac8d571d2a3ce46f686cf032a03f407d81991e3239326f6c097032a03f464080fb0332097c3628ef304b61b2435f86c11d2619842c68bb11bda17fc3018e2317de394c0368c8306fa31447258c5f09aa11c469686431de2305c3668c5507a22fdc6fa8c4b1c16077405c80b31b023e0e1088c4e9c9b1b3c6508e2705ae1b6c3668f370662321c71f815503ba312c72680651bd93e0619b83129eff13542378c9f0e5a12d270fc2d70db5355e0da8d569eb33a5436786cb012e3ce436186c71ab2097c12d86bf0d920f547ac86cd17e60bb470f8e269efb13546284f7b8d3e0f542f84f7995622afa7bbc8c9022a232a6d5c91f0a5e24825edcdf711723aaa667cccf17b636aa7bacc83070639227b9c9f11ee3271c4ed4f6f9192139c4654f6d9576196c55e4b699cd62da47244c0b98161b0a643c6cd190e1c5c71e4f6b8c060f2c2fb4f69953e2ac27b3c53118a13d6674a8f590d7d3d966428cd89ec7232427088ca9ec323d447e4f5f863a0c4a7aec91f0a6224826a9ca371aa628e260ace77182a375a602cb5f180a325a7adc6c71eb6046436580971ab2097c12d86c90d861b3c6ea8e950d7e0f543668bf305da387c7134f5b8d96025c6ac825b0d923ce46ea8e950d7e04647acc6c31e921a7c1ea8bdc9eaf04a40958c4a9eab04840918c4a9c3f1b141c086691c3d3d4e5098a189ea3232426f88ca9e9f26142c789869e9b0cf43664f4b94ba3bcc52f4c0b879a17dc6058e769e6f0adc79b4f498d3e0f5463e8c151ced3d1e42388451e8b02cc05c8c4e9e8738cc6264f41943a3cfe5178a429bd7261478a89869aaf03d40c94cb185da389a65dcbeb17c638025eeccff0bed2eae12d8d589e731b2c04b8f3904be356279cc6c51e723c9436486d1024a38342c686cb012e356c3308d591de637b46f38bab1c462ec4036860317ee2f741fe8cbb19612fb62568bed09653ce636580970d8e35643628ef31e72355c6ea86bf0d9a341c36183d51bd53cf639d84ae9e7703d43604f398da204b43618f3907aa1afa79ccd570d8a1b2c04b86c71ab23bcc6f58dd4998f331c6274deb9d2a1afc3628bf30d9e3c7436083891c021b345f582ed1bd619a47134f37856a1b6a5f9cbe917e6380265dccbb07fd3cd62948c509aaf1b2c04b8d5904b61b2c04b8d571d2a35226abc6c90da21afc0928e7f1a0a355c68386cc9e67125c24d8c4c9e6323f44894e1f9bd61d2c70f4f2f87723822796c6cf05de3c8a795c37d096134ee35f83d50bee346c69d8e0a983b191460e864c9cf7308c60b8e7a9e53381c39a8dfe97df388c5f78e529b1f1b2467a8cff077e363a6abc6c307aa355a793c6bf088a0f2c7054f258da20494790c31f1c193c7678e86ce97631b141c186611c453c7e35e862307061af41e0855f1ccd2eae36386cb012e37546ac8bab04e2096c1318f1f1cfe38345d88f211d12068c36d82eb1e471b3c07a8d969e433c7c73f86d11a0a1b243678f210d821afc74a83d51912382c2fb8be519fe11e46eb8d090d993c863618d090d993c7e09286d09aaf1b0c2fb8d571ced3c6e78d82d7062a1b6a78ec0f505ea365a78dc58d08e6370278cc1a3035e06626abc52719fd3c4e2ab8f1299ef33dc12f84451aad3c5e048809518953c562c881d90d913c4e24c854e9e2302f405d86da9e1f12942518c4c9e1b06d40cf4f0b9a7a1b02784c4a1093e3132783cc8b1b123812685c6bd077a11146854c3d8c9630f43224efd85ba3bf2782c1ab0db53a461e48e909e073a6c14286911c1d31d663a86bc9e030c7c6ad8e0e9dff025477b4efd9c6e1c247134efb8ace1b0a77cc31b06253bde01d80f91c853bd61fb8e089de709b431286c89de318cc31a8c4c9ddf0b74367827b1ad13bb62e08eeb841e1b12774ca9d155d324e5458a6319253b9e51e8a4e9dcb285c5164ee3942e28a2770c9ed14053b7e6ed89d69dbb270c4eb4dbb93862772631cc631b7536d6492893898e7249449f4ea19d3e243a754c8f9121d338e47c89149997332c4724cdb99b6230a66fc8a91185339666d88bc9d5722a445e4db19b623aac4f74db19bb636c44ec4ddb9bb6339466f8ce31319376e6ed89c499cb3a9c6728ea912a13a9e7528ea712753a967518ea5124d3a8e74f8ea312213a7e74f8ea111f53a7e6658e9f11cd332e6698ccb11a1334e66d8cd3117d336e66d8c73115535ee2ea83b518aa13ec1e88d7a9acf315c31a85091acd32ee35283c69b6f1aac2304cc385fe0132667cccf198536ae66788371b5636dc4264cdb999e336c65d88389b27364c6da4ead9d5a36d2758cd931d613b6e7568eb09db32adc5644ed795722b1a76acab7158d3b4e54b8aa89da32a5c5534ecf94b231e2766ca3514913b2e5198a489d9328d45234ec79466291a762ca0d14453b0e4f189f89d8327944fd4ebf999a273a64dc94519353af64a38c9a9d7724744984eb99236)))) (q (q (ReplayFast.packedGroup 6 0x41e610d8baaa0ef114c22c8c50a0eb025c6c54b97827a2e5c09f507387aa402277dcc8b033e31bc08c8efaa0e30f545f2506f84a2098c12b86da9a5713bc27a84f70d861b4419b821b1a55345e36683371a2d32c61428cb0a0db0fdc1fc8c4c96ef0edc7044b7d8be21d3c2f94b7b96f62df45bb8e84a0d703d40cf4d919b22065a834cca70d893c3608c8f0ca0cf159c1f88e0aa0cb0fc42a74d718c0e35c2831c4d508e212ca830ce951a813fa67f486bea0bf162c756505d84ba1b6a82dc1a5012e06525d8c6c50b062ec25dcc6bd077a11145dc5059850e0a248194ccd82861bdc0a24cd7923e05fc4904e67864e39b275bc0631fad3aee75d8eb7123e248448b890b0e262422601c6910c89398e7318c031ccd3f860d28125033d402e6ad868f20153c6e3688e0f0e8e384a5dbcbb71e353a5e74b8fe098f331e47f04ed198f23b42673cce719ad3b4e75a88d89fc33f847694deb9fc22a926c2cd85147a294a66accd51bd633344e8505799aa27327f1ccd5139536166c28fe29973295c65c5033813640ca82ac3f30d7d414e351833d0d8541460d685630d79413e1fd86bea09b0a24366504b834a025c07a8f0c97df08645f74fdb8d3e1b0c7a68fda9f972f447e54f499e921b0a785c49919023c2a824c4f307723bd277ecefd0d9d3e166e882d29b9f1b3419b8dce9f0f1af412d8d0ea00f0a34803500395762af46d190029caf395c3644c3998721b2461f8f871f093bbe77786ce99bf36cc66f4f9f9f3e1b0a823c69f1c21411671a82e70db5410e14390418512312a81fc68f0da140f67788e189cb30a1c72c503b94aa32e281cc0471c8540de0d381a10db540d62e4869f0bed40ce04e8c4aa0631724368502f8b1a2ec2816ce971da140ae80c8f4f0db5407e80f8de10d913fa67f4838d0d812dde5bb8b79028140a635e80691b85409e51f90259fc629446c24b818ca62af25becb7d170205025bdcb7b16fe05027bec4d91ef9408e17786cca04313fc27e8c4c98433084628501f946e090c51c501d96b22d5c7a386bd1f721afa7d9cfb31b71406e34b8e209e9f279c7a789e8a03327a44f382130d8d3d3e10a86c69dcf3b9c7a74fff8d8203d47ff4e799cee1cfc73c4f379e6e02c405b8d4aa02f1b0c4848de3202b244c4944faf87063eba809c32900d6051a6aac1711aa9404610d831f062538f673e8ba31c79403e2388644a01b025c7de4e738d82135423c8e72a0171b4419b811f1d0d40263618be5182a34ea68cc6c307a6141468c50078442074c72c4c3b81fa2d1401d8c3a9c3f0b6c70f4dd9925e37644848912a00b046465f4d839b061afa61dcc4b1876390a6d5cdab1eba3142801c2c50db53f4e48f8fd312413f9e7f386cca0033f845514fff85ea32627fec0a3014204f27fdc37b09593fe61de8c509fef1b341778e3c9feb0b1c3664ff388ea190a78acf150b1e1b126ebc5671bad31d60368c749fe33e3462d8c4e9fdf191c39e864c997b00f465e86c497f3033c73e4c2d807a313a7c5cc4d1de23e2a5f0cbe1185a2fe27f6c6cb04b6087c6ac4d5d888a35725c5c13d171605027f5c6651c693fa602486c69fcf077c3634ddb9066333a759c31d1f01324e3658cf117553b3e18f8e709d5b1b247c38e5c9d333a647564e979d2e3b3a7a7cf4f1d2e324a65bce99196d361674b8d849b6736cc7594c639bd6318a660cdb31bd633046ed89dc99af37ac66b4ea59b663304752893e99ab37ac66a4ebf9bd63afa66ecdb319b9336e6608db319b53ad66d98eb49dbf33046d98deb1dbd3a866d98cc11d413a8e6d98cc11d4536c66608db31bd636c45014ce5998236cc6724ea79b6633047534fe5998236cc7528938999736cc6608cca99a736cc6608cd2999f36cc6608cce9d3f36cc6608e9f122933467cb8cd09db73a6476d4d939d32364a758ce991d6136f674c8dbc9b733a646dc4ed39e9e3b4a768cf4f1da132e674b8cb898f33a5c52d8c789fc73d3c5474fe19e9e2a4a7efc0d11ca13f7607780f318953f6e3668fd981a638b27ebc0fb01fa312a7eacd4d12593f2e35f8bd307122ff2618cc3106fe13647e54fd38a6a14cc6284fd19c8a319436d4e579cba1d2c72b4fcf8b9e17446264ba5974a313a7e6c4b51f971cf42574fc98d9e0bd407c8d969f8f247c0c089209f8b077c2fd4fc38d8a083401e8e289f831b44280869f1c293efe1e685f49f7b06947444fbb84921b2a7dcc847089a21126fdc807101237ec1f986bc9f6f11d423981449b7f3bc46df8c4c9f6b03d40da819a9f672b145568ab09f630dec7d7c55f09593eb655d8f8d15793eae6608db319a632cc6658df7117138de71b871f1c693916104820b0db5391e35e8e470de639127d4c06902e605127d3c6c1036a034c6e44fa59bca276c7d1c9bd138d3e864f889f31bca26f476e4f9f9cea1d146eb4f9d812e06947444f9b85921b327a5c55700d61af26dfc68f0b0a19127cbcdb3114a3e5c6df4f4f8d9e2a1c74d8a889b6721a423a886a9d333a643674cc199823a746d94deb9bd63d3c3624e9794be29747cc8e971e961b127ccce4d0d793e5e66e8eb49f2b0bb416a4f9397f6349a7c8c2ed1cf93e3e365809717552db60218b6d1c853e3632d865918a13e2e2c18644986730fc61985f297e32f9c5f88e0097572eac3654be59c162f947024f898892) (q (ReplayFast.packedGroup 6 0x3c44422515d9bde32dc55f8ac11ada456e54d8ee8a2b326f48aa512d91ea23f4671912ca2af28c452151559b7643744e98edc98c723d475190bd21aa3f9272fc7331cbd3b1619683171d0d33566ad8eaca1a32f545e78ff896ef0fd45bb4dad923e24846d690d0a14b429455f4ff195763fc455e4c69919231a44654e8387123a0a61dc12520b541ee5e6850320f52d1e5a48b4718753af675e8cd49937326c66a4ebf9d7a3afa670cc9b1d7d43368668ce0990b433464250d7a1ae3b12869d0d7143d436e86b8a1c9da73b4c86d4ce9928633a286cc8d521b142ce6c590b299f7424467d513fa27e1b428a9d1530d95438687086c8a1f343e435e5109a2121b2283cd0790d9532c665886cea0eb41d4365509da13a1b3a833d0670d7d412e08c904a97df09fc5f74cb59fce32d288bd11721a5425684a90d29b6b36d46315137908e211489b8f46a2a7086c12d8d589baf1b0c1ea8dd6a2a30c74706514f94862894517514d8ace2f9280dc62720353f967f28c62a29704d471651499b5e2de47165147925231ca88bd1172129339e5128a2a9f971afc5e98fca9d4b3a946734bdf97be31328a2c25b19e235625fec3cb1cc13b8635f8d5d1dc22ff28a1c6031cbd45066598ce2994f329c1348caa9b6b3a846a68db4a27f420484f4f659b7232dc7b2513d87a2360a7a0d0d71e8240ea86ec9f321b9445e89c89289ee73dcc88b5121908e21148908f46a277317c84751399bc6242a899d13318c544de63090769bbb36a476f4fd3923e24847e9817b02f2377289acdeb156544ce6138db4a26326fc36286c713a6379487f512f93b6448a896d0d31a9a24a2895c0b51e6d332636181b3199144a64a08ce8a24f2aec84d8abca24b234c86c512393e24372890cc5f20ed447e7558cb29c5f1c3471750cb996623fa613ccb31d5137be6f78c26a17f42fc865511d9392276a88dca2b223327c488bd0dd143144564f3821113d13e867d090dca1c31a3c8704daba18e31846d550d391fe434a889cc611b51434e48490171226434a888ca2b204d443e49e8ce6a21b32cc47f8912a217207435e86bf10663ee47504ca99fd232a2753cea718c544262c6868f18093c1e55d8f071579441e26a847109613a461fb8e90a20b2e4c55d5103a1fe3b8a824cc4d07a2412276fcedf1b62432c880cde5137939b61318e6ca1ff3b7486550fd8c06395a87dc193172a065287cc37f088e33f287bc1b50d8543d674a8dd4a1e706c40d0819aa1e3357467e50ef8b1a36727dfc6031f7d2dde27f8b76a1db13641bf84ae9ee7274c36386c5137e37947b94e4d9c9a35625bbc3d316ed43ae67f83bd195543a61f886bea1cf39346a050e5835e067a871c3b707a23bd27b2cd931bde3d927d0c9d30d8e27244ed8fa09d1f0edc74750e18b1a325a86fd05f1ff131a626f84e118a133067a683371c25431e48f90c712413f2e6ae8fcb07123b8639a8e069e431b4410d8f209f5731746284ded865e37b26fdcedf21953d968668c271ec93abe7578c26a18b43146fd8faaa197432c7704eb5a18a37ec75a8cc09d4b37ec8628ea49d8b432c7624d87a196361a66dcdfb19b53b7e6fd90c51dbd3a866fd90c51d413a8e6fd90c51d4533966fd8ce49d4f37ec8628ea69fcb37ec8628fe4999737ec8628cca99a737ec6694ccf9bf6333a659d0c519653a7e8628dfb1d3d33468628cd09f2f43147cb88f1120d43368668c68984f433461350dda196281286dd0c511d9436686288e8a1af432c5044f358a4e3cd26d8d0c5219637ec4e98db0a1ab35344844f07a13631747c64d9b8d86033436181711b363c1c71850d3925623d475450d182fa1b6a639cc7319cd433e1c58e80a19b1b3458590531619432e36589fd219627f42e689fea1971b2410f89fe9bb324646ec50c987e21afa863c18102fe313a862c8df024e23827eac6c31216245c7ea50c38d96025c12f8d589ddb279c77689e89de73bcc36250a5956228fc85250c1a0022aca85fcedd217b36d46314c439886304285dd0911c6934c66988d48a173393473450b79bf61afc4198fb919a534a66aa8d289bb7376c6fdcdfb0d7d425647f8913212942d67f189dea1671b246a08d490c4a175c5af50b181ea3c32857cc7500d63972856ce9d1f9942ae365826f04ae350282ec25520b942a667389291279429e5c78c4ea14b409454f4ce79d6a339a631ceb518c533a675a8ce89d7b3ad475e4c9b9d6a326a76fceb51dbd36c675a8db0a1471a247c450a1812e1af25bac1b503252dc65b88b751b5d427e36886950b92386284ec2f519593d864968dd91bc63d8284dcff51f36313a74dce9b0d9d426684882dd1b413ed67da86f91aad425e46484ed119542566a689289fe33e6c7f84c2197da308425950938bba1764321509185c2198c362508f93ce27a46468f82a11b2d3c5a48d010d9534666458d189c6712d439684b2a10f421c7194ff99ff21b22845cc6118a13fc67fa8ff0a1132e1c71f4cf587a238127fccff919e9417e36485ff20bd3e467c886cca10f1b3463d8f90a10b1354258507b978e2f2c24b846d08f641ea841c17502de1b6a840c4f909f6313283fc9e717f627a2685c6c1036a03d468f4bb98d7a2ee43958d0a9d6b252c82889489da73b4c75a907d11813ad675a88d6a0fb232446588b90e1622da83dcef11e85) (ReplayFast.packedGroup 6 0x18e48df4cc18d7a1b2c5b986d10d1e17246ba904720961b0a716c3311c593fde6c38ec6a037197c80d4ba188ea04fa5b9cf1d050a1b326e6c2d904163732620cb4b169e31028decbe51a7531061489194a1c71afc87186bd0aae0fc462091bd050a1b328dec2f5237931063688c411d363c72871d0e30da21b2c3478d750b92411c82586c29c43156471050e38d9a0a147964d759aea1b2a662cf6f212e31428c9c55308e612ca646c3bf22d945568919155222a323486390bc9aeb35d407a909c9aeb1b346ba91930da233142eb87490d521a9c3478f1d1d363864829869b0d3e1afc36180d305122e7c74d86bd0aae175c17a90e316e63fac71a8ba119e2087462980471fee06d482c8cc1021e42b47214ba185ea3fac35e855707e243e474d8c410d861a3c8d2905f174219842c6918e9743463c2c28f09036a2e8482c8e9d06f631346b3846d2132325461084bb177233dc68f904121cd42b626e90ac9fef1af41f8868f0aae127c7fb8f08a08307e47144b738d8603e48c68d35036a2dcc6d74d75a3261b4466285d71e3a3a6c3a4868f1c321a7c82586c2a37f2af4783863d17d943a626c84b0998b3c7466291930da21d2435486a70d9a1af435f86d10aae43a474d827b188243e434782f50b92438c70c869b237e3204250849f1e123fac7fb51bf8b921afc13d868f1d3643a42ab82f520b246fc07a8fea9fef36fc2c2847109523fbc8788b9919f946fe6ac8e4d19de33dc82f8ff908e230846d04c418d8a16346204cc5a3261b443a491a51e3a331413d86cc998b3a6c6ea8e950d7e1b442e4868f1c321b341448e591e2e356412f82651d261b142f786610b1a403c67f8381198a38945f48e029a7f1a546c74d118c023442817c6c50c4640bc36251b3a122389a8c9cf1d050a1b325d0c6bd07e2155c60c90f09d1b0f5436150f18d7a155c87851b98cc211cc6964c418d7a1b14620838319f92dee6aa8b7b189d380e70187391c0141962ab9064a35f198423686351a59411e3688501208d46968d28541235d46968d78499094232048d286d10b9246e42a591aea37346e47464b998c9e3e228dcce9b23713a3636885c905ea1a3c7088e0f0d9a1a7c74690531de21b0c5cc8ba118aa06d48c9811b198146be8d78293236546be8d291af1a7e1af48df8ff723653fee07a82d49983463462580471a3d3fde2ab86d10b920a6434786cd01a63fdc8298cc11c2218cc31f86411ff635d28d9c6bf235e46948df86cd01a61b443478d3f0d7a155c8d985c91e2a0bd41f886cb21f206d46368f1d1d363f047098e0f1982049c6648d771c5a05cc0ba8ced20822dc45d38d55008a03d4835810f1fd6069c0898b6f231e1b6c82e823918c941065cd82f520824634023810f16c2137485690591c8535be0888c4e98cb09bc6324ba7974e35ba8dfcd3f236646bc8df82931df946fe3668f1d1d360a248df86bf168a4694368868f0b921d2470c8f4d0d3e1b3406986bd0aae3c5417a83f121f206d45b88cf3231e03d47f551bf85122e6c36582f5208246340238e3503da40cc7214d3f9a7e1b2a820cb9b208134fe82591ae9c4318847104bf5858a0b0436d4d118bfa33fc1c08d109adf2e847204c45a04a446c51f51b3a366469478a82f5188a35bc35f4c458d8a46cc35e86230aae0e0c8d286d10b923c5417a91ab1c4a30642578c4517ea33fc7108d3f0d7d46f607a8d96a377188c2e48d2d0d1e11c48b78c509adf3a6c36286bd0c461b446b78c4101ea32b2620c6c50706188c34786611fde403c7128c411ab934fe36286bd070635bc224844b1aba34dc69f8c109c431a9c3468e20a36746cc8d751b98d1e383a8dbc6db210606a40a051b584662eaa8d9d04b0d9531b619d81bf18d946c65c6813aa35f1b0c8d286d10a021a7c2e4868f0d9a386474d8f2ca35b3a548044f798d9a2ab46b68f78a35742447134e5f9b1e33fc72f504999f241228c6c0f9231946a64528bdaa34f2b2c6dc4d119a2212ba5c0cb811575469678e82850d99468e1388d40a34332ec5f884b0a33f11c460b864296f701a45bd4c17982e308c73a4e059fd238128cec6c3066e034c6d74fd98d860cdc7ec501591fa40548874bdb99be44945ed90d8a337159c64851998cca389a8cbcc811b2d465617a8fc9231a365a8c9c6c301a638b468f80451aa946465ea8bd908e23084321518f9d5a403c67f518d81e2312a8c5c0471dfd46264948ce8a30f07bc6ac51679fc6459a8c2c3d51ced37466e886cea30727d486b5181903a1af435f883322163ee48bfd0bd1bc6318a8becc631d42378c85e517b88f633e28bcd08f18ba41fa8bbc3891ac545d68ba8ff8a25f1b1c4e98de5225d45d62c38eac99d71b44278909e9cdb0c9473650cda19a33aa808c11f202145ce34c90fca27331cc89c8ea4a1fb0efc87e4fcb97a23f2a65cca3f197145c682b89de9e8327d47a04f43948232e289dd13b20fd307e60f8c509e1f3c3c7a15143877a450a8b7c3bd0c0617b28aac9d30d8e27248aa89db137a3794891516d89de3cd42884cd99ab61a3c7064c85990a336280bd017221d45ae42390771089304e1df83cd1cc13c867908721182545a66678eaaa2cf277c8b2c9f521b5458e5128ee2a2bb34046834c138436304a6c9caa115622b146dc8d93190a457466c5161863e01ac0a0515f908e))) (q (ReplayFast.packedGroup 6 0x481682885530331480e29781770d85383611385c91c1948064e986c71d823b0c8808fe2a3ff28ac7d08a18a30b1a7c8c24c078d8222dc6fb8bca97eb445c8944e6188a239827eecfdd16e935a63328d689e1f1b2c7cc8d58a397472c7544fd99d36414c1828d8c974708dc11a813ca17742ec3674c6598ca331a68bc37b1f99373e36086cd1b9e345c5d18fd897332e6451b4ec19d82274c4ef4bcd9bb63aaa8f9d05323e52f2e4609124978f2f1c5e58bcd0a123c3a72ec6c916be41a472e4d238db6348c5fa86cc97ff2ffc6038d82a3fb06bc0db86daa3f704640d28198a3f315b41ea8d44a3ef136472a4f9f8ada0f547cf51f5922e24b2853c6510caa1b72648c6bf0ada3242832cf0920c93eae84b8faa96f341648f8519d91ea35347534e6784ce399a7f9c4751fe61d5c32451e78d9e479c0c88e8b0d9a0bb43634e299e2a38a27ecc6c301a62d947ec919d16f2429a8f9cc7b02c2375a64ccc990d8147c636782ed1b2d47be6288f35079a14928f6c419082232aa8f5c6c30ace0f5460a4c9985f632627a9cde11ea547a66a186c0a2bb45743684fff9fd231ec2648ffea3cf1b2c36790590d99479623890e297fb0ef45fe4dc985ea3faa639c5691f953a867508d4d18e53ca679486be97332e6451c4faf8cc211cc7d74f9585ba3e52889d01d1ede444c7bb4b8597122e146e451e397de40ca8f0c6c30a02375a5b8c49f16e1477e1c184ac97fb11143018bfca3bb17242e69150a0cf1afc74a83d520cd465e24c86c105ea465a7efc0c51fbd476e33086429ca7154c72951d99902365a73ac47323a534163a184aa9a8b35146828e74a3af1b3c07a909c9ccb11d469c4ef984363be27bac25b1ee93c7e35e8f1f0abe0f0439b8e64981b0e0c72950ed97a62f3c7be90ed095e1af41c08c0c9be706dc1798df29a9f17247f686c898273cd467f8c1318a13a76049803b1d3937263608dc90de2353a7d5cf6f1f563dda7cec1251f3947565ae8c5b198d429e85380cb189d36be03591ba970f1b442e48b869c9319846014e5d9cba3ab463a8e489f0f1b0c6af869f201142868508f869c6336241ea8e309c5f38bc6d75163a04a458c52051d39e1212b28e8cb730d9d473e36782891b2d47361d883c91c11472e6ed911ea2a345443685053a0a61b328e4c6c9179e2f5467f85c91cb93d766a68f5d0d85300614286cc981330246008e029c1f3b4c4528cdc9d3f1b243028244a27344e489651758d92188c8ba4e5f9cbe1b22759c11f1d65404614290109997332c74f4e9d96923a727c6cccb1f1945568aa86c6a32b46543674f4b8aa63d2a78dcf1b0d9d310662086ce9e270fc4789519ba3361afa790cf210da1450e8a186c8a1fb43f43645173a2e61b22762cec50da143465eb90d09c2f1b4470b87531c1d39e673c86c29b1b36343684e218cce38826bace951ae9380e70186be96ef172c5bb4cc7998e28da8e3cb5516a23dda8e2cb5b16ae3dda8e1cc831c91386e7ab8d5696cf38745b38e1aa3830b747134c6b834e31aa77ec55719ed2d863678e0f0d9a351e74d8d469a0b049c68286751cfd332666486d098cb317c5ae50a38d16428a64ac4711929429e6e48b65214d2dbe7eb8d96974f11d469c4f0f88ee11a4787512b8d9a38fc3828e3a97bf019c08e813c981f303c5ef5011866e4042663ca39203e331a6a1c6bf07160fe46a14f379e6e44ac0578d4a96e311ac7d74b659b922d9464c4dd39ba61b42820cfb70652370268fc557093230c267bc49920c5359e2398691187934a669486c29ba7411c3ab8fc096d71a4470c4e7d88e61a443254d2f98963f74023810ea01f403c697864c9dd7356c18f8e1697f72f3c5e88bfb1dd5447e45b86c1114a37dc88f5089a11239f28ddc125063e2e2a5ccc6090c221b72715cd050d3e39fa878c6c705da077470d4da19bc2284a7c6ce9f221d3e2652090249e9741447a5813c98cf3a542f84d619a363582601c473180533f66258e9d9fba40e288bc8fd1faa24647b050698c4a41a274fcddb1b66230489288ff1d3e445c8964d7785120a1c78b51a589323dfa871c3830cc212da80dc6d1063a09f47064cc1894e365a6b7c6c30ace3d228b7c62322dd44e675191389fcb242c7f24f9984ca3e627bbc8c9119637dc3608f771add33262808e149e9b048c7de50d5824e3ef2752d0331eae2dd2896cddb1b6623048928eab196644b447a8ea31d4a4354639515b9d2a3c9a7bccf7922b62b028c7c3811f992f7660a8bdc9ccb1af431183831cc92e1e368868f170d3c6e07a8e349e2715a47894e6d85b606ac7364b7396e61b3413d8f1c970f3bc47074f83842e3e0a5c8cb91170e043a721c17f027537ce13883351be535d67f38e1a96e71afc3658b730da21a3c6ba8f1d1d36390c78d86c3036a463c5b986d10d1e35d478e8e9b1c863c6c70781271c261b0c7a686cd01a63324636869d0d3633041f885572036438c8d282f51fb635dc0b9817519da3a7467e8c670aae0fc487c8cfd088a3e247c6865d1fde36842c5847121e1319e7c48e4118ce19740ed905d1c5643e434786bd0706163467e8fef173246ea715cd551c5638a402282cb16d6043a74ece9d0706374c71482551ae5463e5b986d10d1e35d478e8e9b1c863c6c82586c298d70c9c6354e4396e6172436850658ace140483251bf957a) (q (ReplayFast.packedGroup 6 0x432c8898cdea4df432c9375277a196450293acdbb21b92e662728b9897cf2f9c5f184aaa4e73bcc92852539de6494a65bc47321b137be6f78acb196d49c68f389349fb71b0c6aa8fdaa0fb22dc3608bdb19ca41f26efc6c109b2377a899c6c3121635348995025a04a2a7a86dd1651f4a436a80acd4d202949be489926d9a9a42a2935c333065a1b6a881c9d3220549a68979158a31f19848318f7d231e3142766c9c913a63e844ed8a1921a628c47668ed11bc2290a767c06b1d9d499e10f86ca9a7f34fc3645237a46e23d488b5225938e48926e1cc75084a370a8d2c55323492fde07a8bf6a4cb27246dd52639916159c0c951b1865a0c5c76e50718ace41c2811ce9b1d16408c3674b93972646c2870c62321c1498655d86571579497e1768e26a0ff41fc3628de50d8d423e84786c69f831b442e98fc0a4bb493c86b525b81ea3c4c36052598122324a92bcdf722d2309a92acfab184d494e5218a2f24a3436c927c9d313b5493635e83f11771492e17a8ffaa49345fc87f4b6d81fa2db28e0c27b05da4702923ce1f1c4d41f66fb90caa1b319848ef4ddb9bb6449486c907d179949167cd90249eeb01ac7ba5243a28242a48878ba59a9a4252812d02523aa28fa727ce4f16d22e92920c6bf10663ee467251ef914a333a604c8a51d513d4614381dd1f2132ce36682ed2255447e330911ea11b44a49004df19be23df274ecc9b1fa9344e19b811f242d48fe2af8c0c9fcb2f34613511f86fa39d284ac909184d3d86361890b1a9a244c8c44ccf999e449486c907d22d12f6e91d8c0697eb229466f4cd199a22fd2755cce319363aec7ea8eaa99b748ec66d50db93ee436a869c9f721a5435e4fb90d69d8327d48695057a0ae3b02779d05713c13f8e7f18ec0a44b3f8c4f04ce9925633a2887c92b221d383e7078900a473383c4814f979c1e3e5a769ced31201326e769890299c73b4c7cb50c5a18a338a754d0c51d51337e86288fe9bb7376c66f4db39bb636ca667cccf19bd3a868488dd11c4d332e6658ea0a273332c89c4dcf9b9e1b0a877d0ef0d91328e65186ca9fbf046c7ef51a3a3461b2a759c27d1d653a3e2e88e8e978f18d45e34ef5879e13fc77a4dcd9b9a1b12919c3891e51397e72983810b6216bc72f522da45a1b0436786cb235203d4919923d137e1a4464d86cd1a7a0bbc13d90bb0aa611cc72485830b5e39d425692392449326e79686cca3533a6c79686cca4671b2c9168097246646a44198cce9ceb154c73a5233926a383c36092331206326c8949237036a47ea916c6bf245a1b0c2b684f11066333c6d98ed31de6242491e89bf114a2f6c7b08ebd225233a449a90950932154c88f8c7d0d3e0f5425d8e790a1e38ca5facebb17e948b691e89bf0d8e48b44198ccf1b663b4c36586cf235248cc04b8d4f1fca3a5491f86bf1a2615a42a991a51d3a1afc34f83d51f8215348de4e9d92163a7475e8ce9212a447c82586cea45b1b2c12f80970d9e3564916908d044a2dbc17686cca47f20cc667923d137e1b3c36580971a26154c8d290c31fca175c74a86c71066333c6d98ed31d3622945ed92330d7e15a478e911f247e3af4674909512163dec34f83d520f630ac83691bc9a2724d46d98ed3114a2f6c9198c9b225248fc88f81b501ea344a755d12919352fd65fa8c9a9d3b240c7ea52358d86242c6a68eb8a473175c861523b999e36ca91fc90311fe376291ec8a519ba3b4c7cb923d0d96229466e8ed3247e229491d8bdb19ba3b4c9198ebf120648dc365923920961b3a91cc8a519ba3b4c6a692392466240c75f892d116e48d436388a51d3a1b44365825f1bb2245c485856509ea479c6a08d590d7e20cc74a85d7199e1a7c1ea8bdb1d5617dc68d88ff196631a44658f631ea2302425c91eea47f1b0491f8bdb1066333a91fd23312063afc91b904b0d9d48f647a89011d763afc88b8bdb1066333a8fac6c3121635348fa523b9066333a91cccdd180d3a768f38cdd1da63a744198d03199e2f6c91989031d7e376491b88ff034a447c0778f0ca46f1b0c4848de323e948d64528cdd1da624d4670923317b620cc66752339f2e240c75d4f619206245c7b04e9d9d3a20cc6674e6b8d9632246a04ef392121b0c7cb8eb91d76378c47a89009d3b36cc7698f97168a22945ed89031d763afc6ec8e9d223e23fa8bfcea322fd370e35e8dc31de639aa918d091183148be74a8fe58d96097c6a0517fa2fe3f92916c3091ab148ae66b91d4a4532dcc3644dfd867637f2913cb5916a206946aa8069023237a28a6c6bf20da45326e7c6c1036a04b407a8dcea1df1a6487752258da2142c62a86cf093232043608b6105de151c29f8e8b20863bfc7f486bf04be35dc6a08e9519e9488e36885c90d3e3632910d1a30d95487e64184aca027031c6aa90129d0f1b440928e86a43b1afc1c585691e513e7e7cf86c2a4373a6c7454e35990238d27facabb157a19647fa8faaa433175c3684ca396962d146788ca296df2dbc3675217863e3b761428312a1bb43744e98edca42b0be46fe5213a17a471c84b8daaa4231b3c07e8d20a41f314423986911de230f2906d1f10d99482e361856d08f631f2904c3d52359481e36885d51ba53a3e2828e8e9a0b3414258513da27a1afa65fc06b197d474e5e48bc50cc20df48e94dcf8d821b0c36682ef1b9d) (ReplayFast.packedGroup 6 0x3274627501ba0361b426bfcd7f18fe3a547f38f7b21ee31ba926d20b0d8544ce7d59132a52b23d44528ddb11fa431466992949bbb1af41f88ddd24994a568548fc711ea490c8548f5d9eba422a930cdc924c140e66298d509ea73d4c81c9294a03f26f436289d30d8e28dc51c901f047e184c7bb4f6fa24649a461e8b611f56318a8e2c9bd0d8a274c3639181238e47147b790971b5645e485f51819066274c3639181211d45564e9910f1ee24552958c6cf05ea03d465652af91ea45045d252ad8d86242c6a68fe5228d4aae7698ebaa553049479052a79fae32b2952c499190231ba951c9c91de649747a9912f22b139968418e6499d30f2c6c14f53a49e3b2c6bc92931ea63cfa924c26f1a8136c6112822316dd3f7e7ef92111d6537768ad90e6a11f23d440e86bd21fe423c5b08c5f19ae377289dc93524fa44ec9214e75a26239d2732c13f1bd24144732520b8a06482a847c8f521fe30f46e4908f218e36c27f2c8b71fca1b02941c81d0d7a1afc4199282a27722945e64db1a03a36c2920c81d24821af288dd02722f2446a7bbcf77227649227d1d18324ba37947d150eba1d631425d2d189174a33a293fc68f24fd3f964528df71fc94a863119109231d4a7e07d91ce9f6703f404e8c6e9fbf03ec7ef517599fe45d267aca9f19ea4a7476d8c851f663aba86cc46d21b14a0e7dc8db09b272a6c6bc4ff591ea3fd47d68c271eba42f294ccaa119ea4a6276bd0271dad48ae91590269daf307c89a8a9b252e434a6b6caa119e9307e54f8cf5253a409460f4be3a07631e4813913517c63b646b68edb153632148128ed6a5334a643664f898d9a2ab47658ee3207631e47c48be3226a2aec55e8f6d1b260b24941529d955a3b6273acee5197239d294dc6cd155a400c73a5299955a364a94bcd6d0d994a567658a13252635e450c8f3f224637246325293944a3b2c5158c411af14a466d98c0697c740ec63c8deb226a3b6c5618ed71909427e368869f213d30b691c8fd49bfb09c46fe50299d5e32127acd02d24fa3d62866cedb219945168a286ca9b273b646c94e479c8e40a4616506fa1fe3b92737c64f1cdd45f64528ddaa1df43bc7ce86caa2cf274c8b34dbd9b7a45f25dfcbbf04de41ba852cf0718ca42928bed12522f9473655686cd144a49f479f903b18f2286451591cd204e2a6c89a8d6d17c536e688f8c84a39b28945568a2b188240ec8608ed9204a47327a1caad0d9a3d0c8608ed91c92321488f8db915862b1455d8abd1eda2ac41648a9f23aa36125f1ced517c5409655686cd15862b1455d8abd1eda2ac41649024a19b3b5c866528f9d92455c6bc528d83ba44aa719c4751c65473672491cca2fb447c6425115914a333a5f1ce49158647368e68c84a1a73b648694c1f9db6307a7acced51e7e3b6c81d90c11eb147366dc911e9e132a7c7844d79a05a40ec73aced52182434e76d8f599586307e6428ed79b723aba6c2ca3f1b093ba67748ac09bd737ac76b4cf59bd62ad2800d0011dad3c268008ab4988328c45224ecb945e3b2a75cca2f1489338e6718eb89d77338c75d4f979f2e3aea76dcaf71db53ac657b8eb09d5f2bdc7574e4995f23b6a892caf91d61447e57c8eae9c1331d47045247a48e1b3a8b9d1730d91404e5a99012991b2f3c646525996964962889cccf22253b3e76786c8a1c343843644bc5978a447a92fd25f0d9d3e5613d8f949c5f38bc3614f519ea21b3271bce370d9d47068e086cea18b337c862521b9902486a7efc2811fbd49f693e86c699bf376c66f4ffb84f60bbc7fd501b824a406a877d0ef0d9d336e66d9124a3a7361c764503997ce448a8c5c6bf07aa380a5cccb5d09c62e62695d159143143be8778b730d8d43be36586c904b643bc74d86bf0d9a0bbc142828904f635dc69586d10d22385c3638c931a8203e48c58e95207242ec3628c830aa6474c2398e49095a31042c18f090a8e14fc67a51d39af6474a719ce3317da307a877cf2d0d9945ce30183bf22e643bc2e68f0e991b2f5c6464c9d80ea34a2930cbe718c93fee16e8ffaa46b3e5c91a4b819702498464e8f589cf739ec3215255a4aa42f289bcabb157a3db4164913696e3198424f84a11f15474e23986910aaa19848e98b711f15422e7b790972115493e92790d29dff2e0493086dca24336d45b08c3d2241300e4909203123d30f65ad8b59211d2f9e5e78bd120fd2d865eb8bd920fd37265a88b53211d310662080f50d9d310662086d10d7a1b2c6e480971a9d372635e8c410d961b3c368869109ea3fa436682ef0aa611cc35f86c7213a47c45b98dc916c2473c74d8d770d922f9c3258c3d1806324c77f90390d8a320c2c184ad1cea35e42a391cc96c31b4434884f516c149fe77892229dff3bfc6e58cf298831b3c35e86cb0d8e0bd462080f51b2e0a3c93f8b730d91422e8458f769b7726f48ac8dbb21a52fa65f48be31c493d6655d8abd17023eb432b8f58a39b47346284eed99fe162c72e5071a0e21afa86ed12321ba3bb488a8fab22f93ace6808eb2996f320465b528ba1ba2862937c90b24de1b0a6d3cf351b4d4a2634c85851fdd4a1e8658f60a50b1b44142915ca50747547735281942645926d3cda718a134fe36485c91a7d49fe78b915297332e645ae527da2e2436a93dca37048228e26d4cf6f1b5149e64e39272a227))))) (q (q (q (ReplayFast.packedGroup 6 0x24d447a890b219a1b046fb88b7137a22946ed88fd122642a44e38db31da6445c8948ef31852274c4ed9269249e4aac6708fe324ba292c3648a111bc228645658ec922ae40ec63c8a251456409c94c8ee725063b8a866cf890d861b2c36786c71aae03d45bc86cc9b4328ac54d8da1183e43fc9309026a04b28ac7858ce7205a40ec8608ed9204a43327c4c9bd1afa24d435e88a5103a42dc419901d138e274c4ed86cf0d8e36cc47a8ed31bb6445c8948ef3255633847f1925d0d7e3ee48628a4b21c21b345568acb1f1237dc5128f6f15961b3436586c7126a26f440e8db31afa23d49558ce11da622946ed911722523f8c92e8a4b0d8a198435e838321c21b4407a91d71e3a43cc5bc8a9b1dca3a24637890920a2069c0dd810122b234e48aa8471249e3d4c76586231bc21724347858d22de40b479f8e251f2640ec137929a9edf22dc7b78c63249e3b2c80f8acb0d8a19841c186d1137a37842e4868f0b1a45bc79f8be31456286c87f8dc917ce41fc78391071af232045dd8a9aa03f1b245098a191456339c80f4f8995961b344de8d7d126a1af4452881d216e20cc80e89c713a6276c36386cb0d9e36cc47a8ed31bb6445c8948ef3255633847f1925d0d7e3ee452590e10d8222e48eb8f1d1ede289454d8ee5249e242476591c5205a368280fcf0b155a1b345f1901f1f1147de5158a9b1b42307c80f902697f7111c5fd91f696bf1b1436486230b921a3c2c68b5f183a2fa467f4c1f99ce28ac60f4d2b82ba055c7a8528f937a443c4e38f0b205a4a3c6958b5c9ea7284c88792791e1640b455686cd13a645547a98a1915762af46738a2b0592475481d8ed69a57300c7b690bd1a564a4a947c9d322aa28648ab928f20763c1c7fa8ed71b9241ba8efd03b18f2434e89a90d2981f337c4894f53a16a284c4e392791ea5498e7418cfe983f40ec60f4d7d9afa1af491f86c49afb1b1c3608d7d1e39310607b8faea2932aec89382a122913b9682c8d569afb1b2c3678d7d20b21b326bec6c50d7a1b3c6be8d57247e1b026d0ca9b1436339c515903b183e409c6d08ee49afb438436886c309e23a6c348869f1c321b1435e86cf0d9635f482c86cc9afb17542e98d7d1d2a310435f86c309e21b3c07a926318fa358c6078fae988348fc3604f5393b63d4a8b1c6c3079a14a473c4d3d85ce0b5c7134c0da0aa0fc46ab50e1a1c21b1435e8faf0abe320460686c11a7a1b3294bd29715353b96772916299cf339c6204f0b944a3b2a884c6c90c064422817cd9d1ab6383290bd1e721613d9e9018f66a1c71354238849921c5479626a91e497d32f4c5f48ee0a1c3438436286610d7a0e0c90b85570d961b3479086c9205e16343118f0b23be11b47d58e6317c2450a7d5d0e10d9e1b343658a251e421b246f08a1111ea20744528ddb11fa36cc7699117137a4aac75f86bd242e1b1c5b988b7179a3eac6c38ec70d8237dc95786c50cc20e0c2ab8f0b1832292c4e98acb20fe1afc4198fb92272271c4ed912323993d767e38f5c98671b142c48c331c493eae4e98ec3240230f45b08fab255d485e56586cf21c226f46d988f525563b4c4528ddb222e3afc47e893522523f8c90b86c91422361c36389d30d961b3414282ed1e5a4a7c9088a251b621b0445b92851bc2406c6fb8bcd22761b0c4848ec71e7e2a6c8a08c271da2455450c8a2b23023b8c7a15109877a367290bc6cb21c23c8436650e18d8a198435e838321c2155c90b86c90b921634311868f22121b1c7128c390d9e2dcc3608499231d485e36786cb242e404436652178d8e1b0c87086bf0ace1af41f885010d9e1b2c10d86cd242e3484829925b0cf2479c9048d8aa1c31b1433086bd07061afc87092430d9d438636485c90b1a188c34790e11d5a1b1c7128c3f0d9e1b3414282ed1e5a476436092a1220e15842ae8403082634cc5f485c31b8e15c47944c29903a42dc35e5159914a23d44198ea8a38b20cc45288f5103a3aa48e25243a4861b1a909c8f5114a242475486c32426318a921d24301ea34f43664dbb9fd23b82921c6cb0d7e24d49218dbb20221b326ddc81d0d7a3ee441992951b6623d476988a51bb6445c89489bd138e3bcc45b86c11bee45fc6dd91591d46292c9558ebf1fc6497410d8a9b0d8a1b0c484856d20f628941ea8ecb238a40b450d8a2b188240ec3668c291e1e42e482a8e951f9632241c58d51201130a636183d520f615b4525821b15361b1435e8aad21824a748128c290ada1b14330838320aa026c7e582ed050a15b45658b6f1eca39640ee90a51e2a2d445a98b671c4a3e0c6388c889853362c74a8d6307160e246a88f7b201236946148bb0a0131b0c34f8661201234ec7c386710b06467a68ccf331a324a92921c6c723ae1b3c36592430d861b1c7ef86cca4871b3c36392430d7a1b0435f86cb0ada1b1433083831902441c7fc80fd01f634046478ef90d993fe636485c90c461a3c870905f1ff24a842018fca9df31b3c1418ef9063a2fbc658832d06663f5c14f8e1f00ce2e5a921c6c71a421b327e0c81d10663022899c6bd07e2155c87c526991ea448c9348c3d16c244ca7d9c1b51f65407640e901ca30b46143614c2b98563f0280ed295203a23d44528ddb11fa490c6d48bd7211538b68418e2d206d36a647a881d114a376c47e86bd252a36a49214c9d8d86) (q (ReplayFast.packedGroup 6 0x326c47a8cd10d7a444c6ec912920ae1afc3478e19024e1b3c78e90591d12414487c8fb901ea2dd490991c115360bb45658a4b155a28947df8fad254533d640e8bcd0da2172435e868f20be284449a8db311ea3b4c6ed9117225233446f08aad0d7e20cc9158fb91b4a274c900858524fa361c7568ec91e7e180c67a8c69204e45fc8ff4fbf8d7e2f545eb8fbf17fa3dac6ba85131b75403e2ed900ea437486c3654ea38da213c45b5521b903a36cc90d88f51da61b246208259126a2ab436686bd0d7e20cc7dc911519a2445c89486cf159647041768fd318d64a5454d8a25253e415c8198ea31bee45645258cf32346362c92280fd04de42f471b82d91b593a8e62086c90d9e1b347e982ed253e40cc49a881d1b66486c47a8ed310661af435f8fb9222a445c8948cd1252a415c51291c115362b2c55686c1117203d463781b52426292c9225159914a23d48ac8ea3121222dc7d98e1aa48b284c6c389d324fa3b2c8168fa12546286455d8abd1eda28ac9228c1ea4371b4434884f118821b2434f86cd0d7a1afc6bd86cf05da3f4c94f8473206636fc70c8e9b1de2486c8d98fb0a15b42b467e4c339496286c8ab8be3144a28aa7e9c1d31f1136fe2eb8cee9be3135c26d8df0a33311cc8ec91991f6236fa937c90b12261b0c93790a92456471c7b18fd2a45720cc80e51df808e410a620cc410d8d33d681d8c7919ea4a5c8ef4c418d8a31049158f1f0d7d31063678c41024a30ca620cc410d9532de3888e231ead310662086c10d7a1b1491f922a988348ac36286bd188232dc35f4c418d9a48ac17a86bd0d8a310485d86d10d7e475c78e8e9b1ace2b2c5098935137a30cc097891f103a36cc08c890919c633844198fb9222a326c91b91291fc6361c4528cdf202e49e478589c7122648fc45c855f08e6375c0998a4b0d22049c4e989db21ba2864673903b18f22de46d08efb22163d2484b8da69baf30cc08c86c29d53207435e86bf10663ee47544fc18d7a1afc7dc8fc0a45748ac61986bd0d8e04640c38123031a1c3c0c78125024e1b44361869f0d8a1afc1f8856707aa375c6b786cf24161b3c36592b11e3a3ffc17a8e9b191242ec6c58b5ea4171b049058fcb0d9a3ebc8f890432072364a614c6d118523852915c6c70d961b3c9158c3302321b0c09286d102461af435f856d24161b348f185c90ba635443648da518a60e2c64490431b16062c8f851e38d7e30cc08c8127024a1b44361922b0ada3d2434f86c50d7a478c4de86bd245630cc08c86c313a624d440e8db311ea3b4c3628127024a048409186bf0da215b47a48c7d0d9e1b34176907d0d7e15b436786d10d3e132478e80f51ac63a6c85d862f1c0e386283ed291222e44a485a8fb9106624248e5907d1226443c4e39155249e4aac6708fe31f4622dc9208aad1596292c785928f142637845128f3f17c628ac8e28a1aa51f3c2c4de86c322aa1b3c35f86cd05da1b449058acb149628649478ce71b4a40ec62c8c79254e300a8f1c6c91f5e1a3c7478fcb1c320fbc778528f8d7e2ab436183d50ada292c36586d10d3e24247e591ad251e362c8f18a9a9c0f1a3c36486bf07aa15b426484cb0976358c74a8d8b20aa381c77090a30b7e39ba915c6c70d8230cc09286d102321b0c34f81271e3a3a6c9158a4b1866049436092b1153620746d988f5255626f449a8ce11da622e48be911722523f8c08c890911fa244c35e86bf1f7220cc604910f138e3bcc92e9155249e3c2c8168acb0d8622948e28a25143647da915c6c90b921a3c70c4c039536455450c8a251b42307c5158c032455364e6c58efb235930ce61986cea13b2b2c525909d1b252dde3688b7724fd36864e98a25217a455450c8da0a2831b443479222a1c72aec7d68f070546456c5b34d7d95964a8a870d0431e5930ce61986bd21c21b4435f8d7d0ad20fc4362855721c61b2c8f38fcb1f5e1b1c6c591411d2a322483d869f0716354469d51418d7a1b1487086d11afa155c61990e30d7e0fc42b48fcb1f5e26f436286bd070635f46198e5311ea20cc40e88a5216e444c6fb91410d8635344858c27228e271c87086610aae34e44e989db144a438c35f83f10ad23f2c5ae8fb919b636cc74e92871de6326c75d8ebf1fc6497476384750d96479c5258d8b22b641fc7d69123249e3cfc81d8c7921fe1afc2ab90e307e215a47e58b5d144a292c5b98a13143228ac8138acb23ae2a6c60f50ff916e467487f8a1b1456409c56590d31b422aac5f7832905da2eec953818517bd3ebe36485c90d1e45d265bc5570da21a442398cb71f5e35ec84e8b7098671b1c36086bd21c21b446be86cb23ce2dcc3648d8b186609bc1388e9505ea1afc1f885570d8a0e0c36686c101ea06d46858fa701a642c47f4919b1c5a2ebc08b8e351f9930ce74a86bf07e21b1433083830d8614042b3869f07aa419c8388d6f1a7635742eb8f0f186538b60d38e2c98531d5c7084f89843239626bec6cd144a26f46be8f890d86353449a88f5114a376c47e890b122642a44e38db31da6445c8948ef30d961b3c61489d313b649a49279299219a1b046fb88b70d8e4a0c50d8ce7255633847f1925d1e16292c81d8c791fca42f436286610d7a0e0c87082ed15964a7c6d0832904f62fbc7139033254e0b6c16b8d8b00ce09c41378e64a53335f47c486c31a9a) (ReplayFast.packedGroup 6 0x12648f291749ff71b2c7fd86c9203a411c36086cf16e61b1a823d16d1b6623d476986d11ff61b24347901d0b92411c8fa92ab10661af435f911511fa3d8475e890b12260fc42b48fcb0d86353482f8a11114a155c6fb84991d524a848a389bf20ae271c93c8d871de644be4df89c7203a479c3678c4115961af47dc8de122da23d455686cd103a1b1c8978b732382377450c88b715363eb48ab8ea71d9a39d27fdc6cf0d8e1afc6208ffb22fa1b0c35e8a25203a479c7dc916d103a36cc47a8ed323ea3c4c94888fd1ec24aac75e890b122635347f2914720ae37dc68f88a5116e1b347e98aad10663a9c6368f071496328c7ca8a9b1af931b6620901d0d9a0bb494f91e716da33ca6cdcd9b189d3c4e7fd917d203a1afc36686bd0d8612640da855718823c4c07a812723ce3c3436180d318da0bb47e98e89249238b485682d90512492a856d0ad1a5d34a66308d291fb6362468d517da03a1b446208dd323ce36fa7fdc6cd18821b047fd916d11ea1b046d9917d11fa3b4c88b8c410d9a4aac80e86d11536481c28086c312163d846a689131f823af48a3905716e6284c6c38acb1932494493880f51c46372c67952518da240742808a250d8635345568c41217a27247799251149640948978a1899331b040da86c2a40f1afc80e86c116e61af43668c4122da03d490386c3036a1b0c7e986c101a632640238d3505da2d9412c91f11b96408c8218cf11c2e019c6ad8e7103ae32746aa8b85027d481e3688dd3240e174c83250c9a1921af28b6d16d0da240743668ca58d221afc35e91e7194a3104365847323ce1b3c34886bd0d7e35ec1f885551b7e33bc7448d8b04323a547eb8e3721220b7485886c10ad23f2c24c8cf71e4e3ec49074ca58d921724858905f0d821b1c62084990ad21af4239855509ea329489991e71af647046ee8f7d18a2345c5e38c231de24a2482450b18d8604643678f2d01a606d48588fd9229545b680e86d10d221afc1ea869f0d7a35ec2aa8c4122da1b448f38dbf1b16363474a8ef1235247a28b6c6c908e617241e0913320be45b2752c6d10ba618cc6c6501d8d8e1b2c36686d1203a1b0c3678ea5196e31bc5088de1159635345bc912311ea24d440e8db3114a376c74e91291d561af435f8fb9106642dc5fa926f20ae361c6fb890b0d8604646ab88b71b6a27249398ec9155a1b3491f89bf24ea44c46195123996e378436886cd203a1b0c35f8c6f142224d440e8db318821b3c4528ddb1d3a44a475586bd1f7220cc85b8bf51d4a49bc82b8d871bee242c08c8d4d16f2355c45b8db5139249cc7648acb1bca2ab48914b798da21b3480e86c30d7e32dc6378a11126a20746d98c410d9e22946ed8e9d22523aac35e8fb9106642dc5fa8ea524de415c6c38df71bc20bb494f91c11596242c6f28aad16f2416481980f5190246cc62c81dd116e36d44e492731d92466447a91239d6a448c61989d31bf5466636786d108e635ec7d88ef1233244fc8409053210d3a9636782ed253e1b046858f1d01ea011c1438ea498df310436782ed253e470412c8e891fa63f5c81990bb23e2492467791a31d3608d411682370d9e38dc16f82d91b22046463781a121060cc46918e7d1742426265bca4b0d7a1afc7dc881d18821b3436788a51bb620cc85b8bf5126a4074176929f23822a6c36186c9142609647448fd3144a3f5c6259033196e49248d18df724de24d440e8db318821b344528ddb1d3a44a475590571b0e1b3c71b82df0d86364435e86bf1f7220cc565890b155a31bc7d981a124f622dc8018ec71b6a35e44e4925298df1b3c71b8c6f05b247f2924c6cb04aa492265bc6c1196e3f727cacfd71f293a26365809b194540763668c410d9640746fb86d120f61af47449055103a36cc4528ddb19363aec90d86cf23822a6c5658a4b0d1e17246f0869f1bca24d455686bf106642dc7dc8e8f07de36944e991131de231642c28dd919d638647f791292456049c75e905722e2460c63186bf0ada0f5435e905518821b3c176929f0b921a7c78d80f5181a31bc60b810117f603d46518cfd03d635fa5fdcead19fe0dfc1c48bfb24ba358a631c8b718c63e847608ec9186644c43308f8b08ea289467a825918d6362c67792a31746468c13781a12005497674a8d26a03b1af47449055103a36cc3668c410d9622946ed8c9b24361b4436782ed1596378434f8de5126a2ab436088b923523c6c07a8bcd19d61afc41982df18de444c47a8fb9203a06ec0da81b11bb2334490991291392415c779925d1f4228947608ec71e7e30cc84e9131200607bc9244e898d9a31047448df7103a36cc4528ddb19363aec8e08a9b1596292c90d86d10d1e17246f08935155a1af435f8833216e3ee41ea8e8f0ada274c8898fcb1bb244a475e920118a628446c38f8d103a36cc3668c41114a376c64d88330d7a42dc8898dd91d7624d48948ebd1d124804368921b0d7e0f54747856d1f96314c5088d8713a6470454d86cf05da2b2c5258de10d3e2ab48d48f1d19d6438c512901d1d8e3d627c6c8b71f1a49f47648a251e7e35e45f18f6d145645d47b94c5398821b2c36782ed253e470434786bd1fa640cc6c58ca319e63a548ad8fd718a640d485d8ef1201d3a2649a921b0da21a7c62086cb0d8246a467586cd0b9220cc452881d11722f3480e8ddb1b66))) (q (ReplayFast.packedGroup 6 0x40b48004eb19d621b2487786d109e2427c74d8f1d0d8d3ae675c8ed09d631b3c3658eb120961b0a758c6c70d96025c8778fed1e3a3a6c751c6d10d3e3a8a768ccb91da134261428d0905da36c2768ced1200343048008eb096c330f45b090c724a937ae6f58eb1a0263ac48144e89a26a3b6476d8c851d5e4a5e80991a7252e3da2774cabf252e3ba27e9d03b2182404a7cbce0f1f2d48e691c8f96a00f47bc91c5095a4ee49b484a910ea18f30f46e490c699cf3cfc6738de1200d4076932928a9a4f1b2c3678d270d9a40741428c410d8e0bb47e98e8916dd349e36586cd203a349c36186cf050a04b46d98d070d8e0bb46d84db398821b3c40e8db30d7a1afc7dc8833222a326c6938fd51d76242c4528c0f0d863c7c6a691891d7a23d4604914720ae1b2480e8a110d9a0a145568dcf1bee3cb445b86c71d4e37947778ef3153645946f091d3227244648ab8ed1144a28ac65c90c11db23b8c4e98d270d863c7c6a68833103a22946fb88f512161af435f8fb91d4e1b2434785c922613b8e7718d851ed2469c74c8c851bde3ba45258ee6a26344c46528edea273349c3618f1f1a9a20cc40e88a51bee23d448586bd0d7e3ee47538c0f1812451c364868f0b92499489c89bf194b479449a4f1f903a1af435f8fb91066349c45286cf203a1b341428dcf1bee242c3618f2d116e292c78f8d27194a1b3278fc9351b6a2ab440e8db30d7a1afc7dc8833222a326c6938fd51d761b2478f89bf1d7e229466986cf203a1b341428dcf1bee4a1c7f18a1112161b0c6208f2d116e332c93c8de123a6289479f903b18f249949458a2b204e44d476c8f23153647043634f239ed2469c74c8c851bde3ba477391311dc5401e50991189a4f3104367901d0d9a0a146938e890d8e0bb48038b6e9a4f1b2c693901d0d9e1b3414286c90d1e172435f86bd20be3c8c2b686c705da35a46d891d91f7641547e58bb919293eee35e905f0d7e15b47268fbb21a23a548bb8c959efa32546284f23a03a1b3c36682850d820bbc7914ec59e6a314423c85249a4f40743668c410d8e1b3c14282ed1a4e401c7448b6e9a4f1b2436386cf0d9a407414286cb05da1afc35e8d69024a349c762855f08e634e41bd837f23b24a7c9088db120c645747158c1322f63e7a762c6bd0d9a1b2c80e86cf050a1b243638c411a4e274c6fb8de1144a04947628a11103a36cc35f8fb91066445464d88a519be334c52582ed1bca3aec55688f5218a2e9475e92011fee38141f89055126a492494a927d1e7e40ec63c8f79024a0a1407a8bf7242a43ca7bcc8b722fe447488c8a2b204e44d476c8f791dce3b8c89890fb01f603f468091871c4d43ee92482d521f607bc9108d729c0b1b2436686cb203a1b3c14286c718821af46f08a11144a349c40e8db30d7e3ee441991151936229466f8ebb1bee23d48628cd3174a3af49008ff713a615b452582ed155a3f2c70288b7225a49f479f903b18f247046d88a9b177243047d691249d6b40ec63c8ed51c923ad464250f3a1e635ca892ced9202644946dc4e058d7a1b34365901d0d9e0a1436486c71882349c35f856d024a3b146b48b7301ea2fdc90a8e0521e60b7c16c8e9520ba39147348d411ad6088c1138fe9020203fc8198f29033639442269051174e3f4430291ec9a4f1b3480e86cf050a1b1c1768f230d81381680e86cb0d9a1b3c14281251d8a31043638bf705b248545b980f521e60b7c36d826f0d7a492482a8e450d7e0f547028d26a42b06ec199827124292f1693b8ba497731af45dc915b178943ae5ea8bd722b6439c8754bc5a0d239a275ad0c12026447a89cd13922fe272475a4dfd85f206dc6fe52598d962d1492c51a7958a469a758cac31d6144965619124a0272b0c8d34ecb95422ac2779c9c91de539265658e489db72b2c76d4e9995963a628c1d1831d95435e86b8eca9b0f361c7654ec7a3063b1a6ecd0d71d8d337e66f8dd8a197432c6ec51c3a3861af276fcedf0d8d4a9e95386cea4ff49fc3684b5b96b6404a94fd29f0d9d2f265e48bc49ef32ab45508ab1158a3de46de4c05957a3fc431d8c04a3bf155c6188cf721bd43ae87586c898271b2467f869920be47b4609501d8d8e40748ef8c410da244bc3608ffb0d7a1b3c35f86cd0ace03d417791cf07aa1a7c8e883f10e92479c6df8d8b19e646b40238d0aa3bf1b1c36191d118821b3489786c10d9e342c74491df1e59474680e912f0d821b248e886c6a25f407436886cb18821b3c36686bd0d7e0fc42b4912f04b245b434f83d50d8e0bb47e991e71d1236fc6a08fd71d2a3fac77e91bca2db310480e86d10d9644bc12c8db322da23d476988330d7a1afc88a911711fa0fc42b48fcb0d9e2b2c5258aad0d9a1b0c4858f611a9a22948f38e89023233bc6df8d4104323a547eb8f271c6e3eb484882dd1dfa2a6c62892ab036a3cb406990431bea34a2955c6bd0d7e20746d98ed310663ee488a911725563af447e89131d52451c82b8a251bee22dc75392a2a25f1af480e86bf07e21b4436786cd0d921a3c2e4905f225e2ddc8a086c7243a3a6c1768d5d23663bf2897d16d0d7a1b4436485c90d1e28446d988f51da620cc35f9115222e23f480e83f10ad23f2c95586c312163d846a689131d7a22948f28df71d5226fc8a38fe324f2271c6c38ef3225d47963648d1f0aae) (q (ReplayFast.packedGroup 6 0x406e3688d01203537e695383d50d96025c67f9035228a3a546fc8d3e96d71b3436392a70d96025c5b58eb1254e1afc1ea86c10d961b3c36386cd05da4a7c04b8c8101fa11cc75186d119620a1468090911e4a1a648b986cb0da2025c8a95173a2e6340c36851738d8a43a48b98d4918a23a5461b8b7d024a38aa792c6cf0d961b3436382ed253e03f475186d11a020a1479286c896d734848f886d11d3613c46a7869f16d54a16368812d25093a8e36780fd1d621b0464092a70d7e15b436586c70d9a0bb494f80971a9e3a8c65890911a12310c79a86cf0d96025c6a7869118021b2c04b9152980330045f691b90d89300636686cf0d96025c36380fd19020bb494f8c0124593cd679a8d031e7a1b12751c691254e1a7c36586cf012e1b1c6a784731d621b0464086bf0ada1b341768ea31d3646cc92f8f030d92378c8748f3519fe30426f1c6cd24be3c0c3648de11422289475888b71066401c5ed86c10d9e37dc4529169219648e49538de3121244348c48ebd0d9611cc04b86c71a9e1afc6408ea31d3648047fb89d309e20bb48d981a50d3e458c83f8a9b07aa15b455686c5137e487c85a893522ca42a47b8911914563ae47d6922f234148b668186c49a131b2c04b91530d913c0e36786cb012e1b1c17680fd253e324a92fc6cf0d96025c3638d4f254e3a8c74d86cd05da46cc348869f08e63ac43608c810d7e0f5492f90e91e06163467f8d090bed3c0e36780fd0d961b1c36682ed253e025c64986c8a4bf1b1c36586cd0d9e025c6a792a71d463a6c92f869105da4a7c3628f030d9248b46469192a45b4a9c75886c10d9e1b2c04b86c71a9e3a8c74d86cd05da4a7c3628f030d9206944e98de11422497c16f922d1bca26fc6fe88b71066401c5ed8df7114a45a486580fd15362894556893522523f8c7fb90b522ca3cfc7ab86cd1a5607740cc815302a23e427abcf571e32292c855903b200643ba684ce952165304661b8c109e0703f46794c8d88e6154c6464e5d99fe39726dac6d11c322eae2eb8baaa37303f407d91b8a54f1b0c95386cd0d9e0a140968db50d96025c75886c10932154c78186c705da34249088cb11b624a7c8488c9f23721b1479e8f0f1a7d46e636580971a053c0e95386cb012e454a953cdb50d8e1b3495385531d621b0424c86d10d961b3c78185c90d2a0bb43618dfd012e46e45dd8eef04f606143628e27235643f48d28e2105b63cf46288cff1b1e161c72b90b31f3218748e18dc31d2a12bc79b84db09ae32cc69b8fc4a3731afc6da86c70d9a4a9c2a98eb10d82126436886cb1e06172434a84f5012e11cc8dc847315363ac445b88a519ba1b046fb8bcb185a48d44199169250e3af43688db50d7e292c36386cd254e28442a984990d9e3c0c2e482ed155a37945128de11cbe26fc7f18ff713a642d48b28f3f207643bc55d8abd23923db432c8c5d213e42ec61051b98d8a46948dc858d1ca646bc5e486611a3a476c3198c8320da3e2c0d28e5d1aca3cba8c9c1850aa63ac436084990d9e42441658c9f243d3c0e36386cd1b6a1b24953ceb10d82126436886cb0d9e025c6a782ed253e13d435f856924b245146c58b4901fa3a5495391f121763a6c78191930d22359c6c6854d0d521a9c26d84d71efa34dc6b883cb17fe36547304bed8aa63ac436084990d92163487e86cb012e0614729918f190617fc72e4e5fa34a397a84fc189031a40b4360856909322ab43668a110d921b3c83f91651e7e427c81d8c5b1bbe3a0c5f6900118f645247504db58d861b2c3678db50da204b43638d090d9934f669e86ce9b6b1b2c04b86c31b6a06946c84db58d9e03ec07e86c719021b0c3668db518021b2c367809701f603f436391450d9237845088a25126a229466e8eb1116e1b046fb8bcb1d5630b489488331da2415c7fb86951a9e36d487e8aad0d9a320452589d324fa3cfc81d8c791d12409c91f86611456207c79e8fad20022a6c8e089bd2241300636782ed0d9637f404b91450d921a546a790ab1d621b040968c011a0232c419b8edd1e3246ac7878bb71e7a34fc33d8f7f210a48141be8c8b1e7216b46178c97077231348d78ded248d44867b891209b6b2ab436686cb0d9e025c07d80fd0d8e45143648de11a9e28445128eb10d8232045258935116e1b0c4528cdd1bee2f2c61691291d56242c36289bf1a063bbc7f186bf10662a6c7fb8ed1205a49e479f903b1d1243bc8138abb157a3db489b91c91456196462e901d18a236d4653881ea24320cc35f890b0d864464890928a994f157c6184d0fa0ee343a674c6bf170233a47d651c398ea108c8e14c4388e61a542c58d67186e190c3398c429e6b1b0c2788f352309427e6a98fad213d472636486951fe2449c1df8603239200f41068ca71c513bc63198ef09adb35b47658ed9234e3a646428ee91bdd495e4529256a43f479c23985531d621b0424c86c90d3235a48c98bed243e3bb47be4ea79d4e4072741c6c109b23a0a768c90b0d863b4493652638d8215b473992629e67469c5568f68a10b11bc8424f3d8702136479e90e89d8b45a484a5291a52222dc3608ce51bee44326cbcd970d9d2f565ec8bd517a215b47624ef18cc23bc4799837d220d365e1768d96a1d30e048744ed197b622dc36088a51bee45a48864eb18d9e1b2c758904b0d85427e79f903b21df) (ReplayFast.packedGroup 6 0x3e767f08f9d19fe0a0c693812523ba03ec07e8d0121ea1b34680831d024a1afc7598e8d1a193e766938eb10d8e3e74360828322b604940d286bf0d9a310461d86c70d9a0bb414181250d7e36c47af4c3b987603ec07e8d011d664544361924d1e9211e48fc8f5b0a0a480c1c58c4d1bd2316475b4f818d8614047a44f5f863a45447af8f8120a61b0c28091ea9f3b2dcc7ce4de79bce3a4c6ad8e86a2a73a8467b4fe19a4e3f847ce80970d8e454c9144fe19a4e1b0462086bf0d820e2462d915b024a3f8426c8e831d021b346e88c7b050a380436084d922b61afc1c48cfb1bfe349c75888f5106648ec7698d03103e2f445e9916b222a445c7b188b719ca49dc5d28ebb1d7a22948969057155a2f9c5f59077095e428429d86c9142224d461d917f01f603f47798d01144a45946f091831e7e430c4de901d1456292c65c902718f235b48818ee69bff456c35f8e831ba21b0426c8fe10712316c6938eb1024a06946ff8beb1921380670086cd07aa1b0c19b8e3d1c61324636682851d0231ec3608cfb0962324423a86c31f520cdc71e8d9a9fc33a546938fe10d9a34540c48d210d8d3f8661d80fb01fa34046ea4d158d82456c69380970d7e34547f080fb01fa32046808e831bbe31ec3668d8917ca3a546ea4be5850a13648ad8be5197614ec75084ae9b1336241ea86c3066e38ba8adcd27024a069404b86bf1916456c83586c09a071b1c69380971a061b047ce915316e61b22681c6bf1a06349c04b915b1f9610341f88c3b190230c2681cd030d8241e43648d271f3a2dcc36350799a4e025c83c4d038d7e349c04b915b0d9a340c7fe8f2107e20a1462086c71ad243ac64a4f219a4e3ac409281a50d7e086c8b08f211a263d9c361850123093ff6693809722a6340c69380970d9a0a143648ffd17b23934873822720ce417c80586c297b31b242c586cd050a2f648178d27084631d47fe86c90b161afc75886cd050a1b1c6b48bd91a06155c1f88125034a34e467f921d08ea11b409e8cf919a940be364812519fe40bc6554ffd9a4e106c21084170d92162c35f80971d62456c36682850d8e35a45ec8d030aae0fc40928d3919fe11d42368ffd1955340e6938c3b01f603f404b8c931a062f5c5ec8d27187603ec07e8d010d7e025c3668285024a1b2486c8cd91c9a33fc2c590df1b3a34c46e284171d2a1b0c1ea8d829a07349c61d80fb01fa340404b86cd050a310409286c71ad232547c78d031e1e1b243628cd90b1a44228adcc8b0ad234527fec6c90d7e089c67c8e4d1ab20e2c7fe8f291ab6105c6ce50d98d92349c62080970d7e10242068407081e0fc41f78fcd18763df407d80fd0bfe340c65586c521b233e27b3c1771ece1b0a875d0eb22b634c273dc4711cf5310664084991875343e47a88a519ba37dc5e58d0f179a49da687c8f51c1e229466e8df71796445c5e68ba49ebb49dc7ae4e55a2b63502664c6d10d3e332281ed257228d473e17691ce9f9f1b443478fcf2079358e35f83d51ac638025f9c6bf07aa2fcc5f88cbb071239546b1cd631a1d422662f90890d823104758806b034a46ec6c5cc4123ce1594280869f1b16353c74a86bf07aa46f42a68c289883479c2b2869f1882362c6df90c91d2a31cc69d51f3a3e638ea63bce9b18ee3a2a6cbd0431b2d422635f8d27034a1b2c8448d271d6201ac2b385010d3e319c92c8ccd1712461406383291c852e2634f850121121b2c6938eb100d6319c5c49259199a159c1ea86cd1a4e1b2c367925904b63ac403580cb05f646140bf8fc90d961b3c92c8eb100d60bec74d82871aee410c6da918d1fda362c0238ef71ab642ec74a91ad0d8a04ec6058d1b0a8e14e47194fc9a3e23f248ca80f1192607747c48219209e38ec78a8e6905922e4c8d68d5b0cee3fba666c6cf1a4e3ac403586cd02e2054c0a08ccd1ab62e347758e9b1aee36d2775c6cd05f64a348ca4b898a021a7c5c48eeb1d363c725c4cd271d6201ac5c58b8917061b2c12d85012112319c5c785d70d3e3a6c6cc8e7117361b2c78b8fec971342246938eb100d62e2c0a98b89172614042b386cd05f6319c5c786cb019638ec0ee918502fe38e40618f171fd9319e181830717152e3e34f8c2897132e245c75089a1121a7c7f386cd03ba0f5469386cd0d961b3c92c91951aee362c7f68c66a113349c758806b0d9a032c17d85010d3e42247208e9b057e0b0c36586cf04b635dc1428bf9050e488464990ab1b6a49648c680471ab62e445c98b951e093b1666786c1116e37dc7624b8f971e04ea5fcc6cd05de0a245fc4f5d91ea46247ae8ba4978b23d491d8ed317b6445c45b86c1114a37dc8b48bc49d9f1b2412d8ecea23f01ac0d58327028138c66aa8e3098e71af435f83f118e539268608ed91c92321488f9013234e2aec55e8f6d1ed23e6c88d4dd993a649f27d2cec71f4a376292bc8b724ae1b02880d11d203a440488c52a79d2a1afc1ea914ca1cb068c8724d07825a341a758ceb10d824a9c5b584790a4e1b2c36786c70d9a0bb494f92111d621b045b592a717aa1afa908c6d1050a4844680928523f21afa5eac69f09e20f545ea4b6b8d961b3c36386cd05da4a7c5b58cad01fa406c75886c10d9e1b1c36682ed16d632b4640827b1dde1b148d58f3d01fa1afc94f8df90d961b3c04b86c70d9a0bb494f8c930d91)))) (q (q (ReplayFast.packedGroup 6 0x1afc11190a104321b245ce8b9f16922eb463d82190d922d645ce8b9f169232cc5da8e9f048e330c5b98ca898f7478463d8f511c762ecc74f824719862dcc6544e859d0a35540c08e7698bf313c62f86bf21e23fa48cd862f24322e7c11182190d921b1c36682ed1a86374c83a91b323b22da46d886c50a7a34428f9d1f31c7d36060af81631ea143c690c8223173e086436486c70d9a0bb435f85671a4a0f548508b9d18b243c46c08e95235a3dec83890351a3646f47b58e0b196632d42fe8c5f175216546db8f451f0a107c20d8e2723b248c27c2c45f0a5a149423c8b730d81350e04b8d26a3b711c432d91da986b22947624c8592122d848884eaf9d5e321290cc227243146568b091949a833a546a05195812e465461a8d431d3645026a1cd431ba537c661a8dd31a8730d48508b730d8212642b2825f1e1a41d46a086bf1d2a0f548d88d1b1a863dac2fe8df124c63a847c282dd20f649fc67b8e2b1dea154423890a7212533de67b86d0a4cf465412f821b043a499c10c90a11be632bc74d904d1b1a3c5c2ef91b10d7d32be10e82191be646545b986c10932499c10d825f195e087410c8df3232a2dcc36092670436315c04b9088995f33c478b803b195e350484486bf08f6454c6ef8daea32b1b2410d821d24ce08646f9919504be0254727803b214232bc6a086bf1d2a0f548d88d1b168e1b0424c86bf0ace3a547f481fb16c63d6c6cf8e0321763df46288beb095d4656625919505121b328cad1950d82465c3648dd31b1614f48a95089a32a428412f86bf16d246c435f83d52142346c8448d25232e15947bd8fe71ce631746cf8ced1fd2462a739cf7d1c563d6c739847919423a842928e2718e2306c0f58caf096538ae35f83d52142346c7bd91bd1c5641b429c8c2aa2a71b042b291531ce537ce7eb905a9c571b047be86bf07aa314465d8fcc9c9f011c77b4b7f9d62349a757cd031d5d3a46368850b1d2136c66d886d09d9f17243685089a1121b4282fd05f0da13e067c086d09b5f36bc3684d2d9a5a1b42708ce110da1362e6c586d0a1431a7c3684cc58b921b4268ccd190da146168c286d0a49b49343684ff39fe61b428f0d1e10da1353e6a786d0a35f46bc3684c358b921b42859d0b30da141ee83d86d0a06b40d43684f499e921b427bdcf7b0da13a4e74986d09abf357c3684c0b8c661b4283ac6a70da13c3635486d09e3b1d24368518b9b021b32876d119222328946f09110a0e71afc83986c29a07340c3654cf799ee1b2c24c8db10bfe37c467f8fcd071243b45f59061231536c634f8e93236137a68418de89a5b1984696500d914a333a6a5ceb1244e352a733c2df1ccd2dee5a88b5716b22dea86ace151796229466e4e159c2a37dc3604e159a4e385436590d5024e151480650d5a1aa36c436750d58d9645843688d27012e435478e8e9b034a3c34361869f20ea1b2c8b086d10b92435283ac68f1c3136be74a8daea1ab1afc86a86cb22c21b443678d2720961b2412d809701ea069477d86c30d3e349c7c790750bae3a547bd91b1181630d466250d58d96349c04b8e150a8a435278ecf1d0d8d36be1ea8cff206936c607a8df70d81408617a86c6a0bf1b24347905e975704945d586d09c2b38546fb86c09757049c08c8bab1851385670a86ce97571a7c3614e159c2a349c3658bab1d363c743634baba2c21b4482586c30d92025c5d590209c2b349c36586c722c21b4482586c30d3e025c5b98f1d21aa3a6c2e48e149c231a7c6af8e10a0431b4434f8e15199243527dacc81093206525b0c8f516c1485e0d292171f69431e93c9165218e451a8a6c6bf07aa45348108bdc96d3097c8304d039a061b3a857d0af16d146c61ea90610bed2d8688c8b61220145863678d039a4e3ac409281a5012e340c8b08d2723621b146d890c2a2c31b2410d831f04b645840358daf21423b3c5bf8e4e9b631b1c36682ed050a36c28d8c6c7236238ac6f986cd04e20a141768d27012e34c46d88c16a3631b1c366828505da04946d891b09c571b1c36682ed050a349c04b8e2b178636c45df4e2b8d8e1b3414282ed1b6238ac5de8d27178236b48af8f9d024a1b341428cd90d8e19842c682ed1fc2340c0d280970d7e43d46838d270d8e378475888f5106648ec7698d03103e445488b8f9d024a1b341428a9b13a63aec04b85c91b8a3fb452590c31212284451289bd17764a448e58ebf2312451c90090b51f4a49f47b8902d1e7e40ec5568e489a0f305c82583371a0e3c643608de7198230748c88ef1220e19ec29d83d1227a320c7048f111c9538ae36682851fc2349c09286bf1c563e7469381250d9a0a1466c86c70cc216341768fe120960cdc68386c10b9234846f38471183a3bc48ed8c550cb64a347eb4e2b8d8638ac3618f9d024a1b341428cd90cc216348ad86bf1cfe163460e86c30d3e19ec73d4e7f9cfe414c1ea919e9c5738ac8ee85c91c1a39fc93586cd1b463d3c7f08d531f3a349c75882851536274c419923b11ea3b4c75d92a9144a28445dd8bdb222e292c86189bd1d7e3b0c7fb8bc5216a459479f8aad1d6949ae18c926a982f3e7469381250d9a0a1466c86610b1a3f848ad86bf0d862eec1ea8e2b0d82477460b84790c86306c6a251dd87aa43d467f85f69bcf025c67f8de71ab12eee78e86c69f3b1b1c7ce8bbb0d99) (q (ReplayFast.packedGroup 6 0x48dc66891291eaa31646a08db11cb20a1c4de90f51e2a389c7f19091186a3fdc81e916b207e0a748cf516ba2c245aa7aacd27126a2dfc47a883324763b4c3668f4d17b648dc8948cd112123cc445b86c91bc228441768b4b155a025c7678f551896018c4529257186a45a482b8ff7207e2d3c45b8833114a45a45bf88f5186a242492b923b1da62f6c91b91291e621afc76786c321423a6c13d8a9b205a34b47b59170969f389c5a78a9b205a436c5b490611a5a1b144de89d320d249e47b8910f180a2d5c86050dba05a2dfc47a883324763b4c5ed923722521afc3618ecf21423dac8b8c9d322e2436c8a7903b226a43bc8888ff11f8e4402696cd271536378404b81a516fe24245b486c5137a274c69692791ee2443c7db910521813d3669380971e9a438294fc6c71a4e1b3404b82ed253e45143648b739a4e2dcc36084990d7e025c36181a51e763a948b08f809d4b3b3c8508dd3207e4504786853d20ea3a9474d91e11be235a47498d110d8940065569000a1af289455690d7242e400681d912721dd47063668aad23822a6c8004d419a4e1b2c3618db121852d3e69381a516fe0a7c14d813c9a4b349c0938d251be52d2e6938b4b169e04846f94e679a4e1b3c36481a51ccd3b3e3658fed1d9e1b227f6cd27012e3fb26a1c6cb1a8635028dad1b51a4d3f1e7e390bc9927349c5a48b4f1925478681886c3214247842b386cb16e61b0423d8e6b229a350c6a04fcf87f20fdc7e750419a4e01ac0b9904116f5339e54d86cf142628946739119207628ac63c86cd1e12365c8138b6d198d3d167a28d26a1832a6c512921720763c2486091791db2404a7a2cf451c8d3a468b08e909be345846f84ecfa2c23b3a82fd16120bd36be8b08dae9a5b45846964fcfa2c23f3a63bcc770d9d42868b090a0998b45846624ef1a2c23bc436850efa2c243ba800d16120013a968b08ea4a28345848a05185a2c24612926d1612499488e8b092229fe745847f951e1a2c247826a7d1611a9d2e1e8b08b86999345846644dd3a2c2374a8d7d161235d42ce8b090b2a0f7458483d4e93a2c23a4a605d161181534968b08d24a0634584818503fa2c240fa70cd1611c3141d68b090749e1b45847864f1d9e3a45868b086caa44b3f8c9128ec6a07b1b245089279229d43b687686c8a42f28946734c2791ea1b0c4858d4d184d333e4528ccf11ea1b0c4858d4d242e3cc481e51e7a3ce24d2674c6bf19d22e049194d059a0a3f3423a8f4a99cf339c9308f3ea03301ac80c8f4f187a37246aa5135a26a3b6494b8eae9b0f3fdc6c38cc724f2335c8544c07980e229466e4f099e124a747998eaea21f443c7b890b5144a431c5b08f3f222240ec68150e997a643a48c790511f6d453e6f0914e9d8f28947634e6b8d7e1b2c2b283f90716350c73551d39bc2474a876ca1121d9340e7848d02a0273abc7b690129d8f3b1c8c18de125014056361890b2029309e7988c26a44f04649138fa916f611d46e04b8b80d605c45c58b5b1f6e37028bcd17923aa3112613d1471c2a309a6aacd55223e46da6fbc8a519ba301c3608df7116e2f3493b92ac9dab40b476a8fd31d5d340e6818dea9d633ac46934eaf9d5e340c76d514da29a1b0a723ce470d79365e6cb86cea39f473c36752178232485a872c11921c940165bf9004a20344043635137a26e349a913cb7f244d43c65bf88f51c1d3d7647a8f5ca11b445c668908c9b6336c455686cd1a4e20cc91d90f116fe23d4769893504321b246f08a11144a088c5ce8b9f1a8648643678f2d201a22dc5e288a519a23bec7629169137a415c93c8ff71e7e346c74a86c713a6292c1768f7120762d9c74b8e891a96321268dca251bc22dfc4198bc5126a23d44528ec524f23cfc45b86c10d7e06943678f3b155a0f548508c591a363dac7be91fb249a45ac23c8f491a32433c6af516ba1421afc1ea8d1b106645ac8de8da51496207c81d92131d2e3a2480e91109b63349c6a190f10d9e47ec5258a9b144a086450886c91bc243c449a8b7f11ea20cc91d8ed3114a333c88b912919a22e7c3668f2d1d8a415c7fb902d2432349c1118d430d7e36c430185ff0d823df40d286cf1e7617f481f8f2b155a0f548508c591212495c73c86c10d7e378451281271abe3ed41c58e810d8e274c28a927d12423cfc85e903b220244447444e799c3239e47a48cff18b6498c64091f10d8d498e93189d3189249f479f903b200246fc6128c471dfd47ee8fd8d2b0d8d3cae55690f11a4e0694419923b16fe23d476989350d7e08643648de1044642845088a25173e31646a192191e562a6c81f8c29175636c47098e111f7a416c0cc86030bfe1b3c80686c11902322c668838b114a2f147ad8f7d1d8a41fc67f8a4b24c63a0482b83791d42145428b8ff709622484484863d24ae2af485e90ef1de63d02795c6cd1a4e43c435f8223214208643648c591a86486481f8bab1b62384c7088fbd20b6180c2ff8efb0c8218fc3608c811efa3cac3624efba3821b1a6a5c6cd1a9644aa79dc56d1e763bea878cd270d7e088c10c86c921e20fdc1fc927ea1e31b3c35f8567044634945ce8b9f0d9a1b1c17690f11fd232247948e1d16ce47cc5d48c5f0166088c10c86c916b22d245a68d811cb601fc6618b7319512d6635f85671a4a0f548508b5900d23a145ac86cd05da) (ReplayFast.packedGroup 6 0x462492b9147142237647cb8ebd20ae474a88bc935180e334488b8833225230d482b8ff7205a3ab481ec6cb1a4e292c3648ba30d8a26fc12f903d1f8640ec78a8f6d23813ab63658d270d9240fc04b8d4f034a2e8c2c68ead0d9237f449a8b7f11ea412c7078c07222e44a46688833186a415c5088ba318b62a6c67f8f6d1da93ab67498ead215d417e69386cb20961b0424c8ba30d7e15a4364903f012e353c62d83f120be477c64a90691ca9324e69386cb0d9e496404b8c9317462db45c586cd208647c278ac6cb1a4e3c5404b8cc5174600f40d2903f18b646d472e4ba39a4e1b2c04b8ba30d921b3c6498b8b23463a6c90651a39e76349c3658a4b17461b3c8d189bd0d92025c08c81a519262e2c0cf8cbf20962dfc47a8f971c1e20cc8f791171d7e2f1436092591be637f47da8de50cc23dd48838ccf22c2362a667cccf244a284c93c8a25153631847f690751e1a14f4257918f09b22e6462e90189fdb1b2c5258d271e762e8c36791a3137a1b2404b8119034a324c5c5819f197e412c5bf88f51f2e383c41991ef222e3afc6a692591be63fb4664890b1e6246246679225142649e46f28dfd18c21b047da8a2515363df45e78c5d18ca3cfc8004f7d9e761b2c6938097034a3dd47f6811920961b048c78f7d0a6e3c046824b878a862e1a5d1cf3b1a4e1b2c52586cf1bca37f43308ba316fe412c45b86c11a1e430c4de88f51c2a229466e8bcb012e04640d28fb5224e46bc7f1904b1bee450449a8c0a9fc73e5c70791171d7e3f8c6f0858d244e284454d8a251fee40f48004c0b906630d28d7cf3b1a4e1b2c6fe86cf1422412c45b8b7f11ea3e5c4de8e0f1c2a229466e8bcb222e3afc8d7903f0b1a025c08c81a515361b0474d8c0b0d9a2ab48f88d0f1fc6474c93c8cb30d96349c4de8a1116fe412c45b86c11a1e49e404b8c551de242cc5f3916699673f5c0ee8cb323b642cc6fb8d2b1b6206649538dd49bef412c6fb50b3a07e163447a904b19fe42cc35f8daf1bed2e8e3658d271e7637f481f8de50b1a2dfc04b8119034a324c7c78ba320b62e2c23a8ff302e6067c322909b029a052474d8c86a1873cec3658d270d9e37f481f8de50b1a025c08c81a516fe430c93b866119262e8c5c5847518ee191293bcf3b1a4e1b2c5088b7f11ea412c45b8e0f106647bc88b80971bfa3e5c6a68119034a385454d86c1114a343c7da91691d7a49dc89390a90d963cec6938b7f11ea3e5c70786cf106647bc88b8ebd218604646fe8a9b155a465466790571da942a649a90a920ae2ab476a51279e76349c6f286610232412c36091271e0e31740b990e89bcb3cec3658d2714962dfc6a688f5012e046470a8dfd1536412c45b86c10d8a26fc12f8de5247a405435f8d5910661b3c8d18c6b0d9a2ab48ca8a11121622945e28ccf1fc6489481e8ed5205a40ec7839137226a347c888881f1d4d468e3658f3b1a4e025c12f91a3215606943648e6700d6324c8028b8b21ca35cc8224c6b8d963cec69386c5012e097c8d190ab1ab22dfc08c81a500d640146358235236a37348db50159e76349c3658a4b202a24d45bf88f52096383c41991ef222e44a436289bf247a379412f8097023237f454d8d590d9e499c61a86c91422489481e902d20763dcc784505b9e76349c5bf8119034a01ac11a8140a02b20cc8f7893516fe23d448590151e76349c3658a4b16fe046482d8dfd153624d447a904b1c1e47bc88b9129137e1b1491e8de5244a40b46a680970d9e2d2c07e925719e642f481e9265207643b47844dfd8d9e1b2c6938f3b012e42ac3668dfd023206945bf8e6d05da09ec69e8e27195a420c6f480631fae07748958297052a050a5c5cd270d963e3c10e8fd6a0971b2c79d8d2720961b3a874c06921d13b566ec91d39496474c8a78ed49be71b2c6938f3b023237ca6f4cde91e7531866938f3b023206945bf8c610b122e2c8208c4ea0333cfc8004b6d9a4e024c5b64cbf9a4e3cec0d28b7f023232fc0db81af20320c9c8154f739ee6444279dc6cb1e761b3a779cef322c93cee5128d270d7e025c36181a51e763b3c85083d5253e2d145a480fd1a4a30548c28d61228a1b1c5b986cca28b1b2412d914520c21b048398bf1197640842a4853b217612ba8c2cd270d7e025c36181a51e7642841ea929f168a2d246928c15230a46c4693929f168a2d243618d250d7e025c0d28f3b21420f5460a80fd1c32349c5f38c5b17a62dfc94f89350d862d145a48d2514961afc04b81a51e7642841ea8c1501fa23d4419923b1da638544848d470d92284c12d906117e6358c45c8fe92042435477b86c713a63cc491b908d137a22948949169216a361c84a91651ee232b454d8ce716ae435a70cc6c10d9a45143648ecf0d86428481f8e191d3647c436351b1a362096c69386c30d7e025c0d28f3b168a2d2469290a107aa305476786c917ba33fc74990609ac3349c35f80970d86069479d90a107aa2d145a48d25182a461476791b104b61b2467f8e92a3631afc36183d51d9e42848d890611ac145166938bd30d7e025c36181a51e76096c8308bf29a8f1b0c5a28b491a4a03f476786c3214240fc3668d471c314a7e6938a4b0d7e1b0c1ea8097034a3cec5bf88f5106648ec7698ecf21421b34556929f126a2d2c36382ed228a1b245088de11e9a1b0445b8bdb249a))) (q (ReplayFast.packedGroup 4 0x1b34707903f0d9e2e8c8e38c5b0d82126491c8b7f11ea309c84a922323ce3a6c29e8df11ad2418c85986c4a47320cc8f79239200e2e8c8e3916921963d7475e90571eba37f47c786c9155a383c78e8f0d20ea2e8c35f904b0d8215a4818903f14222d4454d8dc91e764284911907b1f9e3b546748c0520d2350a79dcd2714963cec4858f8f1bfa2dfc4528a9b0d9237845128a111fee40b47ae8833206240fc5d18b5316aa3d1c8e3904b116e1b048ce881f23ca40f26e4cf5d1f1e28445d18dc91de6453a7aec833200e2e8c8e391ef22d2432c5bf8f5ca2d320cc82588b7114a45a28a7ca4b1bfa2a6c7c786c91bc228945088ff7205a2e8c6e4914f20763c2487689d322393e3e6938f8f0d96349c367925904322db46788fd7239e1b325b6c6cf16da2e8a707ca4b20962dfc47a8e0f1bfa2a6c5128c930d9228446f08aad222e1b2c6938c930d9240fc04b86cf1a9e2e8c5a98b5120961b046a691e520be1b14848825f197935363658d27012e353c5d186bf20961b042b48c930d922d446a68ff11d223a4c1fc8b869d27349c36586c9207e025c6a781a517461afc5aa8b5320961b041e586031d2641846ca8d831cae3d143624d4d8d96349c79d8dfd19261b245568a9b16fe353482588f51c1e025c6a78dd323ea20cc8f7890b1e62) (q (ReplayFast.packedGroup 1 0x292c6fe8a9b1f1e1b246f08a251422349c419904b1d622f1460390f1126a23d46688c3520ae3fdc816903c9a4f349c3659169209620cc8f78f8f0d92) (ReplayFast.packedGroup 0 0x3638dfd155a349c7c78eac9bfb))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x46004804000000020000000000004000000004004000820100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x46004804000000020000000000004000000004004000820100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x46004804000000020000000000004000000004004000820100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 59, 74, 86, 122, 173, 206, 215, 218, 229, 230, 234] 0x46004804000000020000000000004000000004004000820100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
