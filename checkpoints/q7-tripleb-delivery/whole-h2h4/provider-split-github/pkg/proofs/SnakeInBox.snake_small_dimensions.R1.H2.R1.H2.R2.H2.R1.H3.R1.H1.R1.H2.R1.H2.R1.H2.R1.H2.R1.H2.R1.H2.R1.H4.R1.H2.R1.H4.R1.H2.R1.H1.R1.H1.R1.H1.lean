import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122814)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc0d7a2f2)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124818)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x1762b45588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x123816)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc4581300)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdf5b724c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61cc3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xd55a3246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1161ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc658523e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043c861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x10415f) (leaf 0x11d88a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdc5b124a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe6dc6250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 15 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1de2c45788f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba24c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227448821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x121892)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5250)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd259d338)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd9dac248)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xe45c1380)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2e45b837) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4346)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x10915f) (leaf 0xbfd782ee)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xdcdb224a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac728e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe75c7250)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc758e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x122894)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc157b2f4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x124898)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be35c678c7)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x123896)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x121812)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xca58d240)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de3ac678cb)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe45c124e)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61cc3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x87)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb6565234)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10615f) (leaf 0xbf57723a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1111a7) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10a16f) (leaf 0xdc5b1360)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xce595242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x101177) (leaf 0xe6dc638a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x105147) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6604c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f891) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x85)) (.fork (leaf 0x1622bc4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba372)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1121ab) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5388)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb355f2bc)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19226444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc3d802fe)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdfdb836e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x128820)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc05792f0)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xdcdb2362)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622b44682d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xe75c738c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84c0f643f984b2094c0ea407980f228a212ec26504b90fae40e817b10450f6651289d30d750f5e100866f0b1616121eaca210b56189a1e9c2010b16177c2c243d18ef620721e6c1ed150a079a1e5c82515ce208a1e2c18114410f0e4da82d28783267457c8998877f22d445b81d8877b106c0d6815103c50eee3d089630f550ee615d89cf10390ede18d8303076b0b0416181d484bb09740ea43b18b5622dc2c243ad944218c4568862a875703b407781dc873f0df41c0c2b9056a07521bec25f05d50af615f82bd03a90dde0ff8a1d00da01c40ee8029008603a21b6cea51d690b261648d2a86d70b2469443698592349a1adc2c91a490d661648d228447088c61e4357844630ea1a3c22318710d161118c368687088c61a4245848a30ba1a0c24518590cfe1228c2a867b0914614433b848a309a123c24718210ce61238c0e866f091c606431f848e302a18ec24718110c660058c0084a309445d5431184a22ea2187c251174d0bfe1288ba4847f08fc5c4424984922de217ec24916ed092e1258b6a8457092c5b4422596b608941158b4c85f708945a442f5942e1d92179ca1b09150bc651689cf05df1df447342eb86260c0a174c5a50c5d0b8e31a858f0c1d0b3e2b3856914710b3603581d48597038c50e42c99a3e000469042c59826165c60a42a582fa2882146c07300d90a2e45c88bb03b10a264fd8936807b289c13c803d05010a1650f860f155e183213ac96311e109ce5c08b83049b13045114247980a080460342459846309408cc1190b6228b208cca21023228942d98a2c846f304c5398c14844f30fc620813f827e052c50f85db1441088e618820f186508865f88bef14da2f12005cbaf0016093c1288beb04422e6c5d58bbd0016094411f8beb04422fb45e88bd3178a2ee45d48273173108865ed8bd91722297c5c9400b84ea0a141288bad049e2e7c1268b8f04922dfc1238223044e08dc122822100163acc7588b0e8017002c58e422184422caa122c245166908de11b8b42844f089c5a9422384462d8a123c24716e10a165e08bae84eb0944127823f17aa2f5c5e28baf177a2eac5ce827397122e0452d8b82844b089459b81fd167108961128b3a84a32e841048ba2849f08fc1268b8c847f093c128823f045608945ae8b5f16ae2d2c5a68b47167602f459c425184962db2127c24916f50936126824b048e2dba126c24916f9092e5b2800316cd09265b981ff16e9091e111823f16c1088e113822316a1089e11b8227168108de12282371665091612282471d623abc586424780162c6a122c221165108fe111822b169d088e1138223167d089e11b8227166108de11b823f1d5e3ab4585423f80162c6211bc221164d08ae11182251679088e1138223165d089e113822b1d5a3aac584422b80162c5a113c221164908961118b2d044a089c7548ea71609089e0058b12844b08845904223844608947558ea9160d08960058b1484472c8c110ca19163d002e50a8b1080130024556800a843f0024555800a843b0024554800a84370024553800a84330024550800a800f0024545800a800b00145248006841f001452380068413001452280068007001452180068003000452080028403000451f800283ff000451e800283fb000451d800283c3286c50b8a3483bb286450a8a3283b3285c50d8a3083ab285450c8a2e83a725dc00541cf92ea002a0e6c8970015072e3c9800683871e4400341bf8f1e001a0dec78d000d06de3c58006836b1e2400341898f0e001a0bdc785000d05e63c1800682ef1e04003416b8eaa000a0b2c753000505863a8800282bf1d1400541578b9e001a0a7c5cd000d05162e580068283172400341398b86001a095c5c1000d04a62df8006824f16f400341258b02000a091c57d000504862bd8002823f13ac003411d89d2001a08dc4e7000d044e27280068217138c003410989c2001a082c4df000d040e26e80068203136c00340ff8956000a07ec4a5000503ee250800681f3127400340f78936001a07ac499000d03ae24b800681bb125400340d98926001a06bc491000d033624780068197118c00140c988c2000a063c45f0005031622e80028187116400140c188ae000a05fc455000502f622980028177001c22880048173001c2278004816f001c2268004816b001c22580048167001c22480048163001c2238004815f000c2228000815b000c22180008157000c22080008153000c21f8000814f000c21e8000814b000c21d8000814710ac00440a18812002204fc407001102761df800881370d1400440998686002204bc3410011025612880048127093c0024091849a0012047c22700010236112800081030884000407f824e001203ec125000901ee091800480eb0474002406f820a0002035c103000101a6080800080cf03ec000406581f20002031c0f70001018604c800480bf025c002405d8126001202dc08f00090166046800480af019c000405580c60002029c05f0001014602e80048087016c002403d80b20012015c055000900a60298004804f0144002402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x28722aac555143912be0ff84ae8aa7156450e454f8a9e28722a8c55714390cde2a88a1c861f154c50e424b866e0c3c5fc822117de2fc45fd856517b62f7c5e4824b175d0c3e1878601061e2ebc1258bcb17660bfc0c0827305fa08ac2b882fb168a293c5a34601978a2f245d7824a8bff08340f745fd9ba612946ea416d82da287a2fcca21022a062c0c345f798ea18f463b434d869a0752072c0e514390ba6510863505d115c62b88b588887110c73d45f5888639e2187c30f17c909ce1398b84830306045ca45db92b624fa2e9c25f04c625b449b45cf94461b3434945cd9cae259c72c45cb9b1e0abc6c845c999921b4466545c794461b2c2c786968b8b288c51c85b10d9e1a4a2e1c381062e0c222e0c00503b916fe68282111a0516f666b8cd91992332c65e8a87196916ee35d8a2484fb09f451345b9944e0a04526827c8b6f08ec1694487847628a2027c04f090e28722dac94b0a3916ce20e81ee830b061451045b19356269451c459d945626d4514823b06bd166e1838a95060116464b68489126d160e515823b07d20d7a1ecca2509a60f622c0c3b302660e2210ac5df0bca0762108c211042a289439c8a1c8aff07d40f2457d83ea07942bdc1af035a0752198c32f066228742bcc4d30a9d15ce51085af096911961708a28863317c42f981d8849f28ac1a4838f06bd091e0fe8464848b17b42f481d8847f288c34b8acd0d2508de037808d03a9088e51285a70d961afa005c2370ae6088c12282491842091c0058baf047e2ee418c82211799002e18c8221049e2f445f4800b180515ce1138c4a846f317c62e8573189a08dc6274573849230741a083570673089c6244249867215cc1878be90492093c5e9457397fe0c3c5f18bd917b62ff45f88a6f17dd0c3e1248bcf175e092e1128bb48493089411f8bba844b0c3c2b985790492092c2b882248af309cc5c3457383022e5a2b8c571143a2d542438b568ae32d540278b568adb34440038d128ad3352c0028d4c8acf289c6ac82631ab50cd62b38a1d1bf20cd46fd45679bf2223c6fd4549944e159c2a48a2b1c9a25547274567943e39341d38e4e8a9339341d18e4e8887110c73b84d71ce9110e2218a2a86233a5410f8e9684a33a740048e9e849f08fc5df82510302093c5cd423f86221524139823e8a9306045cc45439a7a1dfc69f41b3836628922a0ca23135e165434741819722022c5c9417d97de2fc42ba856f03c101d6510817d00ea060229ec1e10412077229dc9af0cca267229cc46f0c2114de2d2862c8a47000412d85228a6b1f0451c45338f561ed423d853103c21eec51c45318f72145a297c9ed129a24e2295c95d128e24f2291c231045114865118595144626bc38b86948a3b24fc57589388a3712e434c45198d2a288a28bc7bf03c11456452850f929624f226cc4d909d106d651581c3036a234a286c4f108d6119227bc11901161ae40d944eb89de13c40ec43d587aa0762274c79b0f420c0a273ca210c5604a407d81e0823b2874082811d0aa113963468a228253288425a81290c55138e15982b103b913866648ccb0dc2288a0ddc1bb1449137e4e788af1329137645388a903b1136e3058a1e89b30c6c51344d79382288a26aca1d0aa60404261c55f03c1130619783048727289c140803d14560d9c1af809300fe07721c5c38b072628da1d5c77d104d00de1d581dd006e0352244c7990f3e0762027c489009e28821cac35506a607521c6c38d072a28da080ca1d0aa604042a744bf87d20d241ef44bd91a228aa202c827080a207225dc94b129e28ac11d8278896f38cc47e8e3487470e8c51344b58c4e2882256c213025e0f320e4ccc90392332a255c5770af228e2254c6550ca228e2253c6530cb228e2200c7e90801110e2218a28894b210441d81e0894329d40c1449f882a265224ec8b31162076224dcc7b192112664e787e10ef6125e4138abf1041039e0738a1c892b289439984cd0cf210da249c8eb15ca23ba210c123084103a650e821301d112462d588e68437398410d8e62891f2a0c0f24405820a1012245c20b084d11d67198e35121624340f044498efa273c224446d81d22872071ca1d14ba038a233c305153a0c02231c5d91279022e04584d5143911866d68dbe8433380c10c8e0488bb3a0422e445f8d8a289221ec43d1d15117621e8e8885af0b5c514445b91ee23d451c44598ba616ac1eb44579396271451c445591da28b2227c5551562155a0d8ca250362113c5114453945a22bc228c9d10b4e239a227c6cb0d8911064e78440889b224c2428432886f10dc512444b89de12ba224c41510391026334858485af0b5c54882d88227044c204444794420ecc1e24445927a2c0c49d44439cea0fc473b44418efa207221fc83d147110f6742821d1d0d10ee2d788e688731f8c14544338866287221bc9d10b5e1aea20ac7e3082910d64f98a128867153c5618550885f047c0f0442d8eee0762215c9ff115e250207fc0ff03b110a651688af05e1109e0d281e2884717644a144218242182220ac7e103b1061e0c38a20882314945618522881b04740f0440b943e182456a860686cb0d8c5488364881306dc0f04407904a2bdc40f4405839607820e0ccc90382332a201ca2d077e0bc2200c7e703b10ffe20f896507fb1094457893e8117022c26b8a2487f7)) (q (ReplayFast.packedGroup 6 0x1b7c39745178dae1b7c37086db0a2e28e2397c7c103c11c864ae894512811c7e2d3864a8e23069426b470b8e0a17562ea87008dcb0fa43724175943e05bc53881748927124c51645e18f561ebc0bc84e68bbb17842ee81d88e0717ac4b689368df709ec547827e837b18340de84bc8c8b164c32246f59142228c0ec46f18e0a1bae2f187008dd3131c366845f15a61902373c8f911f60782250ca2109420f12372c3f1132d1b8e2f1894b1285152612f814c869b0d2c1a642f59452289c11e895705ea15244ac46dd845e08a236cc02f0262186a36aca2700661b02362c2330451041e08b81068d87062c0c781dc8d83289c11d83a104f11afe1a886bd87d20f7a2dbca2907e226bc5158a2907020c4c2db44d7841607d409781ee87e3135c1f88a2a8b6b178c2da414d8062053430d46bb84da09bc0ea46b9915622b40ec46b78cca288a341ca27064a28a233bc2af144d19ce6da8dc88cbb36d46e246599b26369a2b6cd6b1afd159e2b685668cab333c67145e7999e33a22dfcca3197116666518cbe86770cec648402d805a31b22b4cc5318d9150e0168c6686b3314c633431f85f616fc6ca42fb85f615a46c042fb8a860bec18f83591a69150e2a18d6c85f7166417d867719f516662b8867319c915c629e865919a114f61a1865519750d0e1a1859919490d0e19d857119250cee146834318f90a36016833b18d1089e0ff8013057a0a32016c31d044e3152007c00f001a07f402483f9005901b60ff8073034601b2158c2b30f7a1f0c158853c8813179c45182010b561634204444b8fc612cc0ff8671099e112a2a4c8950ed9110e504874086db281c32e4225844a1a0a115c22517be08ac2a48bf6863b089418e836d17c1086e10d844286d70dac221467f86d619fa35ace2f1c7d1abe7188e3c8d5b38bc71e46ab9c2a388a354ce151c411a9e6f583468d4b373c6f046a39b9e377a350cdad1b811a7e6c58d9e8d3b36346cf469b9b1a368234bc3451aed0b2667782c88d2b33c41644693998e336a348ccc519b51a3e6638cdc8d1b3264657400b80163222343c00b190d1a0e5ef831c844b1a0c1128bb68d072ecc5e542519d1e09421abce8d04a10d067478e9286733a347494249849231c2139c24918dd002e124800b18e5092e1398c5684931a0c19c83570682092c1248c1e8d0709cc62d468184e63162128ce9104a110f6741843c888739cc221467f9ce2110a2face6f0be919e673685f48437392c10d436b9c92086a1b4ce4506d50d6e7218368868f37dc1ad43359bea0d1a10ccdf304320cd46fe42198432381a2dfcd7d0ad3150c6b443459a760d1219fcd39067d0cf669b833c8acf34cc18f454386b2159c2b48d310a8635022b4c5691a9d159e2b38d5c8593340416442ff99fe0bfa17eccfd05f915b667c82fa86b319dc1ac856d19ee16fc683456d8ada345233bcce10ce7333432cccb70cab32842cccc8f0ae331e41a1cc650677089c628431d97ea08aa113c549044e0d0c19d8c1717e60c72113c227188515265ee836d97662f1a0c0cb4703010c465a2818084a30db412883111d3509461288ea286db0db42a483111d3115261288ea08437086c72f85491ca9086e10d8e6886d70dac72e85491ca50dae10d8e6686d30da472d85491ca10da610d8e6486b70d6c19a8e0086b708647054347868e0cd46ff4347843238221a2c345068e150c6a443478ad2355a1a2c5671ac90cfe19f83450a86351a1a2c5691aa90cfe2b38d62867b0cf419f85431a890cfe2b48d52867b159c6b0431f863e0cf42a18d42867b15a46a8431f8ace357a164c2c9063e16fc687431f8ada347217fc36b05fe16fc68642ff8ada346a17ec36905fa16fc68542fd8ada346217dc35b05f616fc68442fb8ada345a139c273068e092c60d833e84e7089c623422b84560d1419e831f183108ae1138c4483030bfc0c0827305fa08ac17d85708a6b16645114533915a163433785848a1b1b2436686cf0d9614cc3b981e108f61ebc298853487ef085424481d9090214321d5c3f7075628b229bc13d0afd121e51086350a6d0d9e4d78a2b136a121c1b3465383fe0224036459d935e167221ac1fd0a1900260048434889b113450e41b1834a06c21fec41f07f919464a3895b12790b8e1718a1e8c9b084439f43b184020ec2210c1e514f607a2073c421143d038e07180e686cb0d945154459916e1162325c6c31449192635f8a248c8f1a4c51146458d22288a321c697144519063608a248c7f1af45124007800e1d32316c62d144118be3178a208c23184450f42d385a628a231ec0010ead18ee4748a2c8c6323c4516462b91d628b2314c21d13d5189e4738a2c886323bc516421f843e10c2276c20909d908a600082288947000c251435f86be28aa083c201020d0b461688a2885ab0b5451442db85b628a216cc2d91451174610785d08c3b07fc036427984f2289a30dc1fd0059060e0c18a2084ef09dc513461986ce28aa1aec35d14550d8e1b18a2a86c30d84515417f82fe28820bac175143d05be0b78a1e82e305c450f417382e6287a2c2c2010b0906e60dc8a2485030a04513427f84fe289a13dc27b144d183e46a8a2a8c1b235c515460b8c1a287a303c607143d18263078a1e8c0b182450f460391b228aa300c21f141d15660048a128aaf1a3c51140e181c2) (q (ReplayFast.packedGroup 6 0xb14343880518c2200c282800a900b09cc005480382ea31322e6ce0d117a383a162cc130b9a304c60a8803058a288a401c111143d1736515853518290c462e68a2c8303200c0c084710621200e50f8a27062200fc0c047898f12289a400cdf1064a37ba282c24b0491133628284cd095d1ffe10987ce809304ec02447fd83f61d0c2ab47fb8292052c49c43e187c210c23fcc047110628723fbc31706191fd650e85098a0a14240ec47f3837e05e440f475f93ee1d7a3f8c1d9093a16b41e9474d8e9a2892024c04901f1153e4fd88a5134105de0db8177104d0cde50f81d9042a162c07a40f9805e186a05fc0d901f20cda05ec0bf017a153a06bc55501ae153a3f7c9d30f411fb62b0856314711fae51688af12c627443b9863103861ed23ebc24d05ad19163eb8ab70c891fa650e81e108f613523f3ca1d0aba131c2aa464594461b2c32247d794461b2c2c985188f9b1df447947c7874628aa0daca2b08f612040f081d90b1a06d23e0c5610e1e14b23c7c96d090a1eaa2cfc1d9048a167c3c747858e361c4c0f3812f143d0c965148325144d1dfe019861a8ec7025417381dc8a432874269843287c3062431341e987c20f7a0a2c2131439041626986c681130224036407984161e12034c763060e0c0c3aa81e900d201e40fa8a1f1116051408289631459041610581e3004a050c5118a2704b607540828a2900e616da082c20b03c6289c12d8025111628b43b0877d139e0eec3d08781103a209c06e808b020a1dfc0f0414594421cf44b68a2d05d2148203cc0690ec61d54183888b00f2288439e896d144228944e987c7028a1f5a3d7c63503c114863b0877d139e139c217c81d0f02209c08281e0840f134c40e407983d201a40fa8a1f03f614843b1842f00f2258c5164079944628a4183888b144a274c3e38755040e26944d583030f02289c130825b04760f0c03c80730b8e07540f0814303c6084c50e87cd08f61f043d747939c763894714444d84c2096c3d941e98ec61d541838069084207a4510873d0f26083422642b3856609da226ca2112da11323c9ca2112da222c5128a210f26274c3e387d687df31d40cc8c76845717dc6318358844b0e741f7821e84430894110822a8a4328ac45280690fce07ec0fa87431446287c4d7894b0a42042c0de860d02ae078407a873d027e28840f1820b085d1f9e3b18a2b00d2108451081e50bde1d544b681e9060e1134106842f0f9726bc511444d9442222c50e84850bc213242264793944204a42428a1d041a28944e981448e8707d43c98a228c9f35bc6c1419398ea193c63b417598ea064c63b4035943e0774361803502e910be51287630eaa0c1c445830300d2274c3e38a2704c2096c3e587e7144a274c3e587a1111610bc516877d12c61d0c3b047e794421cf44b687d78bc21e0423e81e08e8703743d5442f94461d0c2178a2901162874113821303aa050c0f147cb944a1f2c2108a210e7a25b40a247c78f8e28923eac4cf03b11e3e145878e8c5f28842d28431029e18ba3e9ca1f0b1e193c30447959c3638a23b1c31b144d1b3e3ca8a208c171d8c305432b944215cc2d786ce84eb327c65342679312261c49b4145944228942d1864b028a18ba103c96900110286135826703a901a6513831b0f060c1c181826104b6288c3d98a2500d2274c00187a107e226bc5148a2b04760b4c16d805500ee07540328361012a07745168371115e09d2034ca2311160c6c51289d30f421d0c1f889af09a628a45158a1d04760ccc19587d305a60b6c1cd839d00aa0754032806906c202841038a3684eb1df413a47b38342068c0ea42078f66081c0f347d38b3a0fc403282d300aa07523e8c7af15c61ec23e7c1f5025e079a3e6ca1d08f6134c16783368f97288c3658790885f2894269888907d6208c21786408f9308cc0ea47c78996208c08f86408f8b1df43dfc827020a20723d9c1f903e628da2c3c5870b091e9e4e984d307b204ac32047a193362c0c4cc47958b5e25942b986cf81b218ba364c6c90d9d1c7e51286cb0e3d1e4e2ca8a1e8f23288c0fd81f50a32163c50f4141828214623c6c78d14391e3e0ec85890b091e3610980e08d9f1b3c51c478b9b96376a273c0b50162037427347899a5a08f4697478784261e160a481e28db3012c36c4243848608a2075c0eb019a0cda3c1c31b0606098412d857a8f031dc441381bf0f691dfe2bd842103ea287c51181fb0b1e14642ab86cb00f2289430e848b028607523b6c20d084d1da618b830281eb181407a86088ecb085449c47639592136a3b0c77d12c61ed2232c46503b91d7e4b58558895b07d425641b1834a28943a38ac103611d7636681e089db1b342764759841a28723abc26b04ce15ea3aac307152e0c0a3a9cca719791d463a78ae308fa25b43d8474f88fa25b43d7440d943a134c41183eb081a15523a1ca250e861b34320474d8d9a132c320474b862e0c1a3a4c1e314f207a23a3ca250b461b2c325474582ae04e43254743944a0fac32086cb03c11d0650e855d099215520d8c1a5036228921c8c3910b011cfe26784ae87530ea41c4473d8bb217bc2bf8a1e8e7307cc10181e88363168c0d84735943a084c072472f8e1217521f8c3f11451042e2ab810b0a311ba65158397143e16544aa860c8dc31ba4512423d847a28a228bc5170db6) (ReplayFast.packedGroup 6 0x217413183028603222c180497d92822b5c49b497b944e0c4c11d803c92f3313c2b48a1f18fe32040ba8c6106b125de0fa848f891e079a4bac255117d25ce4eb855892df28944e886650e3e1d74325496b944212142b946418422082c32046eb93fa1ca427986ea924327f418c872909e61c0241ac7e107a110fe41a843e920328b42d789650c4d10d60548434917f0c4c185457394421ccc2b9484b943a22242904435842a10d23b2c46b0a591a4e4a587648d1f1a4c3478cc91996330465a8a8719651aa63d289388213149c08485248d032f645d782208b9b240451543478d02173219ec3470d510bf617e833c84e709cc6414789849232122e6c84b0b990d164258e1e867f0cfc3c483451af1226e19f8d748feb0cfc6b9471b8e36288a3b7c89b03ce084c3fa44dd89ba248237ac76f0de920e605480a50f4a2362162c0af11721224162863c901f203c515474389e620e2317c62f145906c60d381b085df0bbc516400992d600220fdc1f503f61d0c30444d581661352448c1f503f61d0c30246458c8a288a3d3c7a714491e1638387848f072a143c1473d8bd61cf2388c38f07420e8c50f85e30a391ba620e871084cb0e3c374414d84ca0532113c00d044d1fc605787f0906711fc45f436b8f7a138c3e1836a898b0dc444844b190662882257c6630962131425742258642089237dc6fb144d1d9e11e8a170ecd15a62b8856892d3084439483cc81cb287404380e492cf084410685bb8b7628924acc20d1449255e3d287a303b1254e4e7899e92a3222c43e8306929f0e741cd8a36813b027451b49358cda265a496c7270cea1cba2a0c7130a810cd66f38334896b121425a41d183a20c0a495c147124f012c30d492183b209142d486611225247e33287ee922f11c413c4915943e11ac40049138b1a1612155c2ab0501054e23f8152922328b447c87750c55243e1f081e0921328b408c8907915e258c17849058eea1b3c0f0490384221d22480c3610c3204441d1860491ab1fc40ec46bf869e0d440ea46bd8d7a1afc1a781d48e2f288c38b859511aa1ff246bc8d7145523fe197830c8fe302ac05386610fe123f634086a891e3359c6b748ef851a0cec24d817518c10b9e1738a2891db28740728a5508d9214644e89630dc51ebe6eb821990a2379410c44a798ea129c63b419b98ea066c63b475b8c721eba0a7c14f03c10b9e6e982e71ba903c65f88bef01e2204c50e447588ea28b237ac6f50eb618f2475cd8f15363642474c4b71c52386470d48a19442052445048e78efa0eea471c3131451237e3208acf0c910bbe4b182ee919b13ec25986631199236e09b813b03a923664b28245126d235e2ca894b0979235656d84e484c7098c51348d381220772468ca25196617240e4ccbd19a5002639d8008838307240e08a368b8f288c38985c6919f1f643ee81d8919b1f7426884ae919728ac4d7880e918700c446148c9806209e22deccd90b7a32cc65e444f889e2872461c1d50c35175e24185d708d6091a45fc5d7086922b666486db1995165e513827d151a09ea088c1110b2e287a448c36f145a077448588909157379c7158335114f212c70e48a187660a9244dc5130a22076244cca2904720b5244bc08b1039225643e881c847b08f451342d594520b6c52c82d4912728b43188ad10c55224600181e0911f289c515823b072521fe3bd863c90f7088c0f04875935e2682439c97105e1100620089a08a6b227c4e789a080b30b2c02c80e08223044429a8a2a81ff10641be40cb819605ac07f48719af636646b3856c8ccf0c5c15d8754834f199c0d38a24833f27444ca419d98ea31dc0ce819f03b9130e2ae84c290df26bc1e1823b145521ae513823b071e09e20b7c16d00f605ba434ca1d061e2af42a84867944e08d41404857890a0c3a42ac09503b9200650f859512961812385c72d0e151a9e1c0876886d7083c0f042c5847a289a125c2c518c6288450f8c4f02ea092c6358c7e86230c441b5468190021a9a1adc31106b5086640082188ae30b1434045678f12159a19ec7890679060616281810ae233a219fc789067d1a5e3c4869684e70b141394853858a092a016c181058a00b2124c2c504910bee162878903020bea29ec2c5030214f218fc181058a1e2418f8da68a87060416285428d570604162857119c50cee162818106750a36162818105190c76162818106390886162818104410d0e1628181068632fa346c00b0d1919fe188867e84370c4410d436986220da22e6c5cd0d551aa62e686a8866b200419a4347900237b41a348518b9a3842425c5cd1c25212627c84fd05150de61bc83a3088920e63838838908f050c0a381d482a713c42f6824682a305440a981d4908b16f464e8ca689ab287405a847909a91b6e36f86db03c1210e366823e907b28b40f086e70ee6115241cc72d0bd61c02419c17f14fa061a418cd8f05623642417ca2700621bea416c48512e21eaa415c42513fa1082412c25b04c2075240dc1370afd205e51289d10b5e192a381c9fd0e052056514831705ad204e5f8856517dd204620f837c901f227c373860c901b082c0f5480583020b14146849b067617dc631447385520aac51b446988e611a4123463f8cca19b451281a7041607b22ddc63f15b616ea343c319126d199e3338a228a0b222c43e84668017)))) (q (q (ReplayFast.packedGroup 6 0x29c41b04ab9842607ba38fc03b07420c6c4128282891b1b8438f81e086db0db424647738b9232d232ac6550acd06265168773031218c2407c8db03c9145e6648517199507166648ccb038a203a55bca2d11f21dcc3184107825a041a41ec0bb016a02e441e41c79992332c45681c7038a17024c1c79b13052ad61a28e2a85e7013c179465588ba19522c4c6610b112ace35f85228cf3363c6c889bf0cf12abe3bc882c91d711ec4344871950223ac438418983860622024c26b00912ab667582fe9557289c01d8a9480a301444694aa998fe29ea4c1c93b15fa24da4a0c3a30742260c49f4867854e219a331cd9715010b3e16786e6899b198c26645d1927a2b644a045938b4e23ec2c986cb0ba117d624d8ca8896b1cb425a445d893616fa1adc35b0bea117232cc56d13fe1962553cd711b050f56510824507a92a966cb8a811b6d18be195862e9547339c17e4aa1893632a465e4a5192260d72487ca270502294413f462f8c5e243a489c36f06e2077210eca39043a06322c4c5ad12250536023814c8b0b16242d08584820f06a4083463b945a169c486863a953b1c145114a9b8ada196254bc6610cc6076254aca27063609e2548c48914e51b4666486d1199525660d3866512b2078a547ca2d13a2293a546c20d03c51bae33a86ea94c307f41fb43638c320d8c1f88a6095171dcc3de87ac8daf1b5c51c4635943e18d42c786108dc722743714a89943e18e423784da950f140427a876d1439154e569855295072a0c51648a98bd216a44544a678efa299a407c6d103b9156644685588aa702d405c8492816f28ac05980b70b26203a0c4c1891491135626184d508f22afc2a94493945a1b9c31884930ee6169c0f04a8393b60bba534c20903c114a653485288e1f1c643878a3894eb19944e887a083d30fcc0f4420383e2080c0f54a4f945a29d40ec4a4d94ce28b2524c7b115661ed2180c87d060119e63de81e0840b08140f3427d8d9a1b2c36487bb03c1027633c845c813709e413e809b013923be5248baf11dd20165248baf10091966526865883032ebc52481808d4329343504461949a1182016cbaf005914f65d78a490a79150e5d785428d572ebc52486aa86772ebc524833a851b2ebc1464221975e088224dca4909350d0e5248baf06851a36524868c801729240058c99196110f6527843c88bb293c22e4a81949a36a253eca49192d29ee5248c9494f329346d54a75893a16b43134a73911212043d54a6f945a276c44e8a6d8efa18c2535ca2d0b4a23ec504475d8d961d72534c32504f1299e4ed890094cb00cc0074a638066275a530c1110aad297e444878e863f280c280870082af04ac0ab845485f729245268baf05f61964529831e94bb1ecc26b4a5b890a04042f045e78bce0bf2086ca1f0076043252cc67b117626a249ac9af126905b65498276821b287c08683a102d91bc6394865f0de1272e08089ca94ab289c1d0827694a723ac6bd4a4f945a39f44ee8e7e949b368c51482bb1b4916f666185bc933727f4457899c8dcb0fa41f886e51602266a0a0c15702811b4636881c7144904d62f781351441041e08681069493322c0d38c8c908b289465a8cc11089291e18d8302948b029c2418a148a6f107c29b4a43884a10744cf4a41914e38aa51ec0b9016a1b9c4858a2b071e28f2464c3231191093e515823b049d28fe32a856688e328ac11d8a3e807f11c401f8a1e844b07dc1124a3f87d21862449c23b0501175e27f879d0bad05e60bc81c3112528f61f4823b0692186251dccc9038a332a51ac12f03ea18fa519c20d0e91072e0bd81cb1125125e51687751126072c24b4a31883e01e2517c32f06091d7e442875e94370cbc1844a19883a1da250bc82115ea207a50ac4890fa1238e3f287db11c60c22509cbaf143a2f64409828c863b0c745d74609995232f43044a11890a22243db4a0f8fea361a18ec31d0442204c5ed4a0d89a620a2505c93f15da24f22c2c5f10b09282622a8ae70861138e6c784e31b21281e17e8cd319cd27fe6c7836b1b2127c64f8899493eb16bc4794789821a0d7a02fc2d300be0b6a17ec78905f9159e3c4856685ff1e2417f46958f121a52164c78905910bee3c482fa863f1e2418f49f195ba267a4f5c2af05010e8e1d18a2693d312a430349e7864628a24f2c8af12c625024f1c34d071e0e22430c8610605278651382b7062613a24efc20b03c5275e023861a9397220c2f043e787ce087a4e2c41b00f1270e50087db1329270627987070e0122a6454891284eb335c2de85c904e91b6e36d8a228caf31d432b8c76937f363c3e18d908c13335464e85be829f03d40a78608937b1e7424187aa87330e6451349b9945a189c57d863a936f11f43e187ac936b1ccc2d786c6898b38cc71a890d098904460888a22936700140f0470b940219b438549b19456093c1c7807f80fe18622b9c47f0ae526b637387750c6123b604388ec8ea319bc33881d889cf139c3a847598eb21d221b9c9a106e624fa4d4c7e513290e9e1f883e913390e8e1d183a71456252c50f478999ea1c6c67942498f1209244d38c6a8493092464149a798ea31dc6318a8118c1131671984c51c6926864b18a2c9327288c4d78556931310644c3c2b70ed1261611c835c930722945154191944e0e3c1188278831b06440c68a3690bb) (ReplayFast.packedGroup 6 0x181213dc03f04f52d2611782d28c8b288c4d786448b9f173c5114b47943e1c4c4004b459022289a5a1ca29062e01cc16945cf8972173a5a0c20d0f66078a59fc7db14521f947208a2710212a464b18a9095ff0e5c2cb47c7915e1f1a53bcaff127505fe53b817e967b04641524b159296287c01d8a2694732c544bc405180be014416d4541945616544d781bc85b30b641268541144525564d78998835701cc0d548b390fa273c3be87db0f7d224e2ca89af0c1906fe513838f112505ee0bd81bf0f591f1e4fd89630f3625f2293c9550f8d0c962968527049a0c94169449191662594248483f906e20fc51c46358e2618d259dc97114212ce633289d1078126e6516897113712cde0518aa2966b225c2364b339bb2086243ac66d10e926c6515823b13610f4644083d08f13013c3d545358f1228aa1c9c05f072504ce4d787db0a6901165108133076601120a0c10b0282078257fcaff12712cc60978135144225945054b2f83aa0fe4596c847124d2c562b88a2118c631ac58a4275994e21146618274879b07d41e64b1990fa1e6c3be87aa94f3222c440830681470c742b88c6b155232a41a180a314451e9e51287290f4d1dce29e87728d5732d4355417182e2287a1f7c88114f1067663a8c77033a287c2fb8a2107de2c620cfc675033d2cae4fd87db09bd270e4e789c28d6f069c4ef86b7144901160c7804509412ca63d989de964f1df444487aa964b0e845134b23856e26a2590c9d1098e1b1a58fc20d0f661d22314c5b10c512bb62858aec8e5f1cb4397407f80fe0d7a3e9c2e30fa60f1258ec3eb0eb91886108862095db1ca457646f18a161bc258dc4610d4527264e487ec8dc70c6c1da88fe881b035c206438b88e60e2c140414f829e1832187c9570dc504061878101059d2c660ca81dc962f28ac25ec94b114a12f2314c6291471188608c862105492c561158b1390062aa2428ca0310a12c461968304961f11a40ec4991899e2072428c79b10a10b3e47a88f7059d07260e48aa28b030e5c2c0422b8ad22aa4115895891db0efc43f45a1943a03b447645878b42161a2cccc9d194e166451140e5943a03b4072481799a60bfa28dc6cd0a3511563188ad308a91bf637e86ff126d09be4c8898d126d09b6137826c8f73366c3504573947e172451144378ae62882195ca2d115e0caa1a0c1af0e910cae5128a2d13a228842d78437102e0cac081834084fb1ee413e4aef86360c0a571c2110e9129e6269882289ab13540f0474f8bd627f4381870710922bba3a2c38114f10f8639385eb16190d0621883e10e8a0782128c34104a118b6510874f08fa18b2410c82315c62082586c707063d2c2e2bd8ab884db09b4584c57b0afd272e3be888910591dce2f387730301220e05984d48ca7288450e872d1106272a2d1c13d12ed06ae0d5865288bf28942d186cb08bd2c1e0ff839489572fc42558bee8c5b03ec31645998b32028a582c47d0f861f4234cc65f0eba1a62536c5af07c10d5e51689cf14d90ce619c83568aa728b42a9883c8e8328745168a6b11021fe426a87410dcd2b0650e88810fcd117e22f8ac10e8d23464688aa29603095447f4ab983ea04bc55c44e789ce288257ec22106b1036e06d80d495ab366c5044a7d9b86197253dc2b714f30c4c181480f85820b0c407480d825e20324ecc65f138126fe3318a81137e15b44568a3e8deb2874242873310951bae4ec8558879b236c1e6454f93a6153a334c7090dd5161645986690b091a5605480ad0de90cfe34a833e85930b2419f46978d2a1a5a21ec2c90d2d0d0621e8340867310f419c46a194f21a82522ca791b79282653c8dba84e709cc53e4249849229f217fcced05fd25666408a7a8b9b29c42e6459f8ea2167a464c66d12b122a64648a26914702945224861884a2182385c50b0e1510d60528434858b02b4162410786a2041a2c4c8a30b11198633088a88ebf1cec3af47f9941228b2011c88b00461fe4233437387460dca2b3cad50acd17fe0d285fe95f707d42ff4af9856e0c5c3aa4241848208a257ac7d10ec2013c44580e094c709845314af3945a16b454141a9835206ac41242b380720aca098ca2d141218c44ee84f6825b04c409681d48d571aac2b34a638262298a578ca030f3624da575c2c315d52bbe3938aed8cbe1c02575c3b50d7e041a533ca671459182666985e68147028c3044ae98b5610a2573cdc31b8d135650e80b509a90bf615b82ea8303060417e45b3834a08342d943d98b5a0f62324ca250b5a19843244ae590fa1d82548c77d15211f9e50e84d3145a276c3f3855501ae1b9c50486310b4e1dd426144fb89f613fc0ec4ae1818a076256fc31707021d5256dc5ab0a651b5e6648ccb09c21b5a24dc49b0b31130612a84c095af08340d2874895ab32743554ad1856e25d2562c41d1589292e2448a4a8137098c04d4acb8f36292a564c75d0c912b1e44e8a2a958b06945194901945a276c3bd88b112012b0e267844e94971df452f4173944a276c26987330b5e16ea0b8c173149605c2125c24b14f525e64bc8a7a9503366454045ff91b617fa086ca1f03ea04dc08640a38ee6334a04fc0a3013e28da55fca2118c605d417d4abd86260c2255dcbdb04412aae50f8a27074207d4555810d10491a06340831d0ffe2f12079cbf101e62fba538ca2b0c32)) (q (ReplayFast.packedGroup 6 0x287c4a5828482ff05fc15248bb91720a2c45d8a6096fb0c6c12a8a2e87f704bc1fd4b7b827a123a5bcca2118c217dc5b84b7784ea2ab208aca21025e045221cc3f10f9610e43d04b75908e277a0c5c18b145912d625a8a2092bf02a4052895e96af0454510446596ae11924dec77d12e226f244ac77d112921d644f887496e70e842f18a1e874b07dc20783a507cd152e2a3854b07751a7618b83028d371a6c34e8a531b0d215e42b8a1c96771df459d496b92e225aa1acc31d06b1156e26988890ab52dc66358aa896df209418d83028c07180c51545d58e4e17525b6c0730c392dae0998a2c901b06944064191944e0c6c0c8403d807a289a4c1c96d1305128e31c84a296d3330466b4b158ad607822bcca1d0e6615e237bc9fd0ded29a632b8a688def0c645b3467b93fa1bdc33e867b16cd27d64b289f483171b9c22a4101820228720c2c62b1459045608a818b030927a623789e890f32c541d18879144d0c7e384831e81bb03743da43eb89a622041f5431f8bc60c7a363c1e10eba132c3634991919a0c64586430f92ca0c3a315c5a7145a23ec44e862a90f305b443c46dd8fba2642082c72902090a1e511866d0a310906513825506260e0411786dd12ea0a1c487422d845a0902566cb691459282e02781190c4622824eac8890ec1257e18c8af090f30e8c58a82788c1f257c4a28a0a8ac728742b188790aa9180e3018acd0c1d184e2ca8612837332743b941b38be2162202dc1b30372016c361426584ca289a398c03f064915664ea873112c215625b4c96514d52d9e244878c95e3258c57848ad821e0d722e0ca3b0b8222b25b2c9a5138e1e82329ca21090a194a5b1c3a3071e24fa39fc7e30e7d2d865af8a2308960a2a5afc3f107d21b625aeca27064600ec36045e7871e0ecc1c4452995d214a22ccc7e5056e112c206c3bf15b906064028c9d0b7e0c7411585991446179c0c086d1115a00140ce412b8b4e1032093c12702561462536ca6d1459270e4e18a2c937f360c33189bf1b21000e36885c9115a28940018a3b03b90eb651084790c720eb254fc6671451295e0188a9e830b28840c28a57030d0f4626989db07a12d6e1c7896508c52c4650e84d311021ca4285855494d3064c534819c958f095458849438bc6176409f89df1441115622a8a2c843f258c244893c83f307e410f446387420e8c2318a1e925304ec4bb46f9914a1be23adca2d12c62ada305ca1f0bb21d6c305484b8bfa000c232414f943e28ac2ca894b0f3a08540a746ff84221c9c0f346b98d721be64d786d88a231444516408380e2020c30e451384be291a288c5110a02289c1668a288a2322bc28886f90dfe273c4d48a291022289a288c6f90a22144c1df89c28f970fc41e3899c8f3b28ac2ca894b03791a0e15b8a2883f7252c0fd44ff91b615fa1ccc3a314ee250c1c78ac685ef28b44b1835682ab1f6c43e879d09fe05544fd886282ab27ec0aa42f1803a20c20aac8af09fe289c3ce81550f1a097c341877d10fa273c3ed896312860e6420f827b009e120c24082f11442287417b88fe8f1b22bc4b1893682ab02943418a270f3a1df443e89cf0fb607f405480c50be62cc4457892914562d6c43e877d0be6289c0628b31125228ac457879d139e1f6c20f815512c617942f687ab143e28842c0878d0f96212a5adc7c713ca23644b18a1f074628843d587b7026a0abc1408a29045e2d6c0d3857b09bd2d6e3e58b5b083a212a5adc8af0fb62b74511484b83c6277c4254929818a1a0c513879d16b624a43d587b7055e06fc5144b5b8d06289c4f2896307461eac3db82af050208ec5144b3184aa239a13dca270f561edc12382af04f51a1e45789630d0d1f2e10985f30e921f2c521478d834e2cc2178c87d115e1e743ed84771166273c4b1878106ae0bc409c81e085ef0bdc3c6808b1039212e108884b14492b764e7895315ba26524dfc663137e1ef46c74b59899610fc4144a7d843229f46ec4b378f6601e2598c3db13292cb6452853a8047013c01187aa95ef289c12f897a95d314b453fc03f144d05c650f810f031605c2477c41509bd201640288ef143d27764ee8a2c930b287427a8881089d047e08f86e684e709cc63a824910a6313c6268a7f18ed0e2e12b838a9243261451547738ee6288a371c2550dc50c3e501830e8303028c0c0433b8cea2482051c33b01452a7e0088b2c91db0cec59b40ad815a23b2407ca9f101d153e3ed854e952319b457449d9814a2a42449c893145518d631a8a1e88a311445164997827a2cc2397c4f30e5d160612b858087c3197c1f049418e52276246fc39712811b664ce8af7132d0afe46f8a2483570afc0d5426b84d61b62375c7370dd511962328dd2845708ac4bc449f944e0c4c36a42f5834a080a166c41904be29ea00dc0a9015e273c24f4019803600640ce401d804200740ce41d38bb2143a046c1d305e900960468025059924d64528934807b0e3c01e4b49969228a20bbc17703c1081e4ed820696af083c2fe4827939e209a5aac0f502812ba64fe874295c325b45748a2c8b47107c2d146bb8d7626221c8c34d072126b60918ae0930b244c4c281dc88cb37541738464816b02e405a8a2d12ca26b25a9c7b303d52d4650e84c303c213242a84b4f883e1da2248c49114592d3633689af13392d2e50f8709122e) (q (ReplayFast.packedGroup 6 0x20e464f82748bcf0d242f34a9f883a27e254ec35908ba28fc6bd8a9b0ade0bea185c30b14560d24513825f071e1aae5138a2b14520fa418986aa95331de43f088bf9112081a45ac139085d1e5e2d3890d11e50c2e54c879702ca22fc4e78a2704be106451482b706260c2c44588b50ef21efc37389a106ad2a663cc80ac917f258c3cc87970ef2106406e888b144e097c51482b7117d22ce108872903c5124e2e784928f2f21f445987790f2e22d44b180dd0dce0d5a21dc9d1087525ce4fb896112e5298612f8aee89c7138c5134a5d863a2de46274a5784760984454468d98c21a32529ca6908b921ce56a8873148b294c6c14a3984b20752385c70b1439093e20d83490711056e088859514560fa412740938d86056c11c809306b9269e244897c92b322f4579431d863a2aa44ac89a706b127e610981e282ff05fc5104979993a288c503872f0b9232d422e41ab945a25e4510882504aa098c4e58a1d035628a24bcc41d04be27e451589630352096c13082631412297450f411f93ba25e408f881e810b02144bc4a099286143a4fcc261076a20944c84029805209da4ecc87d085d2646514823b07d22d0a4bcc9dd0c61254e1f983f508e524d63f28952843308644258dd680eb2884026821300e924b650e8bd91026150a47fcaa9100608822d8c41515b9115e2d88457133922de22e88030b7d22864d083b3127d226e64e853c90ff288410988a090ab1c24422427d84fa1d72285c47100fe21520e4cd67144e2b5443988311b06007451d8d6f0bea072227cca1d0a1613e2110c221155225644d38afc8d1b2124635895916f2313c57e422b8d1a08aa125c00b0e121a3c41c824a8873002c384868f108a092a1e3c3c7087100b6424802c90e7367450448679b3a2912350cd9d0d4120166cd8a448d37226c34d47f5913636223b9c7f50d350bfe66a82fe8e5f3354551427384e632b2124c24919551c261248cac8017092400545bf900a16fa2b4c80519510c7618e85688ae30c742b84221844215a2317c62f14590e2e1c58a268c6718cc50e41b98cbe2642051c0a303711c165308a2686570cac51046dd883a2dfa2f3c2570bcd008e02580228db7028c3b9426d953209b234bc8b710e51a46458887e8d03043c54e4447888e288233ac25511fd19a64338a2688c71f6c54f425984b2295a1d2c38f08c502b605480ac86430c841d2465391021b722acc9f90ab1175605389d88b5302cc36d44f98ca6287226bcb89083a2ae458582c10f0506466b38190887b31ac00c8aa887f727f449a41d18bc604fc4a1848f1682113415a81d084571a3c11542c983ea2dea125caad059108ae5bb82c88323288c115843d19be1a5c0c88c4f10a6092464e8cab04ea092c4bc822115222f6a115c191189e214c124800b0d1e32746554191832209242b8822117b209cc6308853189a07d401d8c6306362e245118c9d0d1a08ac1fd822b04421c145ed43fb99be0fec21e896d0bb2237c26b844d0f6609e41178a2889af289465985c90d2108ae21289fd0d0106460058c9d19561a3c21e869719be09d40c889fd19bd06462d481910cd219d43848bdb044228e42ea851109f2288a0c8ca25196a33045118cd70cda2aec511866d09ae0064554831b04562e2412f841f144606446318c6b10a6313401d839714ba28a41178a94845716d42f18a2b17161cbc5ed82210456313401d892d04c61e345164b8b8b6a28ac00c8aa90636318c51c8c6b0442214c5ed8c4d00762e2c131892c9717112c45d89a112f92aee5108b790e5e2aec2b8492d8d8228a221ac79f0869135e50e8bd90e5e088451c419184be107c336872f17b6088411584d7189a1ecc01d86f9032228aa2d4c5a90cd22f6c110857104562de462686e91072288a2d4c92d083a289465a81a51982288c26b8cd70cda088400c8bdb15521cbc2d4492d943a2f6427982210ae208ac51c8b79189a24b45c545a99442318c55c85a918d52e2e3748a24971300c40a3826113ad212611085708e0b19b439745b593fa22942da4435890210d22d4cc4d10a5135e2b8822b16f2135c62644f993fa1c1432f85d50bc6212427c85a90b2120e65128cb30b922da22e0c0ed00ee035200cc6d10032195c2e046f194061bc22b2c08b0aca26120cfc9fd115e067a3a1c65f13fa1d0a413c9d90912258c24e89368f031df44134573915e20e229ec53d0ae502363be87b50f020232439c5ab10e5020e04181dc90ff1e6443f4b8792260bda59ac31b04be0c12217c0dd085d1aae5158a27145208ec15b839285970b2c4458b348ae715cc355496b883a2be246bc25f076d1876514832310de0b4c11e823b11ad176e4a385da82070dc44d08454810b040c373407180e2021415c81a30c3921c64b58a20815b02bc20a80ac81bb03743d5404390e2198a014c0290086038a5a4c2b714512a0628081e285d7004c006838105d515b63318a8114a615b247fc31b11fd0cae51689650655279e12689e716912e1650e88810af12e0e0ea8033165d143e44e850e941b276c5064a9d943e044454e86109703095c0a485e6888f01342234ac395862872319c0bf08f218ca5bfc32f056e0c322b7cbf117de03c42b789fe8b5316a41eb485984c6216418446db81761b6a450ca21009a2282530ca2b074228a411d85350626127c1c08392850b) (ReplayFast.packedGroup 6 0x222c4b1877d0f6a211c08b80dd02b207bc515889d1412174450f83a305f217e40c3823f02ba055c1588277046a021402d405993fa23ba028c0510cbe048420e8058824327f409084fd0125048651689fd0cbe00fc3838701018a043a049ca2d115e2bcc477405980a2289c0dc8053945a0bb44b182b706261c1c3be895101fe278406e876100b228ac44e855314de062c2e888c51182014a02cca2d13b61df44b188af08aa2a0c09c81c303c2132c3598b1880a328940dc8a27145a013c17984f309fa01441798a2d09fa127420e82fe80a319b41b18a2d12c627f43368a1d042e127451383130e0e043c35c88ef0852273c00d841f127e18245158ae114b204643e5805903be0e8c11d818704f20a040498a1f02320c6445789fd083e077c37b8609030e0484140891700a20654308436386260fd217fc1b9144e0b34516896313c21bf217cc62305fd0bce516803f0e0e0bcc33689fd0e02031408742f3883a0bcc516877d12c60adc5138313037225441be84e901ba1ed40ac82f914550bfe516889d12c620f43fc89af118a050217cc9fd139e21d43f0868682b3289c0dc82b7062613a41be8a25034a082c516877d12c6013c1f489cf115e0bbc31885d10232188c09c81c3118e0e8c0f0820902b20adc1be897882b3287c09781ef0bf2061c0ac818f12410bce51381b905db095420e82fc824f049c085c10b03c106e6516866d165600fc51382ed145a27440dc887d0efa1f6c4b1879b08a610ba176c04f007e1c1c336850114021c0430f814b144a082c516887d0efa1f6c4e782ed115e0bbc4b1879b116a0bda0dcc41d0fb628a40dc8aef07a22872176ca2704aa04cc51585e316e6287c2fc89bf050f0be451441e99456042c0f441ef841607ba099c66d140204ca132c9af0c1907a63738264825b17d40f4408794520fa45bf405d997a006201fc6ed007d016e51281d5025a045c02d818680b32874043805908da0bb4030805c82bf28b4206840302461052087c5f111dd029e00b8015104a1d12046c66310cd014e25c8698807f28a45138053062627f437c8a2b047600fc2a6854508f612045b08a2d13fa1df42cc8449080e023416d403f85fe18940298a27062627f437c8a2b04761c1c516896309be273c457801b13360d5c21487e50fc61c445af831902720f0c16d805f049a153c489836306ba0e0c08886f70c1224fc14380a704f20a040e7815f007e02440ee807b021e1a0429c865b06da0bca2a7caf70c1225ea17fca2700a60bfc1898a2d07eb27f426f88af00361f943f1831906060dde12f860885ff014c5958a2c85f3289c189823b012a2c640f8c97b11a6243a029c41d00a5058e6b782f0811b161425240538de628a45168b8d00a60234513889d0dde058a0f4ccb5197a257417f411f856e289c189823b07d22d7439886c0820f26bc2a7409584760fa402f408d80a6280c5b54053944e08445158a2904760fa40468729020e29ec18982b704c6095458c805f161607a408f83a114e214d403f850b012a209401c805500a60ddc13b411f944e287c0838b8d023d07a615b88bd150628b42d386b115a60c1c4b1877d11160374359411f945225e45164107811a2e3408388bd145a21f44ac8a8312be1df4467811e820f041c5138a2b074202343948a2907d208ec108804f0a6a2d24382831305f22094070cb0b00a603820d4ca2704aa1c12083c7070a02287c51585e3011a280c395871d1452289c5c6879b10fa2d2449d8313161609343ed886310da21942e2408d9452289c5c6808d03521bbc08341a98de628b445e86ef02c7182417e4107811a28b445e8b8d15e1026e514832300e62c2a046ca25145628a41f48b8d144e1c1c0b183a1020e160c088808d145a013c3128b8d145628a451383a10b0604bc04d408d8e0a0c4c15b826304aa06a44128b0b07be07fc12689fd13ba28b434383070aae25e44f289630fc21a4444589ab0119058e5148b8d144e287c43989791459026e5018a2707420fa411d82110dde069419081ef03e205640b183c5169226841ef81e9115e0fd404d893692f327f42f188af0c120bf2439ca1f171a2dda00cca07003225e216bccb505ae2892178cd6705e117766b785dc839332d45128d67141e0724439819312f235ba4dfcaeb0efd269e4b189a685e30bc44df819308b90bc66b38a271b0626fc33182f108b90ede0d583b6971b10643798a2714522e3412f82fc971b2e340998a2c971728ac1a48a27071e2e2a5c6ca2714560d241c7825f0d552e2e12f86aa96ff28a4513823b163206fc01e805f11a52aee2fa8aba8d67129440f449b8bea126a152c2e10339047e35886b31039036653f827e810b021408f40cd81b20334303429985320a921c8c269072117763fa887285af32743a985dc80bb017416b4b7b996a32f4512881705fe00644aecc9d08b917764bc8019140d14e606c8a1f0bba14e249dc95d128e24ea5bbc7c714590d461a88534969b227c5a64b19945208ec1f482da961728a411d83e905a50a1e321828716030934437460984c6258c49b41c797b6088464e8ca7197a288c50e81810c1203cc0e34aff943a021c076846c81c728ac35f861880572bfc5134027804e00ac0714aef856e0c4c58046d1953628ec36884e2957732f44bc428384760a0a4e1c8bd13852ae64b18b189547))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac12c8a250fe2276c03f84d3069e28a44b581a7035a06bc2bd822307f20af4000822f05e6255c10a825d0d261fec12988a1072a0e240db824312d2285c38d84a503d20fc416a40bd884202f438d814902961fec35480f50f46255c4678509152e12bc1f5887a825728ac1c983c903c622cc10987db02550f2651480eb12d628b40a487c6872728a411d8a250fe2276c269896b034e06b40d7857b04460af41fc800104a60bcc4ab40d7945a28ac44e8323007a03ac12c81f5101a28944ed807f09a604bc256896b110215fc4b4857d034e16ec000822f0b5a1dbc43c80d7036f28ac51289db09a61b8424686e70eea180c0db8a1684a728a411983f904a60bcc10a434f81d628a44fd896a85e70bcc32989e70792090a05ec94b144a1fc42698881007a10840f188b3042604ac3ee87d9119e085405e889084a7094c514822f00020c8c2698b190aea0d3c126824305e60e4c50b43bd8e4610fa095ca2509a62204095439384ba1292095c3d10a1228944ed812b0b75053636482be81d7289c0758a25029a1ba450f414d807a03ac51281a5138a05343e38a2c81d7053403f8a2d0fb6161205fc0bf01d6181a0d5cb1d0c810536514807f007a107415b89870f0610840fa8a1f029a289451685d50b0a1fc420a414d883a082c0a681aa85a31d8c03b82d085e71f74266425d8a122c3a07bc0f70c1505360a181ad03c5021e47882f280ff00f450e8213145201fc1de814908361e1c21381af144a1aec0838a2b069228a41f48a27029a0c8c12e89b1057a021a10bca2513b628741098dd50bfa119410b822281f703dc07d42df85ca0b4203fc03d143a12b450f807f0f8e28b20b1cd6702c50b7616e82df146d085e40580408137252c293839280ff28a450e807f1456289c01e84ad143e252c20e82b70f062e2454f84210296050c44883b7144a147c4d7871680ff287401e8a271452107415b809b0f06050c54f40679096155a01ec03d143e28a410b8a2b032a100c033403d945a019c10b87db14522804515866d0dca289c11d832310fa1f1c26b838f0c3201fc12f803d111e01dc16887630f01164e41283928b0b1df445f458390062dc22baca2906462c2a016c221100600b22b7c8890faa11222a6c6b50a99086e04e821a8ad3027419c421b8672086c2adce250d69155e3d783691c361e4a2a1ce1b0a8508661b882188aa7359c3b9454d894238e419c836901390d161a28e2c8a8b229c3574543914e38b229ccdcd1bb9145e6e586a489fb372c6ee400b80161a3a250ce6b0cfd0276735809c83d307a451140e58b4203921e3c425078d060e2508182821f2b6408744e380261a9a04ac0951451041e332810685af0b5c51144d78692270a21dc43b14590d0e236834289671a5c5164259801a0962258c42510b911b618e856886cf28a402f80710f91019e2368a2d042e22bc33689fd0036137c3f1831914520c5c4e789a914562d7c4cd8a27059608ec437854f00be2d0c5c3836706ba019c41280d1152903960728aff11161e22240c2b90111062606e818903c10b2e4b1871107321e7c24e4041943a03bc02082ca88db085c5158a29056e27f45138b8b132211b450f85e3145a2864457860888db28ac513823b07d22d741d08351104900b60168aa885370a6c362433b845e21e210bc139042e1ba419d8a250cbe041a14bc29f052e0c22141c3a105050cee09c82170dd20cec09c8a2709ae085a19dc33b1439085e10b85b5143d026e51482b701362dba10bc13908da1ba410b446d827228a450f8a27059a21445164217842e106409c4217944a28a410b865f020e120210bca27145a2894514846d042e0adc0288ab914c111b6514846d144d120657c813888db280c09c825f13110f1605884648307060c1e28119042216ea1e5c43f0795114e268881c81f703ec30343f58082061a19dc88909e6112c3368707144a1e9c4e984d30e520cec3a683f50fc222e43bb879903c220a40db863c881b095455e4403945a014455c435186a228aa1fac47b0abe156a1f9c313056e0bf453c8b3087bf318c55f85671992332c0108a9b0dbe19e20dccd7b17b606e454e428d8ade0a321e1c4c30a51071e17681c686fb03d4465436d8eba2c820f7c8e501b901765298a3e80b315c463581ef0a86016402e43638a2e28fa17fc56f0acd06e654d8021147620c20c9c1930cae06e217cc96514d90bce4028a4510cd0bb65f8857517dd08c612d803b074208c454a42b386d61eb211fc2b3144d06061318b5c808735c46c18042814706040514021999616a4664401f8042007c27140b3816202cc33c40bb817202ec33c41818cae060211acd670bb904e63368138842f27445a641ef96260c720dcc9b30339067e2c981e0832b289c01d832304762d745498a548317129458c415987e60f7a041c04f0232188c0c1407580ea020a0abcc6b11fd04e64fe86f88243013c08c86230961045e08c817e80a3014451440ab996a2aea052ca2d0efa258c318813905dd01662b488030be9014e5ec8221143a204c509884910aa04b40ba8a1f189a15a45bd405180b2014451680a500b206e4513841d00a502963f1819e80b708f4301405980a219ac05280ab145a016438380510cd6289410584b303fe289c18981b9145a013c15b80ff034a107417682fd0b36098c12d8261104a) (ReplayFast.packedGroup 6 0xcd40c8855308c2145c3be89cf12c6004c45e8e4101da28ac70c88fd1c4a029403340bf80fe28a401e89fb084a199c51683170eaa273c00988bd0572023c42386b713320fc41028a1f144a289c0a58b7d04aa2b1c51c80bf143a119c03785270976134c445882b050207e4067882305be11ca05fc03d062e1d5415c8013011e211c333807f16fa095451c846700de222c05f81e280cf2904033413f89022e243d98b7481db1454504813f01d903f65168a1f144a1fc401e89fb084a28a4009829b143a289c5c480fd0f0e01bc1cf40fd9b8636cc01e8cdf189a214c03f8a2d13f628a42128a1f144a1fc414d8bdb0442092c3848839155a154c2308c9d194e234411a85171ace35bc3be8cb312c635ec6f18013117a390407e8a2b1c3223f4712843b08a2318c57e82f11b6e371c29c88ab00cd03f63f889af0a2a08cc53a409f842628741058a25111202fa04bca57144d004e01e8a1f0286004c515807f114a252c4d785950c1a06f458b8a2d033a289404b809f034e19c431f86b71462050446e89f102ca03f43a8414181120ff40b08214813f229436c4097943e050c0098a2b00fe22944a589af0b2a18340de8b17145a0674512803d0416109435b81e7012e1c6c49789230282033407d809f139e118c3d0409f8f621de4470809f0f41067603f88a5135e165401e866514ea274459c87e502ca2cb4514842513e627b418b874b0cce027c258888b0422082c1098963143a143424681ef0c9503f610a86930186224206bc2150a39027e4a581e7012e1ff407e8214812f035c0f34089883e10944be407193a609aa02ec07103b900264e680088007000c02e40419ba6375417382e110760674116402383d20752009c013115e28b2009c03d0286287c03f8023001a004c00a81ff0082289c18d821b144a082c0d18b2903da28c420b81f3145a051c56e87e50fc228a410a8073029602241bb85b70c3a205450e85c30db20fb404b866f013e253c1558826843719944e986d9135228a4039886e8083008c0ff80150026003401e8143143e01fc21289fb13da1adc5948de3193a28945148317057201cc34e8adf0962289c40885b71c82247c3f082150a5628b44b1821b0a1e3862011ca1f00fe28b40a389cf04a601fc51689cf028e00f40a18a1f084a1adc51483170082277c24782970e36289c0d5844d0f6628e45b7830503fa00c45c482bb111612ec30d8a1d12c61df42208781009e008c3df84cf02f61e644978489066e085a129c9f10fca1f8c3f08a29042a0c5c514825d040219bc513814b104a2044129425d968a2d9a10bc58703c103b60d5844d0f6600c4011861a808328b450f8a250fe201fc01e8143084a1adc51483171b66051c6f189630efa0a6c50e821313f2327417b842914ce046414c8a27029606ac5c481d500ca010415d8b3f0fc61f8440884b1148e254410a8b3101ba143c70c821680832874109877d14520c5c03f89cf14ea01041f889af06c2244c081825d01da0a72033c6b50a9a12847198e3506720dc4033809c853328bc0268298853b1e04410888b01161cd214dc77d153222fc2b786670ba908160f98204852f06844ef426b93f61f6c4f8425d94520b445c341ab8022005c12d86a6817f2874269866513a61904108891f03561a2434280be8467179420a414b847a08ec5158595135e12f2036c08b00d9051e3ed89fb115e2b720a1c1430292287c3e38a2c828728a40a481470286052c50f823315be109412e8233143e289c514823b0286051c1c0840d065e287456f842504aa0c8c0a58149052e0a4429185b9108e149c0ff88bb0a39097651588a512961472121ca270f520a445b185b88467050c0a38a290702052c0a48a1f145a258c1198a2d115e050c0a38a290702289c191814b0292287c11d824304c612c43cc879f0ea2094a121c147144e050c64e8a29047628b43be89cf12c622bc1c08de306460524720814b143e14544be852f0a560de470c84250486254452383f1104a086c0d3898b112e2db2119ca2b1296143c1fe84d8843728a4039881503fe1df44b18a27064610944a880dd11ce01fc4f989cf1b661e843f08217089a01b4415808b0465085e626885304921df46bd8dc300fe289c0c88d67143e00f466f8a25196620e446a8aad0baa120c2a98bdb042e318c230822115fa1a8c65388fd11a235bc11a82f10f1636dc19a8dc70f5e386c1a2879306d2086a12cc9d308a5094e514851d16be026a121ca2714520c8c5a185928467037440f883f094a1b4c3c8419b813a09420cbcc7518ee066c0ce819705b908b6001865484530f940fc42238e6e22144b941e9904a230a075c5830639035e38d81f516a902f6720836880ff00f405e812f01d602f45138a2900fe2a1406b407f94520adc05e86e9007a02f4097807f01d710742bf407f817a01fc516817301d628944ed84d314520c5c01e81af150a04bc514875704d62c243fb81e90d7e0a6a0f4c03d035e2a1451483e9025e1d5c1358b090fee1afc119822d04520a7402f86c3030506de65a8855087a2da205ec0bd143e00f40d289c501d628a44b587c7145902f620e80bc82571f641e840bd807a03ac5138259145a287c51287f1145225ac03f812b144e28b450f8a250fe2276c03f84d3069e03ac01e8a2912d622742ca894b017a252c2ca8a2d113a)) (q (ReplayFast.packedGroup 6 0x109451289d30cca198448f81e914521f943f087e3082a0c4c4a884b1048a120c2f087ab159e1dc440c862d1591049e4d7812f1192084c3c28749144e298c4b68313014e2c7c512828313a6198414d891f082a1f9416885ed0f3e120c45189510f5624f42988819128a053203bcd7b0ace1b4403b40d984b6098459440af9446079c33780af090a25b42ec8a270626052c389844b111216544d7894b055a14cc09387710f1e1eb413187bd121e03620f3c44b0912079a156c71305590a5e46d829717050bc6332895485bf1ccc3f28415061211fc1984217943a085c23f857881b3289c50f894b0e2616540a5821501b218120f3ca5f0eee079a16ec261093d0aae50f871305550b563a8844b0d71079e22581e681af252c06b423988f208e20f6c20b04aa0c4c09780d30d821ecc0b381ec85a31f943ed8810805b00b401742ad8c7211bc30942ab8bca245214ec5a713b623ec4b1889d0f990a6e25c8842853328ec503428b939e26bc11684150f410a0e51281a70c8909d650f8a2102ea318c50e881317b2313c66f8bc5193a14f2102c4c7040909ae3ae8648846728b4399823284d327ec37c425d978a28745ec88130b7d05966318a21143a204c0b24253945a258c22a40f18abe21a2051c1c701e2028a125c41f08cd071e5ed8cb5178a0d6464e845d144a071c36d4243803e02ec53442398abe19dc2514233939e19942d784d3136a29b436586c680e30a2c03841f988da32f20fbca2d12ca273c2d281f90c4d068e516896513a207dc2d786cf034618ba116c5e915b5088627a8758828b13d40a28a80821b043450e421b9b6605e205cc0b90345085e4d7891f0fc213720d1c6650345081625c855d09d9041632f86cb0b4e04120fcc44b0ef6167a0fbc2f91459078e109884703c507ce05985fc83df28b444f89af0cca274424940a1816202e405041e9944a132c36682be83cf20cc0ec41bd945a22bc05241ab93f228820d1c5af0e660db20cec419146e0e3418a81f707cd05661f181588327222c41a418f863225020bcc67314f905c6573853882d7222c197842e82cb2f145ec80a9116d058605789a6828727f433d84de828302945798489031103c60788192827f0a34331410f8cfa1f8c4ca410d8abe23aa080ca2d115e2a64579856e81fb063c1fa40f3895616fa076c269083e119a069c12f04aa012c3bf40d18be6043a065c41b0195033e197840c81970d245c04039855a00e2061c269065e119a05fc4c9089d00e601c828281532f1449640219af62ab4507823515aa281c01088308087010c6db40a1943a078426489030865011e5168a21144a125405080a9008d028651080a11449018650e8a2d115e12cc4e780a500c213bc52540a190e21254122409f883a29ea047c0f305da119203fc96d114a1e6c4fd80799296108a03bcd6705f5019e5108a5b1439018650e8485145a22bc4b684b3139e1df44448a4b0f5a2b0c0bc84c2808f28b43bc8a2d077e28b44b8843a807b097c17e40358f5e2ccc17386590cb900be2b88a5c804709cc422401380fe008c51588a5135e011c0098a350db1008e03f8a2d115e00f4011820b002607d409781ed034228d44bb8047139e26a43e58a29062e00d403b802e806b01fc51688af002628d4011803d025e011c2d18a290302258c4be8b2502e207d44bb89cf0f9626a410581ed0346068401a82391132024438f8a26805f07d440a836700c200bc06a4047807a008c1058013084a1f3a011ca2d004601fc5128665008e008c00981951451011e51589af0df229d42128462804728940238023020e28aa011c0131452008c5ae40479452008c03f8a250cca011c51589af0df210943b487e50fdd011e514801316ba008e03f8a2d0046289445789d10a7628ac332899d145226a44b18a27062e098c12f886f12fa01cc086882480472894332803d002610943ff8a1d0f9e08445168a2507b216142ea84148027019c1318a29145a004c45e8a1f00fe00f40a389cf062e008c0238add0fca05ac33387e310b2286c5a78215111601e40338263004628a403f8a2d062e287c00988bd008e2b74513814b0fca21640b587e3042a090a03cca2b0b2a26bc4a586f90a7618340de8b1707fe24fc33787510ece258406580c3018e1dac40084430e1a1c543268100808f008c5148317007a019c0098425096202fc04782b9108e0a5c51c8a26804728a403f8a2d062e273c0338263002622f450f87990f3e289c3a8807900ce1e6403f879f0ea2289c516877d12c628a40a38317007a273c1318013117a287c21284b1123224bc17581ab0a0a0aec04f884713321efc0f189af00de28ac01186a7009e011c41787ad151628743e182170add01e659185b1019e1b642ef851d10de034425d406780ce28a45168013117a287c03f803d12c625f41c183850142289403c81a7019f051c4e789a9169d02861c28383117a19944e889a9028e1da2033ca29002600f421289fb062e019c3aa808f0572211c05f8b75091e0a5c3d980a101a6249a033c0fd145a258c01e89fb084a28a451381ab027e2874593804f00ce152459b406780fe27ec6f18db3007a337c07e8425193a313442982491452289c0d5813f17b2088413a8aad143e28b450e89cb18c62bf403387f10535019e16b82351af632d46b38d6f05e236dc6e18dc70a72) (q (ReplayFast.packedGroup 6 0x22745138a2904a20adc18982e304aa10744ba888b0e2600bc51289f313da26044c7898d0296224c05b827911ee0b6451689cf0efa1e04202883713d109461718a29145a258c3be89cf144e0c4c1284345903e210458c427b883a28940d2802f0416287c3a44161913a058406b4279901a059c0b4c16904f105fe44582a3054209ec484817e85c7289c5148a2d12c60b8c457897d04c6027a171c41d144a0694017820b143e1d22163c22d073d0b1671280bc80ef35ec5e28c6301d6337c62783590156193c65a8a25143a2f6413a881300ee0d3a0f3ccb5145a289c5e283bf14821ebc35a8dc7070a0ce404e838d1c6638d41b7890b121a29a4418856703cd096e55280431b2202ec1b141e795360d120e9c255122d0446052842e805f28b408887c71452289c5128111058a0f5411d842519be2f142b8802f087221545568d670ee60c4c6f18a210bee28b44b28c61196a22bc4e781e7143a2f6c2608dc304b635ec626877d141e0d64055864f03a6386412882e304c6113413083a5151a0eec15c8381004a018c1af8c9d058e021c6d98dd307060ffa171ca29144a28b45108965144e0c4c162811107aa273c21281e7143a13043be825104b6074c70c8bc5005e337c2fb8c61189a0d640558dc317b622bc11d8571087221545568d670ee6378c2ec8303060a141415d87bf083635ec5078c4d0e26176465a891915120b8c2fe86791b660dc41ff441b874a05ac48b86348777289c1318a2d143a13043be89cf08b222bc4b289510776120c20a80a5085d0ffe47e824284a3109415b898d13c225440de842e83a728b4457896503a60aac3cc89e104a1079e1628a2d0222288422c88af1452289c1ea823b0626112c0f3825507fb28b44b28a270efa122450883a513d50f565148a21145a2594515889d03a6098c515894b0bb20ab42ca8a2d084a289c18989cf11960c0c18282bb11161f121d8c713089613ac3b281d8858b28b44578a2d144204445148a270bb2259449b85d308b2027c3cf85b0822328b45128a1f0222051c1628ac514390a961bc8b1b0bba374c6ea82e7054a02aa098ca2d113a2b3459d8531145a259409884c30eb61eec4e442c5945a04440a38a1f144a2b140888a21143e13d444080bf13f61f6c5168573139e22bc5128147034a10740fb849706b613520cdca2b1c2e12dc2a285430335044650f8a21144a106c1fe8a29144e0c4c50f8a2d1442259427784f1093a0ffc12a82c5083a109456e85b1139e0aec2d585e9045a19bc46f8a2b078e0ec44bd823b00be04445288430858b28a451383fd07fe09541898a1f06060c1415d888b09e213bc5168a2112ca1df41488485088214fc1ea82c5121d106e50e828b945a2b144578a2904b6109456e87e10fc60914259859084b72b145168a27014e28cc58f81a7034211340fe828b04b628aa1ffca2d09de28842598a4a87fb28b451083fd083a10944578add0fc21f8c46c84b309110ff65108a29144e0c4c5128a1f07fa0ffc2608a1d089628b412a823b121e0abc201c4b309122cea1ffca21144e0ffc50e8a330342113412d43ff945a289c4e583f904c60b74100874487fb28a4513831307fa130450e88891442287c5148a2706260ff42608a1d1456095413d40bf943a157405f427b889628b4116889d12ca289c3be848509122844157890f047a02b41fa8245043e0e8c13d43fd9456287c5108a25145228b451383fd145a1df45148a1f1456289c1898a21144a0adc5628951143a20b42ea879907e90ff611683f9143a029c5198b1f034e07f414543f9945a112c52543f5845a15ba128c751051502f655a86b5070a094404e838d11d202f21f3c26106050f962b38042848735ec11a864f0f160cd41df87af1b8e2a9412182fe87b328ac70b84b707b10f461df8ab51c321ad425b83d087c729042a2819a85ff289c5e2804305fe2a92021cd7b0085066e1c2838d033500d66bd8034877f150c2ad838506720efc04e43c98f161ab419a838514820f221ecc5450a860f461c283c9871a15a21dfc0bd1c4a1e52174c48715620ba2098c77d090a222442b855104221cec392845b02610e7e0ec8489155d0d6e108872d0e910c466d98aa4811b02341a28171066a29041c6838311fa1ab4188833906b638dc10d879482c726ec0b143939b860e0a05cc0b1017108e623782388023004400a8ab2801b003427140eb8ae203ac01741578d1a21240ab40bd9c7602f21c6ce3901790e266b887f486b739041ad43859c821282188ce4106210e0e350851686f3118428b43718f721a8a1b6c46d0b790da62fa85bc86cf15b4433434f8ada36e21a2c6631b710b2e4838a2c84832dcc16540178022005c120416393de058a110c501044104164ed8104866f1c9c5714331883a2bba0dbc1b714490c5615b893485bb0b745134009911a0022118c231144d029e00880a685f710943e542f9867e154a115caad0456154a179c1ad035e209404f429b849a171a0b1c86d1292180209fc9a3138e267a07ec0fd1441028e65a8bdb178a028a079cbc5140e1cbc27080f2810f359c5138bc51ade021c6c1813f02c50a365e28c4d063a15c442a8aad1ace283c50f8a2715aa0a340e4428393a60aac20a82f0829f287c5158595135e1c4c332851b145626bc581891f0fc21f8c0a7425b893e1d120a6c9af12da) (ReplayFast.packedGroup 6 0x287c4878035084a2b7414888e2806b289c00e803304aa28a41898a25143e00bc11d890f055e04bc1058a2d098228742258293052a0b2c2018b3c803b28a45138033047628b400889cf115e0c4c6f18d67005e32d45128cdf178a15c46bd8963003a109420b841315ba0aec3f087e31b660104044821501ae269c131879f16c6153c70c84590cde0a041e38c631b86017c16d80eb032e014c0488855087231340e28aad06b21dcc64e82d7154211740e482a5147e23f402181711b8e0cd401a82c48083378c0088a2d003a10946d98a29178a313c18e85710e12337c42a8a25005e287c64e822b1af6359c5568a0f02ea00cc0308a1d0516318c0e385dd0c9e0e4c65a8bdb05fe05c419a834706b2289c6e18dc7008100d63d783c50069010671280bd0f5e05e402081b880c3289c1d08a2d115e109456e87e30fc20aec4b1823b139e0c4c2ea875105aa0f1c02f82db00a6057c1bb405392f607c45c388ac803b28b43be89631af600cc00889cf115e28a45138de31ace28940178cb519be2f142b8805300c2313418e885508722ab43b98077143a2f6c0538dc3010e0aec15c8add108e2dd45a088c9089a32744eb89990a0a1d4c53f8db3135e1e043df828d1c320de447e801d0f7e1c4c2ec8635085e246430584db0c2e05ea00ecc630146090c047801c810f289c0178a2500ee370c5148a1d17b635ec6b38cdf178a15c4008803300a60184626831d10aa2ab450784390ee628b43be8963139e22bc1898de3196a0f9c4a8819b060613a40e88e1912fa0374297865113e60eec64e8c630ea603cc3278087070623f405285fd1b66090a03bca29144a00bc008803300a601843898a2d0efa258c4578a270896222403b80a7011a0aec15c83b915ba211c2a585471682232459389d70912246453f80e707a502365138a290626222451685d50e261df44b189cf115e28941f3830309d207442a58a4912fa037422084490fe6262c4bf858b0b0e042a03bc011005e014c0198db31452337c5e28571144a0184626831d1ace21545568d7b102632d45ec81f91426072400c8de300ee38640548c631b8600765e28571063a10e442a8aad0ee635ec507864f072623f451689cf115e32d471280a5015e374c6ea82e7109617f4420801d016613142b3808c815f35ec3278cb5178a1e2c19a83bf03ce1ebc00e80ae811b2a6c04640af87ca371a055c035077d02a6516845907f101de51689cf115e029417b875b02fd01865138313041604bc16e80d90d8201840b382b516a5018651383130605014e01980111452289c6f18d67144a287c16e827900c2359c6bd8cdf178a313c18e8cb5144a00bc50f8c9d0ea6289c514803305ba09e412e872f0c9e014c5078a1d111200442258a2d0baa204c5ec85710e12215411581751bc60b1c6d9807707be17741c9817102f20cd41a38e2507a1018670c8dc300c235ec66f8bc5189e0c7465a802f143e32743a9825d0e5e193c0298a0f143a204c5ec85710e122154115817500ee09d41ef8dc706ce13f410d838300b30cd419e83be806728b44e788af145626bc0558033084a290c3f18160806702ac5168a2b135e252c05b88af0f3a224c5148a27062600cc2608a1d02fe28a40558a27062600cc12a814b121e289c12a829108cd00ce5168011145626bc055894b016e22bc449879d139e00bc5128a29144e258c13d802f144a28a45138297144a00bc0978a29144e02ac0a5831301b201640198169091d0166512802f015628ac5148011015e35ec6b38cdf178a15c464e824918c606dc5568a0f01d608ac65a8753145a22bc6d9825113da27cc4d7894b016e1e740be8a27096e385c6f1827917b2059405480590392193c1c9825b11fa05c419a8545070a0ce404e838d1c4a290214bca1d14c609e213dc17f143a029c0cd82bb057226640d381e283370c4c1f384e903a214520bfca2d0efa258c2ca894b1452289c0a58713139e0c4c225888902c209ec0f084c907721014203898b10820b6206cc12f144e0362055c011145626bc51689cf115e28a451383131bc6359c512802f0416287c62781750156109452186f9062a1f84337819b04aa10340678a1d09d605fa0cdca2b084a1be44d78a2d139e22bc52187e10ea236cc33787e319be2f142b8831d087221545568773193a385c65a8a29144e35ec2ea89630efa12245b38bdb08561c8446c80c51b86252463187ab06b2071c4438877100e0a942ee864f0dae375447e82ff153a1e2c0cd40ab944e287c0178a251ace00440558a2904aa0bac14f82b5052d066e0bc833503350a7e5148a2706261d52055ca1f145626bc51689cf115e289451489630efa02ac15d8999034e19bc3388a330912287444481108157337c5e28571189e0c7442a8aad1af6283c21c8773144a00bc50f8c9d02ea385c5158a2d1452289c1898de3196a0f9c4a88279143a2f6450988130baa112c05582c70c9e01dc13a83df1b660d9c0bc839302e223f419a83d884f3029c58f4251915e2b7437c87e1034e1d4451985d5143900465128a29056e0b8c1288a27062610744ba825510c209e451681a5005e0bac1f386bd066222bc4c68a2d144a273c4458a270efa0a8c14f82a1059602941d587bf00222c6441d87e9108e188213dc47b01f603d449787b684cb0994515427984f628ac2ca894b145a)))) (q (q (ReplayFast.packedGroup 6 0x129410781dd04aa00e2020ca2d0256289c1d083e9047622042ea879b06260adc0ec8761163202544ac823f0a1500ce0088007145a28a40a3800b143a134c4408a2d13b613d4513877d0626043414e82b70316285a016ca2d113a28742698881119a276c11184f500ee261405f877b059e27d2005c011000e041c5154007802228b401988af0016287c3f88007084a2b743f189a6800f00440058a2d006622bc50f87f1050638645158bc50ae2313418e87091452289c0a58db30cca00b44ed83131bc6172466f84c1014e35ec6e189630efa01045108c6306b2001c443887712a2141415d82b9135209844128a7516ca211c0f189ed168208dc03283f1094e32746598aa30b3a0d8424d822b08ba2ab413881030f2e281c51f8d671b1e212c11a804315362c6c3c5817900b1001e0168a290022002c5168a27062613043be8963115e287c3f889db000e0aec12c84890221001e5148011005a00cc0058041144228b4513831309821df44b188af143e1fc41418a2b0e2619944ed83e706060c1c2748b310ec203744be804f13e627b413e80610fc21f8c4bf821507ee173c3238519088a19443eb858f0bf612940f08531080e070c04587cd0c5203a4358800680c319945138313145a29d40b5829b10dd010651688af14cd002e00880331b66199451688af005a276c5148a270626378c66f8bc50ae2010411d83a100c2109417d8add0df2267400d89a905b6017c3f189ab134a033c6bd896314ce2884631817501d61c240058053085602243c68c4f06b201bc1b48889110e21dc5568bdb1b860be40468bc501d615c4384835906d22ab451680b101660bb426288ed1136028a046c2cb06ae2bcc0de8093135a073c06080c9142a115c387832503862c52037ca2d0efa258c4578add0fc61eac062815e80c3289c5148011005a00cc02083a1047628b445789db0626029c3be806112a2141415d82b914ea0bc441288db07e214d4526806f035501865168a29144e0c4c01684c10efa258c0088665115e276c0308a2d002222bc53340619442084c5318785011a0c4c13187990f3e13a43a282bb04020182046c08d05760442046ca2d12c61df43d580dd144e22bc4ed830315e606f408887eb082a078406285cf12fe0dda029c26300a5018612c81d8808328b445789db144e0c4c515853b05e2109415d84c1014e0f9c18384b1163e222c4b1877d01ba010451082130f0a07ba003c577000d01065138313084a13044f689f3145a22bc093814c806700b40088a2d1452289c18982f3056e107404f8331060e098c445876112c61df459880dd006628b43be841d13b62b143a48211042628842d7848312ce134424e89f5038625ba019ca1f00661c4c516896311161df406e876113b619944f9898d13da26040b5827d0b1e1462016c011145a276c5148a270626287402088af0cca112c016823b011a109417d899d003626a416989ab134a093405480611452289c1898255002228b44ed8041115e1994046842513520c24194888b005a08ec17d82db0826105c50e844b09a6023c510812f1442222c3be82a30542207c0c182e5031902a650f87f1042a0ec42ed87ed12c21baa051ce1907122b541bc88fd154e2a940b883351c4a0f8a047c8af0cca006c047408d943a22245168011143a134c514808d05761102046ca29011a018204ec8fd0791023e4578a1d09a625942d78733048a18cc119408d944e0c4c3aa40618022287451685d5020100b600880411b6628742258a2d115e2f142b88bd9102600b4384800b13b628a451383131bc6172466f8a2b1c2e12dc29d82f1084a053c15d87e1011a172c12a89751b862184445821700c228846318c4f04ea05d4476834306da205c19f83890d362b541bc88fd021a38943568385067202741c68a41066a1e2c6ea85fd101218aa046c9ed13e628ac4d7844b0cca28b445785d512c6254414e81d90b1216342d6891b125e18344ea8b270a1a23d40da8b21077a0812020ca290082289c15b8313083a1d52020ca29008228740088a2706260adc516877d083a2544046896313b622bc2258140811b134c51689db068a289a030ca2b0b2a252c3898a2d113a287426989db0896224c2a0808d106a23ec26188d5042a21a40638468808301840088a29083a0104515871312961654046ca2b145a19944d7851b119501865148a270626107415b80610ea901de50e857908fe1372030ca290022107415b8a270626254402086f5144228b44b18a1d0baa287c515889d09a6276c224858902461f3447c826b025e10742454041943a28b4513847b07e500d6513831303a500762648344802328b400887c7003900ce5168963115e25f200eca2d0022051c20e8a1f003900be1898a26803b28b40088147144a00bc097848a802328a45168a270626004445780330476007412a80350082109456e87e10fc6238c10a8a2d144e258c1488b630501010601a8a29144e007412a803304760c4c512802f04161304175804105760ad40f6884700c2021c1824061943a1c4c5138255145a273c457831308b2018424b84c300ee078425c84c9076220d4445846680ef176403b404194520074020408785960a8c1508b3c80ef08e454483a3050101862ec81f708d618d2020ca2706261d5201aca29144e007412a8033047628b400888af0626) (q (ReplayFast.packedGroup 6 0x3c513805f14520cc4512807b000200b451588bd159a28b40328387150e287444080bf03c2273c05a400f943e1c4c0ad894b081629fc0428059001e1024583830e810b289c0008a1f02b628ac2ec894b055a28b450e8881017e1b9c132407b800200b40328387150e069403d8a2700be0cc4514407b943a220c1ad402d944e28a402f833100ca01ec02f8a2b143a288c4668001145a289c03b802d025628842c08a1f0556235203eca1f0e2603d44a1407b945a28a451281a5139e289c000805f00ca28ac511877d10fa0214389815b00f605242c0894b041605144b1889d0f360294177875b0232282c3db80fb16a201fc43f407b9442289403e820d145a1df45158a29034a273c4dc8065010a175c2d588cf112a13dc4b88a23144e00040ad87130bb2252c44e82ad00f501f60328a2d145628940d289cf1446287427a807700f902160328a2d145228940d289cf144e000402f8a2b1446287c2c0822100ee2884198807d8f3621f450e80bf0ebe04c202fc06500be28945158107144501de38c8162800735ec00c864f0005007e34f8773003e02ec534812c80bf28b4000807d1456252c03b8a291446289c0ad8713139e019444e8ab905560334052875b03c212e4511805f132501ee43e8a2d0efa288c55b863111f602140f084b9135e139203bc1a500ca28ac03d807680fb06940328a2b143e01dc03dc87d000228b44b1877d04c61eac02789cf113a0dfc0378a210416045c1774077834a0194000813d145a28a44e78a2b1446289c44e8ab90f36013c572806f1442082c02882ef014a17e40f5812105620574015406f945a288c5658a1d145a04cc51940659452000451382cc80c3287406680f080830adc513800104be0e5c09e83a90081010e0008a2701a6107c1c8400380862a9400f80bb0005008655682350532008202fc001145a0c2c3a84059870e1db2026c15704e5010620c81a505ea05640ce403f8b2a28b44a585d9055a232a01cca2d111210d4224401b82e20c42003c4c9079500065118a2d144e001c00d814700720f8432f8a2100021bc418f8a1d007e2ae41988a288003001c00d804100720f8451088cd145628b40a38a27143e0e840978059145208ec1f4835100be17c42f983190ef600044678a2d1102081a000ca1d0426013450e8001144e29941c08313065e0754070405f945a006c0a38a29144e01640038a0300721c1c576833114390166003801b00720f845108a2d00a22ae201cc0070072287c2f180588073010400d800700b228945158a270bd6288402f8255145a051c09a820b16ae00e202fca2d00a22ae2029c23b0742014a01cca27074200e202cc0070036280c516879b0f19014e0b686c08083001c00d8133145900e634182868067233451681b312ae280c50e8b11020a063c26187d90d29006e0038707145a289c019813913fa19b445789cf145628a400d8b2301a21b6411d831306ee26ac4d2886f06060c241268039143e176c02080cf143a15642798a9113821fb40ef8a210a522ba41d883730df60f5c1478620808300e4003803313fa28b433680d1115e273c0878a1f144e28a4189813914560e9c591823b05b61c1c1bb830911161b64437824d0606017c4b1877d04822d9c4bd82810fe211641eb858b170e02445128a2102320d740ee820b00fa01ec321804109e628740ef81db030e037c0dd40418e0e289c3808529007e046c15940398066001c5168a29144e22bc4e7866d13fa2c8c189813914560e9c11d805f05b6043c00d83a1145622bc4fe80530d0d00ce0038a2d144e10740198a2114520c4c15b82fd0eaa166c131888b12c61df402887aa806728b4513841d000e28a417e82630bd627f43c640118efa12442444007945a258c003400b8f7e05da003c00b000e28b40a3801113b628a451380330fb222c43d1877b0c4e169c1988a2d13b62762019c007145a051c5148a2700160cc40038a2d028e28a401c8a2b07d200444668033143e085438988d508d6289c11d8041117a17343f8895709f6276c3be863b145a1df451583e9144e08ec15b831305a609344ec884f0a4901060038011119a28b40198a1f0fe2255c46a84fb042a11ac1238713028e28a40058a2712fa194419889f713de28b44ed8ae510fa1df405284770c62070c0f084b9021214b4426856b16b100ce51688af1452289c01c8a2b0476001c516814707d20e84019800b002223341988a21025e28ac10989db15721e6c43e877d014a2a0c57280dd149e094c08c89ad03fa070c07e893703c2281410483411226038a01cc007020e0042019c011000e28b40a388cd001628a45138039093a0cc4019403994ce0042019c87d1379002e0038a29145a051c15b8007143a0044516800b119a04ac10a87f112ae00cc45786508067002c0038011119a28b450e812b11aa28a40a38033007227bc235871304460fa4513823b145a276c27a831310b60c9458c83ef0ac220fa01cca1d0022001c516800b119a04ac46a8a2708d6085451480330fe2255c389814713b6088c27a8313056e29dc58c8b0b129a251c12685250f8220fc42783ee8067001c00888cd145a002c3f88957143a28ac09582151342143a005ca290022001c5168147143e002c50e88cd0066010450e84d3110228b44ed84f5144e1df4189810d056e285c58c809505c2) (ReplayFast.packedGroup 6 0x17644e58515088a1c0c50e8bdb145638641d18cdf09022a340538afd001e006404b8aad0042327400f82a50c9e075400188fd003601ac0318dc7066a0d9410c83d0804f11f402887ac804b004c5108147144e052c18b89cf115e11643be896d0bb219b43388a4b0912269c10f8a1d0a2a262c1d1820d09022a340538a2b085e05ac04b80e50a0a0754012806306ca244c01380288023273c45781470efa004c510896d00b20b4402d842f0ce2004202dc51300b20b445918931085d01163ed804480b3222c43e8b3480a302c407b404b93320f04022c7e50ed1010e0098a21062e1b743858af880831054217403f8fb6276200dc78b03e6006a01ec327073a103c1144039834a2b5c50e803b03ea0c8c27f8073044e159406a4035913a0c8c46d833b132d00ce510896d09ce2b3c316402b9442176439989650b5e276c3f8812b00560eb421b8a97119e0fac3634019996a28946308a1f189a003c57e8018805f0d041e6402d8ea2100200bc6ff002d00ae51085d912ca0ba200bc1b103c9003e3468c611442287c62685f715fa2a82005c9d305e10006000841f000200b400b83b30292002c5138257145a003c4e78a291446051c06182eb143a134c225802b0086278c50f81fd11aa064c076402b800228a4016800f145a288c0a380c3143a002c513831304ae005c0a488af139e28ac29d82f1124a24cc3f2858912ea218444582df0fce08440434017801e288c5168147002e22bc5164017801628840008a29005a030c50e87331446112c48082450345002e0078a23145a051c514802d0056003c5118001018628742258a2704ae0bac11d838f144a28b44e788af002e05245c080430766082c1a5834d143e07f40258713006a03b4168888b13e224c4499891d13da27cc4fe87d30c0a136c5ba858b034e07644cc8b650ef602b424c868b001610440e684a8802f00b45148a270002030c50e8a231442005c50f8a2d08b222bc2258313005608ec12b83fc802f00bc0008a29005a030c50e8a2314422a440158a29144e0894000813d062600b412b82eb047628940df86d50552278c1a683af002e06a43d983ed04060e2a017ca29000200b40618a1d144628845168a27005608ec2258257115e0c4c11683fc805700040168a2d001e28a4511802b028e030a015ca23001e28b40a38a1d144a00bc1058001029228a45138313005a095c5168a23001e273c515889f135e00740158087060900be5148a27062600b450e8a2d1446003c4e78a2b113e26bc00e8a21005728b44b8877d1456289c0008257045a122450882af005628ac516822d007e132401c402b943e243c015823d14fe02b40a983f4805b28a40078a2d1446051c513800104be22bc4b1877d139e092c44582d113e224c4088401d8ce21f8c4cc400f9452003c5138001144600740658a21145a00b40b9833114390076017801d144628b44b188cd145a1df4000830b02aa2a3a017c0011452289c166401d800200cc0a4800f144e179c5118a29144a00f443e8a2d12c61df43cd87ab139e014400e8001034a0524546401d943a21f4516877d144e00bc3298a73093a029408881890fbe007201eca2700020b32019ca25005b28a4513802d066200f2016c001144e28a41668a21005a003c50f80010692289c1c7803300fe11c201eca211452288c5138001005a287c0ad8713001e010450e8a21145228b45658a27000200f2020ca270002095c50f834904760fa41c78313056e00d404d840a805b003c0008a2d139e289c09e802d0bce1df44b180410f361f6c0de89d8808300045148a27007900b65138a29005a0cc40008a2714520b34510800f069208ec1f48041144200045138a29059a0694037404194e200ce51689710efa273c3cd87db13b2169448688af11e500b6007802d008200b450e8a2114462a4450e8001001e0d245168a29139e22745138257016a04f44b28a6b098606941c7824f075e00cc1108881017e0784441821103d61c6c08f404180020d245138257071e1aaa019ca2715a20ca4020402d943a28845148a2d13962782007c00f00be289c1988a28801f0194511800f000200b4513805f04ae28ac5148a1d110213d40198a1f0e26056c4a58061143e1c4c27a8881119a28b44ed88bd00020dd415587f103b2233c4ab877b0c7a283434a8185047a044c1e14033945a01940078a1d0002017c5118a2b005a22f40228a210766289c111807714520c84019814909a613d444089db06a6095c18982b701a615ec18688b306520cb429085bb158215542b1808312b6158410e4033944628ac032802d117a0004007804514420524019848a808b287427a8881145a276c2d78b850e6602fc3a0891108f218540cf400f944a0694000802d06aa0d4c513805f04ae28ac5148a23070e0dd41bd800f1442082c0228a1f02b601642238943168e0a1453f81990b2e24ac59782a7057a01d202cca2b008a287c4a58a291446289c000815b144a003c5108065005a0e1c5438375034a22f402f8257143a220403e8a2b143e252c513800102b60c4c24580510bc6017402d8b4a808b017c5128001001e0114510820b022a00b4000837500be0164514405d800228b45138a3d11f62d4202cca270002095c18980d30cd201741ca400f80ca28940168001070e2a1c45e805f145628a45118a2d144e))) (q (ReplayFast.packedGroup 6 0x1622c89a6800700145138013144200240018a25000e000c512800900261d0c5104007943a0f845be4003800607d4003800b05820b0c2ff8a1d0012004c5488a208017001400587550636289a005c0090016004c51085eb0cda2c32005c0131442001c002800300121cb450e80490e4e28940fa85b3026e1b8c51340098016004c5108003000a001c0048a28801728940038005000628a457c8107032a28aa004caf903ea123c5138195007228ac00a80351459001e00381391456001400181951451001e0038a270636002400180050076002c4bb8929026e2b7c5144007944a001c514400b944e1e944fd87a30ea21be45158053145100260058003144e00ec18d8005001a002400787e507f628ac0298a288013000c4bb8929026e00241c08a2880172894514800780060014513831b0076001c3f281951456229400540078cca289c0038a2b00a628a2007c66d002628842f58005144e0c6c5868754801328a40098a21000a289c33a8a1d06360024231875513f6000c4bb85ef0592065451588a5000e04fc49c860f034e21e44a4822f0fda13fc0368984801b0014513800300760c6c0098a21001a1cb450e86750fca0fec5158053145100361088005144e000c18d801314420b244bb89290e9217bc0d387b3046228ac003808110f225b4222400784d21d52002c005000e0adc5144007801a28a451380131442001c26c831712a2003c00181f5000a00442d98a2501fe1d3a008ca210bd625b450e8011096a297c28885070dfa140c092842c801f1d2c0028a1900262884003800303ea04dc09d81d7001e289451383170076209437a822700e6036a007c3b7144d00360038013144217ac26c896d09f2001400181f5001a280c51085eb12da04f449b88af145900362d983e11449001e00280131442003439e83db079e06bc0d68007144a000c0fa85ef0dfe17a42f6800f09b2199420a8a2700d220940838704801b004c510896d000a000c0fa800f09b2005c1338007144a199400c874704de0034273874d03c21dc401f816b0b36289a00cc005000e28940098a2100060cdc108802f03ea003c00b8019002628844fd8983046228aa00cc783144d005e00280030a6e06b409e826d000e28940fa801314421bfc00784d90cca25b400b89d309ce0c043a681e10bc21dc40278a27007e03e446b400f87ba203a006c013000e011c50e4007800a000c0d2881b12520ed426c801314422b5c50e835b0e7a0b244b6826f04ce288450e848511121784264811d1041001600280070006004c5108a2700760c6c09c800f145228ac0c0874e800b289c0c8800300760c6c6b38cdf000e19942e48013144225b46bd81f518c2274c5148db3001e00645158e1904620e840c082dd047609dc58286f5163e170465981e913fe0dac23a869f0fa212145ed804d16d22ab45078ad5000a004c510896d0fa2121445180071b66000c01d831b03ea084419b86ff11b607fc02a805700e2035457a8de301de389c6e184650019001600d845f0bb217bc39e81e1155605bc0028055006d006e00380130cca0caa00cc0071452274c18d8665002628844b680030cc222944d782690df2002c00e804b13da27cc3f287e1082a0914244826112a2228c241803304fa1eac40c82bf04f21bd2007ca2913a6289c12f886b05a228ac45282f0800f003c0018007144a289c18d803b089a1b045144011944228743968066800f003c0018a25000e28740088a25090228a2008c23115f5001e0098a211522289400189291466004c0018a29103628844b684850e7a0d6c0948006801f28ac4d788a5144a000c0098a21027224a45138a2d028e08b44e7801d1496287413c8a28801b2c6c04e400794420d6c444848512da0e0426c80a10bc1000e0018a2d002628842d282ca8007001c5168003143e289c51482550636004c51085d9001a00ac0a38331143900363338b7d060a28744458733017224141034007944a001c5168003143e28a45138255063606944e788af0026288422c8af9056e010c36e814b13f61ce450e800d0f4a1e8c42f89570ea200b4580873e801b27ec51381a5115e25942ec828900f20e6451585b9007a254c25f40079452004c50f8a2d0006051c5138b7d143a288422c80070f3e1e642b74007944e095418d8a1f0296051c52382b5001a004c23188af15ba2df4182888b143a2884512800716b60a442dc400793fa27cc4f688af002628844b28a1f0bb228ac287894b0b2a0544449848f11ea1c6c0fd837d0c6e001a001ca29000628b40098a2112da287c18b82b713c225443be87ab090611644e78040800728b40098a21000625b4457877d0875000e5138a2d115e003c0d38a29062e32d40098a1f189a214c5bc8a25193a1d4c6d981a118c2008c0a38de3139e288422c877d1b8625b46bd85f70322052c226805b060a1414022804b0d4e10bc3df8143135e07f445480311ace1e6433c8cdf145638641cd839d04fe00842b7869f013226dc1bc8a1d17b617f447e833315fa1e2c0e0845d00060cd451f8dc70155003e5148a25145a273c45780131442287c22c877d12da289c17b8011004a003c131879f0a0a01144778781080a24640e58026801f28b44578a1f144a004c5108147144e0bdc0088db31c4a06446b38c4d10a62de46308023196a378c6e1896d1af6) (q (ReplayFast.packedGroup 1 0xc20e8a2d115e107c212801314422b743f087e311b200140c08a1e800f004c5108003084a107c20e8a2d145608b44d788af139e00742d885ed0b21) (ReplayFast.packedGroup 0 0x288c00080071452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000909000000000002000000000000040084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000909000000000002000000000000040084000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000909000000000002000000000000040084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 102, 157, 204, 207, 212, 215, 235, 243] 0x8080000909000000000002000000000000040084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
