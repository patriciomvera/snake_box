import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1438d6)) (leaf 0x1141b3)) (.fork (leaf 0x1c218428821) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1706d929e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f43c841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1488e0)) (leaf 0x1101b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1131a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18c7112ae)) (leaf 0x1151c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10f1dd)) (.fork (leaf 0x12e23c43883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x14d69328a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219431825) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639c71863)) (.fork (leaf 0x340580a012223044010) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1e2384688cd)) (.fork (leaf 0x10817b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc748b9)) (.fork (leaf 0x15a29451885) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e6f52a6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21d42a835) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14a25442883) (leaf 0x12581a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1626bd296)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13e2644b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xced96242))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023f47d87d)) (.fork (leaf 0x1722c4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b2344648c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x19226448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x42004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [82, 88, 92] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x148e8a288)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x15a2744680d) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x112a23)) (.fork (leaf 0x1c629c51883) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b45686d)) (.fork (leaf 0x1762744d81b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11621441803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108159) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15b6af55c)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1d21e434849) (leaf 0xc216428849))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe2043f86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2a453827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2b7)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021e43b875) (leaf 0x11a804))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6785f)) (.fork (leaf 0x15226444887) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x2023f47c8f1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [60, 36, 116] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1478de)) (leaf 0x1722d454899)) (.fork (leaf 0xee1a433863) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1021f43a86d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d45c879)) (.fork (leaf 0x1ca2a452885) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1857032aa)) (leaf 0x19231442845)) (.fork (leaf 0x108175) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x3105209411821441004) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622b44682d) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1696cb29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722644b895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22a444829) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f22043c869) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6e861)) (.fork (leaf 0x19623c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xc3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x146685286)) (leaf 0x1ea2d459835)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x107131) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1151d9)) (.fork (leaf 0x12621c42883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1576a754c)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432849) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15229c51827) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18ff182b0)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee19c2b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18e25c47887) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14fe9828c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19431825) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e234464891)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xfa1d42a835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x11519b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x18a25446885) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a454869)) (.fork (leaf 0x16e2644b817) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd0599244))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1722c454829) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1f22043c875) (leaf 0xb7567236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x5a034)) (.fork (leaf 0x1e2304588a9) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1458da)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1c61ac31823) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a22444788d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1822fc50841)) (.fork (leaf 0xfa1e43a855) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17626c4988b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11a22442883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x15eeb6294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x105169) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c49887) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1141fb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2bf)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1021e43b869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xce12423807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444885) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x153ea053e)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xde19c31827) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c718c7)) (.fork (leaf 0x13a2644a893) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23a45c879)) (.fork (leaf 0x1ca2b452885) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x188f0a612)) (leaf 0x1ca35462885)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746689d)) (.fork (leaf 0x11e22443883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x16ced229c)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43284d) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1722844c895) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c861) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1151cb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c68861)) (.fork (leaf 0x15a23445885) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc216428821) (leaf 0x73)) (.fork (leaf 0x16a2cc51893) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 46 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x145683286)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x380400610bc16028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x104131) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2744888d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c629c528a3) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x150870)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1b23244c859)) (.fork (leaf 0x2022043e841) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x156ea654a)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x158880)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x18e23c43883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 47 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1468dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xda19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d638c51863)) (.fork (leaf 0x1a626c4a893) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e234466851)) (.fork (leaf 0x1fa2043e87b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x1548f8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1e23bc738af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14a25444885) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13225c43817) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1722a452829) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462849)) (.fork (leaf 0x1021e43a869) (leaf 0x11b806))) (.fork (.fork (leaf 0xb214424847) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x10aa13) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x149e8c288)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1c61ac33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4780f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1161f7)) (.fork (leaf 0x1c62ac51883) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1528f4)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10c16f) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1b634c6589b)) (.fork (leaf 0x12621441803) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622b4558a5) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x14a8e4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f83f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10f1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2bb)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21dc3a859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14227c4d88f) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13224444885) (leaf 0x12781e))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4788e1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(start h 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x15369f28e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ae35469853)) (.fork (leaf 0x1fa2043e875) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023e45c879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ca33462885)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45288d) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14e8ec)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x19231444885))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e861) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x1f21e434859) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x19216424809) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c23045089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6c861)) (.fork (leaf 0x19626c4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1448d8)) (leaf 0x1722d452835)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10b131) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x15a2344280d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x151872)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1de1fc3784f) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10e21441803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x157ea854e)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2644a885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ea354698c5)) (.fork (leaf 0x1fe2043f877) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b3)) (leaf 0x1ae32463847)) (.fork (leaf 0x106a0b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc688b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13222443885) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x2023fc788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x150e9a28c)) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a625c49883) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1e238468891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2a452885) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1558fa)) (leaf 0x1aa32462885)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1422744d895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x18a2944a885) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1622b45282d) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d8ea)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422644b895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b235c64899)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd159b244))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722a444829) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1f21e43a859) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1422744c891) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15623c4688b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x60040)) (.fork (leaf 0x1e22c454891) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c69128a)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1a432863) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x1a224447889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0xc057923a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x15229451885) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1538f6)) (leaf 0x1822e450841)) (.fork (leaf 0xf21d432855) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x17626c4581b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c23746d89d)) (.fork (leaf 0x18a23442883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x14b8e6)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1b435863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225c49817) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1be35c69897)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d2324638c5)) (.fork (leaf 0x1f22043c877) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1546a1540)) (leaf 0x1f22e454899)) (.fork (leaf 0xee19c31827) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ca2d452885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1578fe)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xf21dc33837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x14e23c44887) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23846c899)) (.fork (leaf 0x1021fc30841) (leaf 0x123896))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3446688d)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1141f5)) (.fork (leaf 0x1c230450899) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2374688a1)) (.fork (leaf 0x19a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x7c078)) (.fork (leaf 0x1762cc51893) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 46 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x144e82286)) (leaf 0x1722d4598a5)) (.fork (leaf 0x380400610b816028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1101a1) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10616d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2744d893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f236464899)) (.fork (leaf 0x1021f430841) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x156ea6290)) (leaf 0x1111b9)) (.fork (leaf 0xf21a433849) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1161a5) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c711620)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x14e23c43883) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 47 5 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x14685c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432863) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ce38c51863)) (.fork (leaf 0x1a625c4a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43d875) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x154878)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ea1e43a855) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18a23444885) (leaf 0x12589a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2b45588d) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14c868)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23c474869)) (.fork (leaf 0x1ae2644b887) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1d22e4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1f21e43b859) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xb212423845) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1922a44c889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x4c018)) (.fork (leaf 0x1e2304588ad) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [60, 42, 122] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14968b288)) (leaf 0x16a2944a835)) (.fork (leaf 0x1c619431823) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x400708de1b836050060)) (.fork (leaf 0x19e23c4380f) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1141f7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0x108a0f) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c42883) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1131ab) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14a864)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e434829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c648a9)) (.fork (leaf 0x1aa2744a885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f85f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16e29c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2b9)) (leaf 0x19231c43847)) (.fork (leaf 0xf21dc3a869) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19226444887) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x152e9e28e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1101d1)) (.fork (leaf 0x1021f43a85d) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b452885) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15687c)) (leaf 0x1aa33462885)) (.fork (leaf 0x10a175) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3105209411021441004) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c45682d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14e86c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021fc3e879) (leaf 0xd259d244))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f22043c859) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x15626c4788b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x64048)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x144858)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x10a131) (leaf 0x20238450861)) (.fork (leaf 0x19a2b446885) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x173ee05be)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1de1fc37867) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4981b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x14621c42883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d62b45582b) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x157ea8290)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21a432829) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2644a815) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35469895)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18ff1862e)) (leaf 0x1ae32463887)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 55 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x15069928c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x15a2a452825) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x15587a)) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1942a835) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11719b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x18a23442805) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14d86a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b817) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1622a444829) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21d434859) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13623c4688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x5d03a)) (.fork (leaf 0x1822c454831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14be9028a)) (leaf 0x1722dc53897)) (.fork (leaf 0xda1a432863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1ce39471863)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1e2384688cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x153876)) (leaf 0x1822e458841)) (.fork (leaf 0xfa1e43a835) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17626c4981b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12a23442883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1622b45582d) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14b866)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x107169) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1161fb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x63e)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021e43b859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x17e27c4d88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(finish h)⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1546a128e)) (leaf 0x1f23045c899)) (.fork (leaf 0xee19c31847) (leaf 0x10218420821))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x13225449885) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23645c879)) (.fork (leaf 0x15a29442825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15787e)) (leaf 0x1ca31442845)) (.fork (leaf 0xf21dc33857) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1131ef)) (.fork (leaf 0x13a26c4681d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3746685d)) (.fork (leaf 0x12e23c44887) (leaf 0x12681c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22e44c895) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc3c841) (leaf 0x123816))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1181cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c888))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10f1f5)) (.fork (leaf 0x1c22844c891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746c8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf3)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x145e84286)) (leaf 0x1722d459835)) (.fork (leaf 0x380400610bc17028020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x106131) (leaf 0x1c236468861)) (.fork (leaf 0x15a27446885) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbc571238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a26c4988b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x1021e430841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1d62b45588b) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1576a7290)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2744c895) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe2043f87b) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c51887) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x158900)) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x14f69728c)) (leaf 0x1722dc54899)) (.fork (leaf 0xea19431845) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc5c879)) (.fork (leaf 0x15a2a452885) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1816fb2a8)) (leaf 0x19a32462885)) (.fork (leaf 0xfa1d432835) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23bc7386f)) (.fork (leaf 0x11219b) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14a25446885) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1da2b45582d) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1656c3298)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x122894))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x15229444829) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b234464849)) (.fork (leaf 0x1021e43a859) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1151df)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x54028)) (.fork (leaf 0x1e22c456831) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14585a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1c619c31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x12223c46889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1181f7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1e43a865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f636c6989b)) (.fork (leaf 0x14621441803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1622b45588d) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x15e6b5294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x121892))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x16e29c43827) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x2bd)) (leaf 0x1ce35c63887)) (.fork (leaf 0x1f21e43b875) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19224444885) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1de2fc5788f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x153ea028e)) (leaf 0x1822e454899)) (.fork (leaf 0xde19c31847) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x16a2b452825) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2944682d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x16c6d129c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22e44c897) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a23445885) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x70060)) (.fork (leaf 0x1762d459833) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x148689288)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1c619c32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x400708de1b034050060)) (.fork (leaf 0x19a2b44e88d) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1de1fc3782f) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x105159) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21a424829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3785f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2a453887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2b5)) (leaf 0x1ce32463887)) (.fork (leaf 0x10c177) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19222443885) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x2023fc788c1)) (.fork (leaf 0x1de2c45788f) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14785e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xde1a433863) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2a452825) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x184f022aa)) (leaf 0x1ca32462885)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1422744d88d) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3105209411822042804) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1da2c45688d) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47a87d)) (.fork (leaf 0x1d22e454829) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1021e434859) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xd216428849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e899) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x43)) (.fork (leaf 0x1e22c454831) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x14ce9228a)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd219431845) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a22c44888f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x17def42a6)) (leaf 0x2023045c841)) (.fork (leaf 0xf21d432835) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11a21441805) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x161ebc296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22e4548a7) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0xf21dc34859) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226448889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e478881)) (.fork (leaf 0x1622b454891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 66 [65, 70, 2] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x148860)) (leaf 0x3703e0600b916c2d054038)) (.fork (leaf 0xce18c23827) (leaf 0x620b414825))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18bf102ae)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xf21dc2b837) (leaf 0x119802))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1181ef)) (.fork (leaf 0x1ba2844e88d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x18e23c44887) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x16fed829e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e450899) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c861) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346284d)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161f5)) (.fork (leaf 0x1822844c821) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1c237468861)) (.fork (leaf 0x13a24446885) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x7f07e)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9211acda3046b368411acde7046b379411acd23046b349411ac0db046b1abc5f240138442004e0098de284433754110c1dd1bad004e0098221839e088600a82219ba208866e982219b7608866de8221844208d66b782359b1a08d611182359b6608ce6d08233986a368a111cd931b3908866de82219b7608866b282219866359a00ac1cf002b00546ba41cf839e08861188d5e839f073c110c1db1a9d073e08081cf844234fa009c0e1002504060708101839e34b2070c0e10203074468c40e18202038601480e1843e038668180e19a0a038667c80e199f6038667580e199ae038666880e1982e334a009c01301c3073c070c22101c30054070c23101c3076c070cdb901c3364c070cd9d01c336dc070cda301c33684070cd2d01c334fc070cd4f01c3357c070cd7501c33634070cd6f01c335c4070cd6501c3359c070cd5d01c33534070cd3d01c334ac070cd2301c33494070c0e104471acc5f24015802a088e1188d60802b0054111c1db1aa100561108015802a3502110c1cf044308d469841cf839e08860e88d1a839f04040e7c2331a1104060148101844633b2014cce50053073c6734013802600a66c98d9e802700a4009c23500270054009c2310027076c009c1d10027088c009cd8f00273644009cd7b002735f4009c1010027346c009cd3100273504009cd5100273584009cd73002735d4009cd670027357c009cd4f002734fc009cd2d00273464009c013044333b4110cd03044333ec110c66f17c5004e67280138026339a080c2330203088c080cd0702033424080ccfb020333b4080c10119cd00a61108029846200a60ed8029802a00a611a802983a200a61198029844600a610f80299aee00a66bc80299aca00a66b080299aa200a66a080299a5e00a669880299a4600a668d80299a0e00a6684802999f200a66778029805208de6688cd6846b074411ac2371a39074668881d183a2344a110c231044308846b142319aaa08c60018d568443076c110c2211aa5076e6a281db83b6351a110c015044308846a14015847a005611b80159a66005669a80159a46005668e80159a22005600a8d1284430884118c23d1a6d0886118822184423482118c235046308c46874235847208d611a8cf68473090411cc23919c5090686c8241a1ae333a11ec221047b08dc68f4221846208861108d0c846308d4118c23119e908d611c8235846a338211cd0d7047343546664237844208de1198d0a844308c4110c22119e508c611a82318462337a11ad0d5046b434c6654233844208ce1118cf0844308c4110c22119b908c68698231a1a23322111c2210447087c66d4221a1a208868678cc6843f433c10fd0cd1989082e10590908437423c105cbf92119002e0058f56840f002c7aa41fd80163d4a0fcc00b1ea107b60058f4e83d73d34005cbef1e950026004800b98d2002a0f4c00903d3319c00540078012001e632800a800b0014003cc5d000d079e00281e798b6001a0f2c00503cb316400341e38012078e61e800a80070014001cc31000d00060008003985a000a0f0c00103c330ac00141dd80020776614800283b700040edcc270005074600081d19846000a0e7c001039f307c00141cb97f6072e5f88c0a838f2fe40e3cbef181107165f881c597f6301a0e1cbef03872fe460241bd94ea002a0dbca6f001506b6536800a835329ac005419d9486002a0cdca3d0015066651c800a832f28d400541959452002a0c9c00b0327288c00441918016064651080088313002c0c4ca1f0011061e0058187943a00220c0c00b0303286c004417d932e001a0b1c993000d05864c8800682bf263c0034159931a001a0a8c98b000d053e4b1800682932574003414592b6001a0a0c959000d04fe4a98006827b252c003413b928e001a09cc945000d04de0038137927e001209ac007026b24f40024133800e04ce49d80048263001c098c939000904be003812f926e0012096c915000504ae3eb800282531f4400141258e2a002a090c7130015047e385800a82371c1c00541198dc6000a08ac6e1000504463168006821b18ac003410b8c52001a084c627000d041e3128006820b188c00341038b82000a080c5bb000503fe237800881db11b400440e788d60022072c4690011038e231800881bf118400440d188be002205cc43f001102d621e8008815b10e400440ab886a0022054c4310011029e2148008814b109c004409d883a002204ac009012b106400540938012024e208800a81230e8c002408f873e0012046c39d0009022e1cd800481130e64002408786ee0012042c3750009020e1b8800481030dbc002407f86d6001203ec369000901c61b3800480db0d94002406986be0012033c35b000901961ac800480c70014031c351000d018619b800080bf0cb4000405d8656000202dc1eb000101660f4800080af079c000405583c60002029c1e10001013609d8008808f04e40044045826e0022021c133001101060968008807f04ac004403d8216000201dc109000100e60838000806f0414000403382020002018c091000900b6047800480570234002402781160012012c0890009008e04380048043020c002401f8102000200ec07f0001006e03e8000803301a4000401780ca000200ac05f0001004e02280008023010c000400f80820002006c03d0001) (q (ReplayFast.packedGroup 6 0x2faa0b3c16b02cf059c600417b85b230020b6c16d02f705ec0e343fb95ba0fee6488ae287f308ec1fcc4a907f3084c0e143f794c22b821facd7b07eb19a46be43f386a22b821f8c5af17c10fbe17c83ef982a0c021a8ca6306a30d445fe43ed83a208da1f5cbbb17fd0b3610782cc87d33d641f4c8b71eb50b4e7b982d39eea0b4e16983e985ba30021f3c1ef18010f96107823a87b701fc12b43d997d60f6610c83d9818609e21ebcbe507af0e241ebc0f907af02841dd43d58cb60f5633381c487a701d41e9c09b07110f465ff83d1976e0f4664f8bbc879f2edc5ff43cd87120f2e04d8be0879312941e4c49b17050f064938a0c877f21cc1dfc20f17d50ef63f383bd8fc60aba1ddc0c3077703240e143b9951e0ee64908adc876f05d41dbc169038d0ed614883b590ea2faa07ac07b01e90ece5fe83b397920ece5818b3c87632ff41d8cbd11679034e5eb80d395162df2067c0cf01a7034c0e1413f97ee04fe508813f827e2832166c14b047509a65f9826997c209a6458826980d209a613482cd849a0b3616683b1892612c21d5c16f075705cc60043a984ea2faa1d3cae3074f325456d43a597ca0e9603a80f6874724841d1c92f07430c7c5fa439f95c20e7e6538adc866326bc19841838306071a1cec6d117c90e3e548838f88fe0e3e1c78ad887372d141cdc51717fd0e661908bf4867b0cf41ccc4c117f903f607e8be4872f0e0c1cbc37d065d0e5627c8bfc8047008c1cac02104ad0e4e13a8bea87230f241c8c3c507232fdc1c8ca0d071f24845fa438d97fe0e36143838d89720c721c4c0f517c90bde17b8bf2870f2f941c3c6cf070f31fc36843858b020aa21c1caa107072a640e5438197ee0e065068381996628521becaa706fb2a7c0e541a183422f9a1aeca6106bb0d745f3437186e240121b7c36f20bd0dee1b8900686f30dc4804437786de41821bacbe506eb26741b9c68f0d990dc67ff837183ce40021b7d05b06df07a482e436d850e094a1a4c78306910d9641d8365907a0d961b28bec86af0d5c80e436b86ae407a1b4c35720410d9e437836790e60d9e43a836797fe0d9e25c825286cb2f9c1b2c1f5034d0d8e4338bea86c320d41ac41a98f7a06a63e381a983520d220d1c1a317cd034e34880d381a62faa17ec2fd17e50d7e48e8a0c85f70bec5f9435d94c20d7653181a280fb2ffc03ec06d00fb01f42b5435b93360d6e4d381c486b3083c11d4357a02e0d5e002901886ab06c45f54353850e0aca1a8c45306a329a45f3434f93560d3e54b8b7c869b27340e2434b93420d2e4da81c486931dec0e54347815a071a08bc117068f1bcc5f24345938607121a1cbff06872e1c1a1c9eb17710d063be83418f0e072a19fcbf7067f270c19fc99d14250cf6582833d898e2ffa19cca670673249c56c433789360cde2528b84866b283c5fb433383560cce0d881c686632f94198c9b1066326ac198c0f9066301ec5fa432f8ada2ffa196c1e9038d0cae550832b94922b82194c77f06531c7c3e2431d8ad62ffa18dc17504b10c5e5ed8bf686030c045f94311a192436a000c0011fb10c0e0008fd685ff00047ea42f580023f4a0f0c1e11d190bce0f08e8a85e3078474442ef83c23a1a176c1e11d090ba60f08e828027004c70d4235846a381a173c2351c090b9611a8e0285c708d470042e1846a37fa110c2211bc10b561108dde859f08846ee42cb8442376a163c2211bb1005600a8dce858300546e641cf839e36c215fc1cf1b5d04060808d86857b04046c24241848235aa15ac2411ad108c61188d5a855708c46ac41db83b6352a152c1db1a9103860708d3a846f08dc694428d846e349a0e8c1d11a2d0a2e0e88d14805300a46754285805233a210fc21f19b109ee10f8cd684e34334661426f97f62d4a136cbfb161d09ae5f888f684d32fbc165426597ee09965068265941e099609e826599620712131c27d04b1097e56d825f924e2fda0d3c1a717cd09365fc824d97fa093657684ae84970ab45f642498e9209263a881ca848f2fcc123c921048f24bc123cbf5048f0ae417b4243935e2df211ec921047b2a3c56c422396862e02000cfcd000300047e741e19cfe07860f08e80802b073c00acdb5002b005411141cf8202073e0e7823c802b073c00ac0151b1904061208101820235b20e7c101039f073c6b842419aca09066b3809f813e09065f282418c962f8a04fc09f04832f84120c64f17c508f66c4823d9b26366a080c101047b08c46ae4101820208f60ed8d4c82030384080c1011a79038611b80e181c234aa11bcd23046f349403bc077046f18445f2407780ee08de3068be0802708d4009c0131c1108d66fd823583c637f2009c013046b005411ac1cf046b37dc11acde7046b364c11ac235046f367411bcd8b046f363411bcd7d046f35bc11bcd67046f19b45f14235844208d6009823581c208d6080823583b608d60e78235846208d66fb82359b2608d66fc82359bc208d611c82359b9a08d66d98235846a08de69582379a7a08de11b823d9a9a08f66ae8d708473379c11ccde5047336ec11ccc391b7908de0708237820208de0ed8237846208de6f382379bca08de6d982379b6a08de6d082379b4608de6cd82379b1208de11a82379a5608de69e82379a9a08de6ae82379ada08de6b282379ace08de06c82378d5a) (ReplayFast.packedGroup 6 0xb8e1e382e2848337ac17141db83b609021e3c1db1bd90b566e582d486f7372416a42cf9b8e0b3a1bccdc5059d0b2e1bc82ca8463370416541db83b608c21bccdc303b7076c6d241d183b636a2080c10103a10af615e81d083b736540edc1db1afd0dde0ed8d82805300a41f64311a18a0c421b8d0c7062109c665f827086df3304138420b841610d210dc21b0809082e10584368437086c203436b86d610fa1b4c36908190dae1b5844486d30da4207436b86d60dda1b4c36906dd0dae828844886d3413c208435786ae112a179c2f308a10bc617883c686af0dc41b442f385e60daa178c2f106ad0dc61b8901485e70bcc80942f185e240421b8c41306f10bce179837a85e30bc41b844139fe2114a179cfef08a90bc67f6841283d73cd40f542ef88be10ea176c46108b10ba6231845c85c3120c238428189120a02163c46f058f3bf423d42b59daa12420f0c1e108790aae179846a854b0bc4236428d85de1262145c2ed09390a1620a82859cd20ba2120cde905c108c66df82c681c3038412041db83b60ad2070c0e10461076e14282aa81c303840ed4285854a0a1669c8285851a0a1667e828a84e30a14138c27119a9102e1cd840a8a17108c5f944298e7210a2218c43117cd0f3630783cc870b0e145f64509906e2fb2123c927048d115e1a8845684bf161412f4269814a09a213cc27917d509ce1398bea8a03159c5ff44ff90d62faa27ec8a117d907760ee86e489f7218c5f544f990ca2faa192c32517e90be617c8bf289ef1b3c5f24035806a2f820d2c1a517cd067e0cf8be689eb2cf45fe44f390d22faa278c6cb17c913be5088bf689db285c5fb44eb94262fda271c1e30e3113864768bf289bf15945ff44dd91e62fca26dc007146509b619e826c85630ac45f642af855e2fb2154c2a917d90ab61568bec89b31b345f244d58d922f92269c5b717c103e607c8be4899f1a045f144cd8ee62f9a07dc0fb17c90c8e1918bf4864f0c9c5fa40f781ee2f92265ca0d17ed00be0178be0899323ac5f944c791d22fca260c5dd17c510765e6841d95b2107620e8adc897707944a844b384fa12ce14384af97d612be5a18bfe8883249c220ca6515b107a60f48440895b2bb4256cbd30485128e5ea8242863f01dc18fc60b063d00a60148cfe882b1054749449d882a3a5224cc4151d2d125e7758eee892b3bac77844919dd63bb2244cf131e2d120e7898f1888f73c4c78a428185023c9a238c2811e5111be1408f248827104c7fc43c7878e40a2208c41120ad103e2079066881b10348374407880e425a202c405213d102620490ae88db105474c446b882a3a6a234ceeb1de5119e7758ef488cb3bac77b44639e263c6a230cf131e39117e7898f1e88bb0a04795445985023cb222ac4131ff5114e2098ffc88a30f1c815444b878e40b2224c41120b111162079068887f1034838443d882a3a7221dc2811e5d10e620490b0802b005470c4437880e426221ac4052141004e0098e3288671e2c219c77f039510c6222843182ea0692217c143085f05540e3442d90522ff2215c4870857122c0e3407380ee01ce03d807380e610ae5fa842b97c210ae453842b93562402214c8af08532a1c5194275877609d2213ca8b084f1f8c56c442597ee10964bd8be2884726145f14421951610863f38ad8879b2f941e6c077079b182c1e6441f84fa0aba20eca5907050bae5fa82eb80f60baa20dc10b06c50bae1758bf48643025c0e142eb86460bae1758320804f009c0e14419924210661d1841985722fd220bc689082f1a3c0e2433982ba2f82186c5b317c10c16182830d861a3002160cbe1058300bc160cc0f006908862ec82218bba08865f382218296088213dc33917e508e63bd87c4846f1bd411bc6f9055108d6530823586a208d65f3822183ea067a10fc0cd038507466c98d988027004c00ac235002b00540e8c10103a309040e8c23103a3076c0e8c0e103a308dc0e8c1d1043f00a410fccff043f33ec10fc21f04432f9c110c22104732f8411cc05119f1088600a8221820208861208221846208860ed822181c2088611b822183a20886014822199fe088667d822197c608862ee8cf8843f005410fc101043f090410fc231043f076c10fc0e1043f08dc10fc1d1043f00a410fccff043f33ec10fccf9043f17945f14015802a087e0e7821f9b26366200ac015043f37d410fc2d5043f37cc10fc2391b9100a6014821f843e088613882219982088665f822184f6088666882219822334a00ac221002b0054160c2bf0583368c160cda105830b0420bcdbb082f30d46de44159d2210563f38e8e85031054140cbeb0503105c140cbed05033c8c140c2811e41105620a841997fe10667918419910a3c8220bcf23082f0ed479044159e4610561498f2088273fcc209c1e51fe90f1e1e3841397ea104e5fb8413935640921e3c413078f2f941e3d025078f0f1c8114413a04a104e4de90228823414c208c00720a9103e832840f86a2418a206d06b081b00248364409a156102685684098812102e5a58bea881342b4204c39b2155101e203840997fa10262529094880f2bb484a4405a136101619e909c880718ec0e2417994be2b8a0b8c17902e305c460044019eb210064548f5a87ff3dcc1ffcf7507ff234c1ffc8c718050ff600281c484ef42f4860416b84ee))) (q (ReplayFast.packedGroup 6 0xb7e28b82df86d60b7e82382df89120b7e7f182df88da0b7e7d582df9f5a0b7e7d182df9f420b7e7c882df861e0b7e7bd82df83860b7e7ba82df85be3dca2d9ce270b670b2c2d9ce1f0b6708c42d9c81b0b6735f401445b18ea6072a27dc21509f7083c27d45af842a16be10783628b3341f42ccc42b20f5164e5f28593838a164e20b85938c7e0e722c8cbff0b2309fc5f5458f8856163e2428ab883572fac0d5c217035706ac0b5458b881a3aa22c4c4910a35161e0e4816a8aff2fd42bfcfb90aff15fc2c2cf590b0b0aec7ad41b39ca206ce0d98e4e8b070ae42c1c079005d058e0b181c48aff3d8c2bfc46f0aff3e042bfcfe50aff3e542bfc5170aff3eac2bfc36b0afb11b42bed0470afb3f8c244457997ca15e61dd80fa8aeb21cc2bac3bf0aeb2fac2bac29104b100ee131803b84ae00ee008803b807630022b8c78f0ae31e340e5456f872215b64be8bf687df0fbc5f942fd97ee0bf605d834485ef2fdc17bc0bb09d501c617e807180e20bda287ce510a1f10cc72740878c76021e326808781762fda010c50f0043083c010c23b0043129c010c4a900430edc010c25b00430964010c021010f021c0e1456b80a215ae2ec81a0891f41f4247d07b091f123c2b5c48d1801159667c856580a233ea1bed07d06fb0df483d43458aca2fda10ece1f043b05dc70e418397d6060e0d58183843a09e20bdc2d102f502ee4e48344816302ec058c0b1038505fe0bf81828a5f1f14297c2390a5d15a66d185698196368216dcf7505b70b6c7b9456784ae159e05a825a8acb13ac2b2cca90669158e01f81828ac31c842b0c7390705157e55681e887cf29841f3c35107cf052c1f3c3ab07cf0d741f3c1a507cf012c1f34559876e094a269cbe109a70c34269cc7b09a5155e10a84f28aa3046c2a8c7830aa3293c2a84553842208ea2a8ca5b0395100e32684028a8329ec0e5453f839614fe1c1853f96020faa29dc08704b514e62268539888e071a29bd07d0a6f2ab483d417180a205c62ed82fa82cf059c0b8c171038d14be3c181ca8a5b05d40e3408b8116070a033c067038514a632c81c48a4f3e14293cf810a4f1444293cf990a4f3e54293cfaf0a4f3eac293c46f0a4f11b4293cfe50a4f3f8c293c5170a4f1224293d04706d513065f384c1876e0692234c04f17c10146028846989822f8221ec335087b0514132438b871610f64bf8bfc886f3e3c7d444359f1e3e92163cf5f1eed076e0ed8f7c85033d7c7be41f9858e07e20f5c28103d510a616381ea882b3afc21e42b59d7e0ad2142c2851d49101e71d8e54880b38ec72d43ed9c22388a165ce111c5109061658240846308c412041ed88d2076e0ed81ed83da0a06140828b886e0a2e21a828b882a0a2e14583c7880e0f1e20282e387da0b8e1e382e385960b8a20fca5708510b2e0e882ca81c3107c5f640298052038215ec0290579040601481008a4300a42904469805211a20edc02903b507b601481ec850300a41404437805210da21ac029086910560148414851700a414544078052101a202c02908090fb601483ec878f00a41e342e380520b8a165c02905950dde014837683a300a40e8452391262c5a28fc893157d147644988fa892727a44f34485957a2aea22dcb5716a90a5614a84848413124c22d41cf8926082206bc51f01ad02fe28e80be820304040e74521820236aa15ec2bd0a410dde1bb8da681c303846d3452181c236b20e8c0e103a110e621c90b88a3710e485b420ba102082a23dd08308f51246840847a86d70dac83c435786ae124228bc357207500067da800088e33ed423845119f6611c224ecf891f3912667c38f9c88cf3e247cf400b80163dba229c4671edd0bbe22982ee88bf114c22f445188a2117a24bceb51d9d104e75a8ed083c339940f0437b9cca104a009c0131c990b560098e4a857f0afc16a41cf839e0dea1bbc3771b2d03860708d96892b42ec860427199a209c21b7ccd106dd120e669836e86d30da483b42f385e6120a248c2f320791226179903685e30bc481a448385e240e2070c0e11b010406070810086ef03841bb4439a15210e2204d0a70811082e845820a88f74224105421ba10e086a1b5d04b06d50d5e7f4835680033f2c00044719f920002181cfc7060511be7e2830285ff3f0c17f446d9f820bfa17acfbf05e911ae7de82f488d311a47bc41db83b63d82234c1db1eb9002e7a4800a88cf3d1c00542079e8a081a232cf43040d07f67a081fc88c73cfc0fe41f99e7a07e2230cf3b03f107b623081ec83d73cdc0f641db83b607aa230c1db1e710bbe78882ee88bf3c3c17742ed9e1a0bb222ecf0b05d90ba678482e888b33c1c17442e19e0a0b8222acf0305c10a0622a8280858f3bfc14041db83b60b1a22ac1db1e01114e774846488a33b9c232444b9dca119a224cee308cd11167708468887f3b7c234443d9dba125221dcedb092910de21b8496856b3b5c24b41db83b60ad221bced903b7076c75e44359d82076e0ed8ea2882b076c75341e19cf60782209ce7d03c10aae73c82aa882339dc15542a59cea0a92207ce7305490a36738828c881b39bc146428b881a0a2a142ce6b0515076e0ed8284881b39b40edc1db1ca5101e72b81db83b638e2202ce3d03b7076c71043ed9c4a076e0ed8e0e878f076c70942e79be20b9a172cdef05c9) (q (ReplayFast.packedGroup 6 0x17dc067c0cf17d50cb6287832d8c960cb2170c45505c30b84316cefb0c5b0ad4316c57d0c59191e821864786d241fa172c2e50c8d172e1648be08afb39442bec7851c9d0dae176836b887e0dae2be85ca86af3f941abc35706d712241b543478c920712072c96901cb25cc0e240ab828602ae0aa80ab81ca02ae1a380aa8cab084412c4603990e133a2c2c6030b0b16145f040998132070a329c3570ca70bcc1b5d04706d5194632e82568c9f031c1d5464b9ca2192e72786118f0a18460e08bea8bf720c45f145eb82fe38722f2c4b3055d02c632e80b0856709f415943fd894a0ff624d8b7c816319ac058c3fd016116de43985b789722ffa2d9c813047500fe108803f847600fe01f82588b270d2c26c404380860d1a1bac3750b272f942c9c5b70b27164c2d9c9a909a9058e5fb816389b2058e30881628aff24bc5fb4423907a2f9a189c423062717941894565884615962f285fa8a4f1794293c4230a4d0f1e2f283c7884617aa1bdc5e506f7108c2bf42df88460b7e2f282de82b7056c1bdc5650b650bce21182f283db056c0f6c56503d90a2e0ad828b8aca0a2a171c56505c7056c1e341e182b607862b282e28027004c0f0437780260dea014c56500510af62b282bc85cf15941bb41d18aca0742165c15b059509062b282408203040417345218aca14820edc15b03b715940ed435788460d5a1f6c15b07d90dae2f2836a86d317941b4448988461222178c42305e107ae2b281eb82b607aa323c15b1c29190e0ad8e16802b00547184641907a2f8a086c10d0c83057c0e2435f97ee0d7e4d5835e894b2bb4252c4a517f9058e2658163827e058e277816392e6058a2e8ca8b0ba118fe3f387c48c172f94305c41709ed17d65fe85f5949217d658383b0878b01dc1e2c60b078b0f141c44557907a2f8a1a3c0e5068d10d65f68435855e10d611d84358512155a17ac46b05eb0bd421ac5f30869010602081c685ab027c16ac07705ab1b0c07b42bf934608ce5a48b8080270054009c2d5002738dc009ce350027004c119ce1d0467310470f41018aca040608082339b7a08ce6dd823384660afa2f9cfb70be717d47dc4423a016108e21185f397e617ce80685f387162fda211d00b0847108c80645e5a0ea17965469072802b00540adc5f302b72f840adc5e502b72f9c0adce0d02b7056c70545f39c1a17ce39d8e0a8bcb382c2f2c72b1c1915965f1856599f6159667c85658aca17962f28be6802738bc00942bf8a420afa2c2c5850be717cc5f945d780ee175a31ec1a50c7b30840d34637819a18de34d8637838618de0f3835a8c6b35ec31ac0b11af918ce1bf81c285873d64161c2c31eb509d613a8bea815f02bc319c0b7038518c60dd8bea8c5f00ac0e1462d880e0a12185c30b073118ae01282568aa72f842a9c2b9005d051e0a385528c530e64314cc4b0645189e15d83988c4b2fdc312c6fd0995188e15d831e8c4313d4310cba1074d187e6d1861f8d36368230ec2150c3b1fc411d44f389e62faa30dc07b03bd13ce1a484f28c33050c2a941a9952606a60d486198e4216ea055c42f015702ac12c461789a2185e1128258878b0f145fa44c7924e131a30ac2bb17e5184e25e82588be31ce42f8c7210be118263f086088c231354308c10709b11836215832e8a2f2b7428bcb9709dd0c4e7c283139f320c4e238831397ee0c4e2e18313a07e0c4e7c083138bf60c4e7ca83139f460c4e7d083139f620c4e189851788de145e0e385179fca145e16d85168c1311045fb45fb97ee17ee81f85fa8c0b3dd4302cc4f1ee5180e7ac860385923d6a300cbed0c0315ec2ffc287055917f613e82ac8afb3a7c2bec2151d41145e7bd85178a2e15f67c8857d86d615f67d6857c8bef368c2fbc6911b41162e22a858b9cb2162e21d858b8b163b0a1f0d02f07c340c41efc3e107bf0f7c0e145eb97ee17ae2e185eb8bd617de81f85f79f0a17de7cc85f788e217de2fe85f785be17de7d185f78bee3e822fecbf70bfb40fc2fec5eb0bf7170c29345f78626071a2facfa30beb31547d045f39eb217ce4588f5a8be3072c2f8c3830be3292c57145ef915e136a17dc2f905f7312c17d45ed9f4617b67d085ed862a17b61848c008bd73f742f5c92f1fb517a652685e994b2072a16bcf7505af0b5c7b945e180ee17862e485d687a327b41e8459786de165e2cb82708bbf0eec2e941d783ae177e3de85d78d8e0e222eac32d0865174e07e85d3984a03ea1e7c9ed079d17461c18ae083bb274c0ee40f58b9203d64d580f5935e03d607a8bf4875f0ebc2e8c3c30385173e7d185cf86263e822e5cead1d8d17264d88bf6849309242e4c00902fd16f62de8bfc8b8f075c2e3c0750b8f1ccc5f045bf83ce07120abc1570b7f054c2dfc5bf0f79107e003841e897722b425d406f80d601be0378c008b8b2d0c5c245c3a05e170e4ea9030864f083c0b540df81be0c9a0ebc07703af075c3de45c189662e122dfc60717c116f664984f48b7729fc2ddca93039516e658084f48b631d642d845b38a4216ce1bc85b385ca16ce70a85b28a3f223428fcab90a3f147c448430f9f460c3e1878fa08a472244291c52304d916de31f85b78ca6071229fc08104ad04865ff812186c6048627c8121824214fa2dace1f0b6b05b470e42df9f020b7e7ca82df9f620b7e23782df9fca) (ReplayFast.packedGroup 6 0x49673081258822049675881259d960496209812588be049622981259c6e049671681259c86049672e8125881e049675681259d8e0496225812588ba049623281259ed6049624e81258596049671f81259cb2049620681259d5204967618125888a049622c812588c604967b381259f0a04967cc812597ce049610f812588aa049623081259ec604967c081259f2a04967d881258002049620081259ef604962f981259f22049210fc68906ed033e54580cf97aa196a016c1d1005b00a4016c271005b368c016cda1005b033c016c02d043f087c5f244018202100600a8401802610063688401858610063448401892e100673084018822100675884019d96100622f840188a6100624c84019c6e100671684019c86100672e8401881e100675684019d8e1006225840188ba100623284019ed610067c184019f321006238840197ce100616584019c7e100672c8401881a100675484019d861006222840188b2100623184019ece10067bf84019f2a10067d8840188de10061ab84019fc6100623684019f5a10067c884019ef610067b1840188c2100622a8377882a0dde1428377843a0dde1f6840685f70bec5f94013802a004e1bb8013802610062be8bea80270054009c3770027004c200c1b31ccd00560808015802a100671584018c86100610e8e3485871004161cbf305871614161c2c317e90dde730837684a702c4129426597ee09964e482648db31dac36cc051033d040608086d79bce1b5e08b8de487d30af41f4c37907d30b3c1f4cdbb07d315a401442c387d20b0e1618be08b07160c5f046d5822e0bda369c14503891a7e817869f869a40c2341c69f17d5191e2078647854a191e733864783663962302cf850c0b3e64302cf9b0c0b3e2c302c6051efd1646244859185e216468238646884b2d24212cb410b210d7e08b835f884a0d7a213cbd7084d1836259860d9686183620585cb8c1a2ffa17fc8b10b9504967d581259f4e0496181812585fe1a0a08fc125023f047c3e2411b8f7a046e08d87c08da33f74368c57f1fb5019e0e0816a8047008c03344d5889e1352333c4a50ccf126c5be427b8fce09ee227827a89ab249c5f940df81be0e821c3cbe5070f13541c3c667070d1b3e5c186cf995a2e122f3c5e717c51b363f386cd8fc60aa2365cf7b0d9711b4365cf971f5517f62fe8bec8d932f645be46c79516090a2c5cbeb0b173be42c5c57d0b151b0e24d86c397fa1b0e41a8be28d832e44570455380ee154e303846988d2154a310c62106691afe35c8bf28d7b15b435ecbf70d7b26b418bcbf7062f045c18bc3170d772484265456d8ada2f8a012c0250725199e4da841681070234041c0830ccd1ae65f386b9876e18f20d4c075035301ec0d4cbe1035301dc0d4c1a90d7318b435cc3490f811ad63598be68b6305942d8c725047505b62d8816c815311f4054c47701530edc054c1c701531564054c0a903491ace21784c0895f12e4257c20f095d193e0278bf2807b2fac01ec20f007b0e4c01ec03d0c9d15065508541870615062a086b394aa2b62358cbfd0d63113c1ca46af95162e122c4cbff0b1312542c4c5370b111ab64c08bf68c5318ec33740e397ea038e071862981fe18a205ac0b517d9022e54387c48103020404546a997ee1aa65ea86a997ee1aa64d783c08b6300242d843c187822fda079c07701e51a9e058825681e726f4079c0f309a91a9613c86a581da0e4a048c16b0123024413c45df9f1a177e3028f8a86c70d8c5f543d7832e2b721e1c99b07872d045c043af97ca0ebe1eb83af875e0f0e1e185df812e177a350c1170d432264350c28905590d8e5a1836390e60d8a2eecbe70bbb176c2eec5dd0d432fcc350c44f033d02660518098822f045c5f1463797da18de31b80b4878b181c1e245ff8aee17fa23dca5f15b1075e2e481d686d30da423d4015802a3922321c0151c8d040608086428c6f045c5f1450d938e14364e58c0282cb1cec0b2cbe102c9045e37f8117822e2fb2010c50d004117962f28bec818b031431b43c5878a2f92320c64117cd055e0a581568b8f1f9c2e3457590ee15d2343c68717fd198637c86608c132a2c304463d8c7a2f9a2e9c5d317c9165e2cb8be08d372fac34dc27f0d37141c0b54541950a1502163cf91058f3e4c163c2c71f191a1e1478686869b27141a644018b0a10062008bf48d33129434cc52b0d33102c5c2469597ca1a5637884d48d2320ec5f6429397fe0a4e149831c8d1b10cc3e1468b86b62df2344ce9f0d13085475045df8bbe2f92343c4b9065d0b1e7c582c78c0a0b1a315c0310c551a1603b868580f61ef2341cfe306ad106e083841a8d03031410f467f88562b7233ec3030cfb0d5c33ecfe30cef11b433bc2ff0cef17cc7d3432d83760cb21f8c7bd07e3310c3e4430197c20c065f9830186020fc617c83f185760fc62ee83f087a70f4c5f2466f97c219be0a9866f80ea19be027866f857219be04d802e8a7f020c29f466d8b7619b60e5866d967e2e12333c0250385199671f86659c82199671a8665843a0fb2330c9bd027d197e41e8be28cb726bc5c041218242196e5e48bfe816b07d415440ad816a02b6056832e8caf2f1c2e2462d80ee18b603d862d80ea18b63de862d8e722f82047cbf7011f26bc27540898112023e047838c819f368c067cda1019f)))) (q (q (ReplayFast.packedGroup 6 0x18141ffc01307ff11441ffc45307ff3e2c1ffc49d07ff0b1c1ffc46107ff1c141ffcf8107ff09cc1ffcf9507ff10a41ffcfb107ff0ad41ffc00107ff0a141ffc40707ff0fb41ffc23107ff00a41ffcda307ff36841ffc69d07ff1a5c1ff474f89221d3e37081c685bf1ca416fc2df038d1c7638e80288c571c14315c6f90c573e14315474d990a2f8a389c71307d91d2e5ea8bf6892f1c1424bc6f9092d18be31782748e932f9c3a4c1a10e9330fc0d1447788fa11de23b83b68e8f0af43a3c3790e8f0b943a3ce270e8f38fc3a3ce590e8f10143a3ce510e8f0fb43a3c859037b08c40decda3005104a60de8129909204a6094874782321d1e5ce826e8467266c119445b8e8e116e13e845b8fce0ac2137c88b04df09bc22dc45b111d1d1e2e4874793561d1e1c487478d0a2fd2395c4050e571034395c7070e573b0c395c43b0e570ba4395c2e10e57118c39547458376071a39fc46f0e7f3eac39fc73f06ad099613283348e870f843a1c0030d3d1d061dd8741866609e22fbc3790bef0b3c2fbcdbd0bef17dc014473f88da1bca39ec23107d91cee07181c6848f013c12346df822e1b7e37e82a888d3266c39d414d97ee05365f0814d83ea05360a68469856211a623486df822e1b7e5f986df92f61b7a39dcb41170d1b560fa82ae81fb03dc07ec0fd0dab172436a462b88ce1ca2046c08d0c5718ac0e1468989aa1a22032c06507291cde07f83988e533ee4394cbf50e530254394c5cf0e53166439447339af61cce0588d7c8e6311dc398c47d09810bc617a82f1a0860bc638182f08d07101c341c4610d070a14341c7050d070ad4341cf810d0710a4341472f81ee1cbe25c872f871a1cbe04182568e5b12fc396c37f07291cae37c872b88c21cae7bf872b8e0a1cae7ca872b9ef61cae7d8872a8d5b1ab4396c97d07291cae7c886da808f2fac023c3bb008d1ca629384908e4b0cf412c46839f3609ce14082739f2e09ce16182739f6209ce0008400808f09d4023c04704e516fe6d085bf8e3a16fe34185be8e471a0c0e246e388c61be22b8ce510ae315c472743ff97e60ffe7c583ff87fe1b8a38fcbd3069d1c766d1871d8d023682371cf950cb5087e71b821f97ce087e72c821f881a087e383821f9d86087e222821f843e1b8e22c86e388aa1b8e23186e388c21b8e37c86e38e0a1b8a38dc7070e13118c384cec30e131be4384c43b0e133e14384c4550e13119c384c4610e11190e7cb86428e3326ac364470b9ca21c2e727870b837e1c2a38bc40d0e0d1c566c98713805208c2367cbc70d9f2d0c367432d9ca20cb61968e4e8cd735ec335c66b1af91c4625c83948e1f1154386c4610e091c2e0dc8c008e131c1429346d78dda1b5e72186d78e021b5e20886d78df61b5e15e86d786f21b5e17286d79c4e1b5e71f86d79cbe1b5e20786d78dfe1b5e76686d788261b5e22486d785de1b5e22986d79f1a1b5e5f986d797d61b5e77d86d78ad21b5e22e86d780521b5e23286d784621b5e37b86d787da1b5e24e86d7880a1b5e28886d7881a1b5e38386d79d921b5e21f86d788b21b5e23186d78df21b5e7c286d78a4e1b5e7cc86d78e0a1b5e7d786d788c21b5e23786d788aa1b5e1ab86d788761b5e37986d79d8a1b5e23686d7850a1b5e7d586d7880e1b5e7ca86d79c9e1b5e7bf86d7837e0b4a368c0b10ab11a261a88ad88b170a042c5cf970b170b0c2c5cfab0b1719dc2c5cfa70b171bcc2c5c46b0b1712242c5c7030b17411c2b2c2f10acb410c1b4d08506d10b1e344858a85870b0c16342e58dae0b921abc6d106ad0b8634482e086271b4418944978da215921bdc6d106f50b7e36882de82b71b5c0ad41ed8d1207b636b81ed858607b2145c68905171b5c14542e38dae0b8a0f0c6d703c1090636b824084631b5c118400b8586002a0edc68903b71b5c0ed428185860a020f5c68903d71b5c0f544538586114a142c6890509004e00984978d12125a209c6890827004c20947078d123aa2382c2c31ec51c0e3688fe0802b00547304101820238b2380c0151cc51bfe3448eac8df71a2475846f985863d9a37bc2c31ed51bce3688fe28ddf1b447f246ed820238aa374d0850b11190e7d886428d07368c341c5690d051b9e0b086d287af1f9c1ebc3d708411b961a8823c8dc73e14371c4670a4d1b2e5fb86cb979a0bf22efc7390bbf1c840e545278da2149e7c285279f02149e7cd85279f5e149e23785278002149e1ab85278a4e177e7f185df8bbe1b2a370cbf30dc33e34370c2db02491b7e49383348dbb25e427a453b8a76096236dcbf70db740fc36dc5c3080117ae2f58e1e8cfb1bf45f1465b9ef6190e7c884018da2100221bcbed086f07d415842f5886e0bd22c2c1010b0b1b5c2c2c6890b0b0b0c2c2c6d10b0b38ac2c2ce430b0b39742c2c40f0b0b3ab42c2cec70b0b10fc2c2c2bd0b0b0de42c2c2e50b0b389c2c2ce3f0b0b39642c2c40d0b0b3aa42c2cec30b0b10ec2c2c2e90b0b118c2c2cf670b0b2fac2c2cefb0b0b15a42c2c4550b0b00a42c2c4610b0b08c42c2cf630b0b0fb42c2cf810b0b101c2c2cf950b0b0a142c2cfb10b0b0ad42c2c0010b0b10a42c2c2810b0b3e44200cfad0cf908665f582198432030e5f580c381860e4a1bbc0a106ef364c1bbc6350051049608081258026049600a81258d12049616181258da2) (q (ReplayFast.packedGroup 6 0x44c006c6c5001b027c006cbf5001b01ec006c0f7001b0174006c599001b1244006cbfd001b15b4006c117001b40fc006cbf7001b04f4006c00d029b0d440a6c4f5029b057c0a6c629029b18ec0a6cbf3029b05340b0c92702c305e40b0c12d02c304640b0c19b02c310ac28f415fa07e057e5fb815f8aa2057e21e815f8e52057e493815f8d722fca006cbf5001b01ec006cbe7001b067c006c1a5001b00340afc16f02bf11dc0afc3b702bf0c540afc61b02bf03fc0afc74302bf01a41cc405d97ea017603d805d97ce017623e805d813a0176052805d8c3601760d2805d873201761d0805d802e017602e83aa827f1b1409fc09f027f172409fcbf5027f01ec09fc0f7027f2fdc09fcbe7027f129409fc14b027f1a5c09fcbf3027f18f409fc629027f19bc09fc175027f11dc09fc35b027f186c09fc5f5027f005c09fc0e3027f177c09fc3ab027f071c09fc7c9027f0cec09fc0a5063d042604f8109894a04265458109970a04265a18109859a2faa055c5d7015731b4055c13f015702ac084cbff0213175c084c74d02132f9c084c09f02131d2c084c7e302132a2c084c10902bf057c0b0cbeb02c30d640b0c16502c31294153415f96860cda084c873021104fe055813f97fe04fe2eb813f8e9a04fe0af8be68273322427e410997d604263a58109876a042643b8109877e042611d810982ca04260aa81098c2e042634c81098f8a02be03383b68157175c055c74b01572f8c055c74d015715ec055cc6f01574214055cbf701573cc4055c6fd01571f8c055c4fd01571a44055c825015719c4055cd7d0157364c055ce3701572f9c055cbf7015740fc055d0a5015702bc055ce6701570ed4055c09f015700fc055ced301572a2c055cbf701570dc4055d0b301573aec055c4a501571284055c49f01570cdc055c3fd01571a64055c59901572e7c055c13d015709dc055c7430157146c055c1090157083c055c3590157213c055c275015705ac055c0ab027314fc26f410997ee04265458109848604266de810997d6042677c81098afa042642681099b460422057ce37015f2f9c057c21d015f1bb4057ce43015f1c04057ced3015f0ed4057c7e3015f2a2c057c689015f0dc4057d0b3015f3aec057c013015f027c057c14b015f1294057c0f5015f0b34057c147015f057c057c23b015f1284057c49f015f0cdc057c3fd015f0c5c057c243015f2fac057cef9015f1664057c277015f084c057c84d015f1724057cbf5015f3ee4057cdbd015f15f4057c451015f146c057c3e1015f368c057c07b015f1d1c057ce5d015f114c057c491015f00a4057c0f7015f0aac057c2a5015f08c4057c033015f1bec057c6ff015f0fb4057cecb015f3b1c057c407015f1124057c43f015f0a34057c45d015f1164057c707015f1194057c463015f3b0c057c6f7015f1be4057c43b015f3e14057c455015f119c057c461015f1c14057c729015f149c057c4c1015f1564057c30f015f07bc057c1f7015f02bc18a4109802a042620881098df6042676581098892042622e810988ca042637b81098a4204261bc810985ca042608081099c86042672e8109881e042637f81099d8e042621f810988b2042623181098df204267c281098052042611881098596042671f81099cb2042620681098e0e042676181098876042622a810988c2042638281099f0204267cd810980260426228810988a60426233810997ee042637e8109a07e0426248810984e604262148109856a04261428109880e04261f6810983c204262da81098e5204264d58109924204265c381098c4a04262778109827e04260b08109827204262018109838a0426084848286c725ec1e042d383720b4e0df82d385a61caa18acbf5062b3ee418ac5ed0a4d05b670f816d82da38720b3cfa302cf3e840b3c5cf02cf0c540b3c30902cd02e629080b986f202e617280b9820202e672180b99cbe02e620780b98dfe02e676380b9887e02e65fb80b98b8602e681f80b9805202e62c280b9846202e632580b9838e02e61f680b981720d8e7b9872a81eb03d41fe42a795160a9e3f182a781a60a9e3de82a78bc20a9e08b82a7854e13f20afcbc702bf027c0afc14b02bf0b340afc4a502bf08ec0afcbeb02bf12840afc6cf02bf08540afc3bf02bf2d0c0afcbf502bf0d8c0afc3c902bf106c0afc07b02bf1adc0afc5c902bf04f40afc15f0b7707142ddc0f70b77079c34042df9f720b7e23882df8b320b7e24882df97ea0b7e1f082de8b430de4172459b97c2166e1b7859b8b2e166e2d0859b8b3616ee2dd87be8bdf0c3c29345d797fa175e41d8be28b5b296c2f745a582aa169621785a5876e169626182588aa30f842a8c1e50d3d138615e85f6871317241c4cbf307132ff41c4c09f07130e24270c5d709c30f4c270c68509c306a4270c7c109c32f84270c55109c316b4270c5a509c313d4270c19d09c1169e3e085a78b4e1f1234bcbf70d2f2ff434bca5f0d2f249c34bca8b15b10c5e5448718821726ac18b4107820e042e08584fe87ff2fcc1ffcef907ff1bb41ffce4307ff1c041ffcbeb07ff15f41ffce5d07ff0aac1ffc6fb07ff3b2c1ffc44907ff11741ffc46507ff1bdc1ffc2bd07ff0de41ffc2e507ff389c1ffce3f07ff39641ffc2a507ff1bfc1ffcec707ff10fc1ffc45907ff118c1ffc6f907ff) (ReplayFast.packedGroup 6 0x41e38081078822041e37d81079d96041e00981079da6041e224810785de041e2298107813e041e30c81079b7a041e0828107827a041e0ac810797fe041e84281079892041e81f810792fa041e5f581079df2041e2be8107968e041e22e81079cba041e2328107881e041e37b81078dfe041e7638107887e041e22c810788c6041e37c81079f0a041e23381078212041e6c9810789c2041e17281079c4e041e71f8107858e041e23081078e0a041e7c081079f36041e083815f82a6057e0aa815f97c2057e2cc815f8c76057e201815f8922057e34f815f8bea057e139815f8852057e15a815f850a057e203815f87da057e118815f8052057e0e8815f9b46057e42c859a820f3ccc083cbe7020f2fd4083c031020f3b4c083ce67020f3aec083ce37020f0874083cbeb020f0414083cbed020f0ac4083cd93020f1384083c2e5020f389c083ce3f020f0b1c083c461020f1c14083c113020f043c083c117020f1bb4083ce43020f1c04083c411020f1bec083cecb020f004c083c449020f0bbc083c453020f3be4083c45d020f1194083c6f7020f15f4083ce5d020f103c083c6ff020f3b1c083c43f020f1164083c463020f1be4083cf85020f119c083cb47020f027c083c619020f3ee4083d085020f2ffc083d03f020f2ff4083c97d020f2a2c083c23b020f084c083c1bd020f057c083c7db020f1f94083c161020f04d4083c10703c318a40f0cbf303c3297c0f0c92703c313d40f0c33503c30e9c0f0c12d03c3066c0f0c34903c309b40f0c00703af163c58941619c6e058637681619c86058638081618822058637d81619d96058622481619df2058622e816188ca058637b816197d605862be81619cba058620781618dfe05867638161887e058622c816188c6058637c81619f0a0586082816189c2058617281619c4e058671f8161858e058623081618e0a05867c081619f360586009816185de0586229816188ce05867dc816197ea058609e81618d3e05860b081d78852075e15a81d7850a075e20381d787da075e11881d78052075e2df81d78956075e2cc81d78e52075e24881d78d720ffa0afcbeb02bf2f9c0afcbf502bf04f40afd08502bf40fc0afcbfd02bf25f40afc69702bf057c0ebcbf303af18a40ebc63d03af1a7c0ebc35b03af05bc0ebc17303af17d40ebc31503af0d240ebc49103af001c2cc41bd9e6606f601881bd9da606f673381bd843a06f637681bd9c8606f638081bd882206f637d81bd9d9606f622481bd9df206f622e81bd88ca06f637b81bd97d606f62be81bd9cba06f620781bd8dfe06f676381bd887e06f622c81bd88c606f637c81bd9f0a06f608281bd89c206f617281bd9c4e06f671f81bd858e06f623081bd8e0a06f67c081bd9f3606f600981bd85de06f622981bd88ce06f609e81bda10a06f65ff81bda07e06f65fe81bd92fa06f642481bd909a06f66d181bd805206f611881bd87da06f620381bd850a06f615a81bd885206f60af81bd8fb606f60b081bd826a06f631481bd97e606f652f81bd924e06f627a81bd866a06f61d381bd823206f60cd81bd8a4622320b0c28102c33e5c0b0cfb102c30b0c0b0cfad02c30c0c0b0c6ef02c31a7c0b0c35b02c309cc0b0c1e702c312440b0c58b02c316640b0c30f02c312ac0e1415f8d2e057e2d3813f8cde2fca084cbfd021325f4084c0ab02132fb4084ca8b02132f44084cbe70213027c084c7e702130a84084c3890213075c084c629021319bc084c5df021317d41ad400d97fa00365f1800d815600365f6800d951600365e8800d86e20036851800da16600363a6800d97ce003604f800d894a0036084800d970a00365be800d97fe003613b800d9892003628d800d97ee00361a7800d859a00365f3800d97da00360a5800d813e00360fa800d8b920036158800d821e0036089800d8d8a00365fa800d80f6003607b800d894a00365fb800d80ba00360a3800d97fa00362b6800d822e003611d800d842a0036545800d97d600365a3800d801a04fe09f815f8f36057e27f815f820e057e062815f80d2057e0a6815f8c7a057e0d2815f97e6057e1a8815f924e057e21e84f4829b2fd40a6c07b029b11dc0a6c3b7029b1cdc30d413f97d604fe5f3813f97ea04fe0a5813f8d2e04fe09f814d97e605363c2814d8c7a053623b861a801b3ccc006cef9001b2f9c006cbf7001b00c4006ced3001b3aec006cbeb001b15f4006c015001b38dc006cd93001b0414006c4e1001b0b94006c101001b390c006ce5d001b0aac006c6fb001b3b2c006c449001b1174006c465001b1bdc006c6c5001b36f4006c21d001b1d1c006c2a5001b1bfc006cec7001b004c006c451001b114c006cb47001b2124006c84d001b06f4006403190522ff2006cbeb001b15f4006cef9001b2fb4006cbe7001b027c006c14b001b08ec006c6c5001b1724006cbf5001b01ec006c0f7001b00c4006c1f5001b0ac4006c113001b043c006cbfd001b15b4006c4a5001b2a2c006cf33001b3aec006ce37001b3b4c006c21d001b051c006c43f001b0fb4006c13f001b1164006c407001b1f6c006c463001b0a34006c6f9001b1c1c006cf85001b3b0c006c467001b10ec006c70f001904166be81058cd60416082835a801b4214006cbff001b2f9c006cbed001b07d4006c5c9001b0ac4006c10f001b))) (q (q (ReplayFast.packedGroup 6 0x3ccc016c679005b19ec016c581005b42cc016c57b005b4214016c371005b0d8c016d0a5005b1624016cbf7005b170c016d03f005b3214016cebb005b004c016c09f005b1b2c016c2f7005b0d6c016cbf5005b3ee4016c5c9005b079c016c4a1005b00b402cc23100b30b2c02cc66500b3391402cce5f00b31c0402cc2ab00b3103c02cc6fb00b31bfc02ccecb00b33b1c02cc44900b310fc02cc2ef00b30dac02cc45300b3119402cc6f700b3127402cc3c900b308ec02cc4a500b3134402cc49f00b3170402cc36900b3185c02cc25700b32fac02cc27500b3062c02cc01100b30eec02cc57900b338d402cc2d500b309e402cc10f00b3044c02cc7c300b303b402cc05907df17ac1f7c5ed0dad0f2610783c984260f2677c83c9858e0f260e183c988b20f260fe83c988c20f26187849681730c0c05cc74b0173003405cc31f01730bc405cc60901733e3405cca8b0173399c05ccbe30173209c05cced30173364c05cc671017335f405cc83701733ccc05cc679017319ec05cc581017342cc05cc57b0173421405cc37101730d8c05cd0a50173162405ccbf70173321405ccebb0173004c05cc09f0173129405cc4d10173139c05cc4e50173128405cc49f0173170405cc3690173128c05cc03f01732fac05ccefb017336f405cc56901730d6405cc20f01730fa405cc451017300a405cc1530173185c05cc25701730b9405cc453017308c405cce350173040405cc2cb0173199405cce430173397c05cc64701731c0405cc2ab01731bfc05cc6fb01733b3405ccec70173112405cc43f0173117405cc4590173119405cc46301731bdc05cc6f90173127405ccf8501733e6405cc3c90173172405cc9ab01732fd405ccfb901730e9405cc47101730eec05cc0b907df02141f7ce1f07df0fbc1ffc75f07ff15fc56c43c987020f265c183c98afe0f2620583c987de0f2604282748767174c1d9c26105610e26250827484a70f5412943698b020da63a58369951617121b1cbe306c720f4006431f97c60c7e006831f907a2ff2181c2f106072f8c181c00d06072ffc181c57b060720f45fe42fd97d60bf677c82fd8ae20bf622a868285e32f8c178c00d05e320dc5f640fd97ee03f617b80fd85fa03f61ad80fd97ea03f60f380fd80f603f61dd80fc859b2cfc166ca79170d0a9e20582a78a4a2e12132c0c704cb06bc13c41e185e20da20edc46f03b70c0c0edc5f31f5506f637781bd83da06f60ed81bd9f2606f67d681bd8cee06f617a81bd8de606f6381865282c326ac35d400d801a14d2086c379021b1384086c521021b35f4086c66b021b04346d1415f97fa057e5e4815f97ee057e493815f94be188209ec61f0b7d042677c81098dda042672181098e0204265f581098afa042672e81098556042637d81099d960426224810988ba042623281098dee0426270810985ca042671381099c7e042672c8109854a042637f81099d8e042621f810988b2042623181098df204267c281099f320426009810988a204262298109893a04265fb81098b86042681f8109858e042623081098e0a04267c0810984e604267ca8109885204267d88109856a042600081098db6042614281099f22042620381099ef604261f6810985ae042638e8230820f2f9c083cbed020f07d4083c437020f08fc31e40ab96862e22006c4a5001b02ac006cbed001b0034083cbf7020f041c084c9ab02132fd4084cbe702132a2c084cbe302131724084c74b021315ec084cbff02131714084cbeb02131b1c084c46902132e14084c40b0213042409ec29d027b04f40afc15302bf2f840afc40302bf079c0afc4a102bf083c13a413d815604f65f6813d951604f6006813d8e9604f62bd813d97fe04f62e2813d97d604f604f813d8e9a0d62084c09f02130f4c084cbe10213100c084c1e7021315e425041079516041e3a58b7c80630d8c5fb400d81560036545800d97fa00365e8800d8e9a00365f3800d97c60036006803197ee00c60188107894a041e1e1810797fa041e4be810797da041e04f8107970a041e5be81078b8a041e12181078816041e5f5810784fa041e10781078476041e0b5810782ca041e0a9810788b6041e5f08107822e041e31d81078806041e13281078bea041e1d9810794aa041e56a810788661f12018c031094904162e482d4806302ac018cbed00632ffc018d085006342cc018d0a300632ff4018cbd100630dc4018c2770063146c018cc49006340fc018cbf700630034018ce6700632f8c018ca8b00631d34018cbe700633ccc018cebb0063004c018ce370063027c018cb8500632df4018c34f0063090c018c13d00630414018cdbd006300c4083ced3020f0874083c6ed020f390c083c701020f1044083c6fb020f3b2c083c449020f0bbc083c453020f041c084c5690213083c084c521021308ec084c5a502130de4084c15302130554084c64b02130b94084cbe102133974084ce27021318ec084c40f021338fc084cd9302131a7c084c6ff02130dac084ce59021300a4084cec702131194084c40d021308c4084c43f02131bdc084c70702130fb4084cec3021310ec084c2e902130b84084c4630213118431541078156041e79981078e9a041e75d81079cce041e71b810797ce041e5f6810797fa041e5e8810797ea041e0188107843a041e37681079c86) (ReplayFast.packedGroup 6 0x19ac0dec65d0389046e545811b8e96046e195811b894a046e29a811b8b8a046e5f5811b97c6046e107811b907a046e5f3811b815e046e2e0811b854e046e5be811b970a046e2e4811b863e046e1a8811b94aa046e52f811b8cda046e0de811b97e6046e178811a863f1b0427a410b82162fda186c5f9061b1e043df42398b9a08e611c84ce812b02545f343039b420c0e30f87228587026c161c15307c9025604a82c285ef031c01d42e79b260b9a17ac16505eb177c17ac56105eb002417ac11f0d7d0bce56482f3959a1882161c1430d7104ee19e831a82072f84081cbf702070b0c081c4cb02070cd4081c9cf0207300c081c5cd0207133c081c1030277196409dc30d027704ec05d42f182ca0bc605782f198f20bc65f082f18cde0bc602782f197ea0bc61e682f18542067a162c52f058b2fac162c27d058b083c0de42c397ee0b0e4e982c38dd60cd20dec7c5037b14bc0de428197560a065cb84f284df0d04137c5f90f7d085e5fe8217949216e2057c74b015f2fb4057c7e3015d07b60a181ed842e08ea076c97101d900062388001800207b62f98fae83c32fd40f0cfb90bdd046605884ce815f2fb4057c119015f2a2c057cbe3015f0784057c1ed015f04e4057c82d015f21cc057cbeb015f0594057c359015f026c057cbe1015f1c9c057c2d5015f02bc5f341ed83c207b65f181ed951607b608c81ed97da07b609c81ed8f8a07b641b81ed97ce02be1df80af90e602be5f580af876a02be26880af893e02be34c80af815e15d20f0cbe303c32fb40f0c83b17f906f6219816a835b249c0d6ca5715b1065e11e8bf483170e0c1cf41498502052616181499f2e05267d681499f4e052633b814988d6052637981498e061642095cefb0257004c095c01502571044095c6fb02573b2c095c45f0257114c095cbeb025715a4095c52102570de4095c2e502570404095ce2702573914095ce5d0257103c095c6ff02573b1c095c44b02571174095c46502571bdc095c49d02573ee4095ce3f02573964095c40d02571c1c095cec302571114095c4590257118c095c6f902573e14095cf99025711c4095cbf5025710ec095c58502571154095c63502571184095c30f02573ebc1bd4129897a04a60ba8574823f297c08fc927074d04665f6811997fe04660c581198ae6046663781199516046625281198d5e0466153811997c6046641b811982720466412811997ce04661da81198232047e16a811f9092047e5f5811f841e047e0b5811f84b2047e0e0811f876e127a08ccf3102332fb408ccbe3023320b408ccebb0233399c08cc837023338dc08ccbe70233209408cc21d02331bb408cce4302331c0408cc41102331bec08ccecb0233004c08cced30233112408cc2ef0233114c08ccbff0233062c08cc573023342cc08cc371023309dc08cc83b0233429408cc51b02332fdc08cca8b023304e408cc3b502331bf408cc4a502331b2408cc9a70233266c08cc4a3023336f408cc34f02333ee408ccbf502330a9c08cc6af0233421408cd03f0233003408ccbe1023319bc08cc09b023301d408cc15302332fcc08ccf8b023325ec08cc39f0233249c08cc335023306b408cc12b0233109c08cc119023f04a408fc197023f295c08fc26f023f394408fc1cb023f213c08fc84d023f397408fc11f02933be40a4cda30293103c0a4c483029311740a4c52102931bfc0a4c46502930de40a4cec702931bdc0a4c2e5029310fc0a4c49d0293389c0a4c459029338fc0a4c46302930b1c0a4c6f9029311840a4c60502931c140a4c47102933e040a4cf9502933ec40a4c1db02931bbc0a4cd9302930b9c0a4c23102930fb40a4c40702930a140a4c2b5029310a40a4c28102930b0c0a4cfad029319dc0a4c6f3029307840a4c2c5029300bc0a4c5e70293133c0a4c149037b1a2c0dec65d037b35ec0dec1ed037b06f4178c2f505e31244178c70305e341ec178c2f305e3153c178d04705e340bc2b241e185ce078611881e187da078629081e186f2078617281e19c4e078671f81e19cb2078620681e18e0e078676181e18876078637681e19c86078638081e18822078637d81e19d96078622481e19df2078622e81e188ca078637b81e19cba078620781e18dfe078676381e1887e078622c81e188c6078637c81e19f0a078600981e185de078622981e1893a07863a181e18e66078617e81e1891207860f681e1a08e078216ac7c105ab31e43e242398cc614a20c5cbed03172ff40c5c83b17c503f62cc80fd83c60df2076c9a7097502e65fa80b9835202e62ef80b9839602e61d080b99176136a02cca4900b3295402cc5df0a5d00b63908238801b0034016c7e1005b2f8c016c059005b1934016cbe3005b0164016c645005b0bc4016c31f005b0c0c016c74b005b19ec016c679005b18ec016c02d0173129405cc09f0173128405cc0fd01730da45f5405997c60166642805985e201661818059863e01660168059894a016604f805997c201660ae805986b201661b48bea805b2f8c016c0b9005b2f84016c64d005b2f8c016c671005b35f4016cd93005b0af4016c0b9005b2f84016c645005b36f4016c379005b0b94016c101005b0034016c727005b18ec016c303005b1d2c016c31f005b0bc4016c609005b3e34016ca8b005b399c016c827005b3b4c016c837005b)) (q (ReplayFast.packedGroup 6 0x5de2488177825605de0bb818d846206361f6818d85fa0636170818d841e0636230818d84b20636382818d82de06360b9831482ef07440bbc02902ef165c0bbcda302ef215408d412ba05e04ae818812b93ae04ae4e88c0281f71f9c07dd07d01f741ec07dc59901f72b3407dcaaf01f7055407dc44d01f70cd407dcc0301f71b6407d411b809e046e0a9811b8b3e046e0d3811b82ee138a07dc115099d030629a80c1a166030685180c18e9603061b880c185f2030613b80c18a36030605780c1823603065fb80c1894a030654580c1848603066de80c197c603064be80c1a10a030662480c19cce030641a80c19076030641e80c19052030675d80c19e6603065f380c19c6e030676980c18026030610e80c18dda030672180c18e02030620880c18df6030676580c18892030617780c188a6030609580c186a2030652480c194aa030652f80c18a1e03065f980c19f1a030672e80c1881e030637f80c186d6030676380c188ca030621f80c18dee030624e80c1831a03065f580c19df603062b480c1841e030622c80c18a42030623180c186f2030637c80c185ca030671380c19c7e030672c80c1881a030638380c19d86030621d80c188aa030623080c18e0a030617380c1856203060f980c183fe030601e80c1818203ee24880fba0fa03ee83d80fb8a8603ee2a480fb891a03ee17b8392807b2fac01ec20f007b312401ed02f007b00f407dc54b04c5030637680c19c86030672e80c1881e030637f80c19d8e030621f80c19df6030622c80c188c6030637c80c19b7a03065f580c18ad2030629080c186f2030617280c19c4e030671f80c19cb2030620680c18e0e030676180c18876030622a80c188c2030638280c19f02030638080c18822030637d80c19d96030622480c186d6030623280c18dee03067c280c19f32030600980c185de030622980c1893a030681f80c197ee030613980c18852030615a80c1850a030620380c187da030611880c1818203ee49080fb935603ee26580fb8ce603ee6c980fb9afa1612060c70501833e04060cf9501833e14060cf9901833ec4060c00101831004060cf9101833dec060cf7301833dd4060c2dd01830b5c060c56901832fd4060c37b01830c54060c3af01833e84060c30f0183030407dc31901f70ddc07d42e797d60b9e10782e797ce0b9e81f82e7a10a0b9e62482e785420b9e08582e785ce0bc631e82f184c60bc62d282f182aa0bc62a582f1a05e1ca20c6cbe7031b1d2c0c6cb7d031b0d240c6c52f031b17240c6c2f10f8104ae769812b9c6e04ae5f3812b9e6604ae75d812b815e04ae5fb812b8e9604ae545812b848604ae6de812ba07e04ae842812b989204ae27a812b847a04ae570812b95b204ae19e812b833604ae2bf812b924e04ae0d4812b97d604ae107812b84b204ae095818d8c960636287818d800e0eda095cf8d02573ccc095cebb0257399c095c21d02571bb4095ce4302571c04095c41102571bec095cecb02571124095cefb02571174095c46502571bdc095cbeb025715a4095c52102570de4095c2e50257389c095ce3f0257397c095c40f02571bfc095cec7025710fc095c4590257118c095c6f902573e14095cf990257004c095c2ef0257114c095c49d025702bc095cc490257083c095cd93025705a4095cbf3025740fc095d08502573964095c40d02571c1c095cec3025710ec095c45502571184095c70502570b9c095c2b1025707fc095c18f02570614095c18d025700f4095c3e50257025c095c0a1025704ac17dc2df05f7124417dc0a505f741ec17dc07105f7150c13a42e782e60b9e0b782e797d60b9e10782e7a07e0b9e84282e798920b9e08782e782260b9e01e82e7862a0b9e24882e7a0f60b9e24782e78a860b9e0638392807b40bc01ed031007b151401ec3e3007906a65fa81a997ce06a65f981a98cde06a62bf81a9848606a66de81a99cce06a62be81a983520b9e5be82e7970a0b9e16a82e78b920b9e4f682e7968e0b9e42c82e786920b9e42e82e7a0620b9e2ef82e79b460b9e00382e789b60b9e77c82e78f7a0b9e29082e785760b9e2d582e78b3a0b9e1bc82e781be0b9e1b782e785ca0b9e1db82e785ce0bee12c82fb84620bee10882fb8b321d3a17ccbe305f302bc17cc11b05f32fdc17cc97d05f314d417cca8b05f3312417cc4a505f31d2c17cc54d05f3151c17cc42d05f320f417ccbe705f30d8c17cc35105f3297c17ccbf305f32a2c17cc5c505f32fac17ccbf705f320d417cc83b05f3083c17cc16b05f30e4c17cc25705f3096417cc0c905f30e0c17cc2b105f3061417cc18d05f30f9417cc0a105f318bc17cc07f05f3021417cc2f905f70bec1d3c57f074f2fd41d3cadd074f26ac1d3cb9b17050e0e107838397ee0e0e4be838382160e0e06e838381b20e0e06d838386c20e0e07185a486c713d41b1cba515c1046e5ff811b97c6046e646811a86830eec352432b87362e0a0f2cefb03cb2fac0f2c56903cb14840f2c37903cb0b940f2c10103cb390c0f2c70103cb10440f2c6fb03cb3b2c0f2c44903cb11740f2c46503cb1bdc0f2ce2703cb38fc0f2ce5f03cb103c0f2c6ff03cb3b1c0f2c43f03cb11640f2c46303cb1be40f2cf8503cb3e640f2c01303cb11440f2c45303cb119c0f2c58503cb04ac0f2c1e5037b35ec0decd7d037b) (ReplayFast.packedGroup 6 0x1d2c018c4a500632a2c018c5c1006320ec018c2b100632fdc018c11700633234018c82900630034018c10d00632fcc018c9270063297c018c0310237176c08dc335023713d408dc4cf0237051408dc33d023719441ad4115813604560a983e4821b14d4086c0af021b0304086c7e7021b1d2c086c4a5021b2f8c086ca8b021b1704086c83b021b0ac4086cc8d021b042c086cf33021b0274086cefb021b20a4086ced3021b20d4086cebb021b399c086c83d021b38dc086c21d021b2fdc086c243021b36f4086cbeb021b15a4086c521021b0de4086c2e5021b389c086ce3f021b3964086c40d021b1c1c086cec3021b10ec086c455021b1184086c705021b1bb4086ce43021b1c04086c411021b1bec086cecb021b004c086c449021b0bbc086c453021b1174086c465021b1bdc086ce5f021b103c086c6ff021b3b1c086c43f021b1164086c463021b1be4086cf85021b119c086c20f021b364c086c117021b42cc086d0a3021b0dc4086c10d022b0b9c08ac51b022b09dc08ac547022b05ac08ac3830725043629a810d8e960436252810d97ee0436121810d9b7a043681f810d97c60436414810d9da6043641e810d9c6e043641d810d9e66043641a810d9d760436646810da1660436851810d9cce04361b8810d97fe04362e1810d88d204360af810d8dd204367c681e4813b2f8c04ec83b013b3ccc04ec835013b3aec04ece67013b087404ec6ed013b20f404ece37013b390c04ec701013b104404ec6fb013b3b2c04ec013013b20a404eced3013b112404ec2ef013b114c04ec535013b1d2c04ec0af013b129404ec0c1013b2a2c04ec7e7013b170404ec2b1013b2fdc04ec243013b36f404ed03f013b364c04ec117013b323404ed0b3013b428c04ec371013b003404ec57d013b171404ec233013b2df404ec34f013b2e1404ece5d013b09dc04ec9a7013b043404ecbf5013b2d1c04ec40f013b146c04ec1bd013b0b9404ec6ff013b0dac04ed085013b1d1c04ece27013b3b1c04ec465013b1f6c04ec7e5013b103404ece3f013b10fc04ec6f7013b1c1c04ecec3013b10ec04ec2e9013b118c04ec6f9013b3e1404ec467013b045404ec461013b1c1404ecf81013b3e6c04ec09d02372b2408dcad50237292408dca550237297c08dd07d02370cd408dc3490237072c08dcbf30237124408dc66f02371c8408dc23902370c3408dc7bf023704ac08dc50d023709cc08dc30302370d6c08dc1eb02371ff408dc11b0b2d02765f1809d90760276799809d906a027675d809d9cce027610e809d8dda027641e809d9c6e0276721809d8e020276208809d8df60276765809d80260276414809d9da60276224809d85de0276229809d8afa027672e809d881e02761b5809d88ca027637b809d8dfe0276763809d887e027629a809d8e960276057809d894a0276060809d951602763f3809d8b820276158809d97ee0276121809d9b7a02766c9809d970a0276119809d96fa02764d3809d837a02763a3809d881a0276383809d9d86027621d809d85d20276231809d8df202767c2809d88ce0276086809d85ca0276713809d9c7e027608a809d88c20276382809d9f0202767cd809d800202762e2809da10a0276859809da14602761b8809d84ee027628d809d968e02761a7809da07e0276646809d89ea027604e812d832604b60c0812d833604b60ce812d86fa04b6571812d823e04b67ba812d892204b64f6812d9f1a04b67bd812da062190a04ecebb013b399c04ec21d013b1bb404ece37013b390c04ec701013b104404ec6fb013b3b2c04ec013013b3b4c04ec449013b0bbc04ec453013b15f404ece5d013b103c04ec36b013b119404ec6f7013b1bfc04ecec7013b10fc04ecd93013b2f8c04ec1bd013b1d1c04ec40d013b1c1c04ecec3013b10ec04ec2e9013b118c04ec6f9013b3e1404ec467013b2ffc04ec7e5013b1f6c04ed085013b40fc04ecbf7013b045c04ec7e7013b1d2c04ec00d013b0274096c007025b05dc096cbf3025b249c096c11f025b107c096c335025b2f84096c145025b04b40c6c09b031b09b40c6c61903ad05de003817797ea05de3378177812a05de2ef8177847205de20f8177861a05de09581779f1a03ea08ace67022b0b1c08ac2e1022b15a438940fb9f0a03ee7cc80fb800203ee2cc80fb892203ee7c080fb8e5203ee7ca80fb838e03ee7d880fb85b6196a04ec33d013b02bc04ecbff013b1f6c04ecbf7013b044c04ec10f013b045c04ecebb013b1f9c04ec74b013b003404ec1cb013b078c04ec0fb013b2fcc04ec927013b047c04ec335013b051404ec12d013b09b404ecb13013b2c5404ec485013b124c04ecab9013b153c04ec48b013b121c04ec42b013b279404ec42f013b045404ec4cf013b027436c40fb83c603ee1a480fb9cce03ee10e80fb8dda03ee71b80fb9c8603ee38080fb882203ee37d80fb9d9603ee00980fb9da603ee22480fb85de03ee22980fb8afa03ee72e80fb881e03ee1b580fb88ca03ee37b80fb8dfe03ee76380fb887e03ee6c980fb97c603ee0de80fb8e8e03ee20680fb8e0e03ee76180fb887603ee17480fb88c603ee37c80fb9f0a03ee23380fb8fca03ee3ed80fba10a03ee5fa80fba07e03ee5fb80fb8fce03ee3a580fb801a03ee33780fb8e4203ee13780fb847203ee3df80fb81f6))))) (q (q (q (ReplayFast.packedGroup 6 0x496225812588ba049623281258dee049624e812589a2049608f81259ca2049672781258c9604960dd81258b6a04960e3812587da049616d8125880a04967c18125881a04967cc81258e0e049600081259d860496222812588b2049623181258df2049613e8125841e049608a8125876e049618981259efe04960f4812584ba049638281259f2a0496042812588c204967d8812583b6049622a812586ae049620a81258de60496142812588da049617181259f5604961388125861e009a08fcebb023f040408fce37023f390c08fc701023f104408fc6fb023f3b2c08fc2cb023f38fc08fce5f023f103c08fc6ff023f3b1c08fc44b023f117408fc465023f1bdc08fc013023f117c08fc453023f3e3408fcbf3023f1b8408fc125023f087c08fc2d7023f173c08fc30f023f071c08fc1c3023f025c0f6411b95ba046e08d8bf6808f3bec023cebb008f090c023cdbd008f2fac023c569008f1484023c379008f0b94023c101008f38dc023ce43008f1c04023c411008f1bec023cecb008f3974023c40f008f1bfc023cec7008f112c023c45d008f1194023c6f7008f004c023c45f008f114c023cf8d008f2fcc023cbfd008f0874023c27d008f083c023ce27008f38fc023c4a1008f364c023c029008f08c4023c09d008f0494023c12d008f0b5c023cfb9008f011c08fc9ab0655022e75d808b8e96022e5f1808b815e022e018808b97fa022e2c0808b97ee022e2bd808b97fe022e033808b904a022e799808b9516022e252808b8486022e6de808b86d2022e5f5808b8ad2022e290808b86f2022e172808b9df6022e1fa808b8d12022e2e1808b86e2022e852808ba166022e374808ba07e022e733808b89ce022e24f808b865a022e095808b8276022e5f9808b9f1a022e08f808b848e022e5f0808b8e42022e2b0808b8e4e022e2e8808b811604fe0e5813f833204fe7ba813f824a04fe118813f9b2600a2045c08b17fd047e5fb811f95ba047e2b0811f8cde047a09dc12b02771d2c09dc0af027700c409dcbfd027715ec09dcbff0277129409dc36902772a2c09dcbeb0277062c09dc721027704545f0412b815e04ae018812b97fa04ae2bd812b97fe04ae252812b86d204ae5f5812b893e04ae196812b9d7604ae3a5812b97c604ae2c0812b97ee04ae033812b904a04ae799812b951604ae121812b9b7a04ae2b4812b8a4204ae1bc812b85ca04ae77d812b87ea04ae2e1812b86e204ae852812ba16604ae374812ba07e04ae733812b825604ee0c9813b832204ee0c5813b8ba204ee2f4813b9f1a04ee0cc813b9eea04ee38a8124825702bc095c4a502572a2c095412d97d604b6107812d9f1a04b65f9812d9d7604b677d812d813a04b610f812d824a04b630c812d861e04b616b832082571d2c095c2a70589047e5fa811f9356046e5c1810d8a2e04365cb810d991613b204ecf8d013b2fcc04ecefb013b2fac04ec6e1013b049404ec1c7013b0b5c1a0408b859a022e59f83d080cf00c4033cbfd00cf022c033c4d100cf1294033c0af00cf1604033cbf700cf1d2c033c09d00cf0d3c033cbf500cf2a2c033c2a700cf15ec033cbff00cf0da4033cbeb00cf1704033c20f00cf127c033c16b00cf098c033c32900cf0edc033c18b00cf019c09f408b894a022e057808b8062022e5fe808b8b02022e5fb808b8e96022e04e808b869e022e5fa808b9516022e5be808b8b92022e153808b8af6022e5ff808b86d2022e5f5808b8b82022e003808b8e6a022e0d6808b81160436316810d841e04365f9810d82d60436071810d837603061db80c18c26071a04ec0af013b00c404ecbfd013b15ec04ecbff013b129404ec369013b160404eca8b013b1d2c04ecbeb013b170404ec115013b083c04ec4d1013b127c04ecbe1013b098c04ec3b700cf2fac033c74b00cf0a9c033c06705a900c601884e8807b0364352403197c600c6018803d907a2f9a018c0c100631f9c018cbe3006320f4018c0af006300f4018c00700631294018c83500630274018cbeb00630454018cbe100631d2c018c53500632a2c018c739006316b4018cbf300630254018c20f00633234018c82900631704018c031021b2954086c64b021b13d4086c13b038d00f6086803d832600f65f1803d907600f6799803d906a00f675d803d9cce00f610e803d8dda00f641e803d9c6e00f6721803d8e0200f6208803d8df600f6765803d802600f6414803d9da600f6224803d85de00f6229803d813a00f677d803d88ba00f6232803d8dee00f629a803d8e9600f6057803d894a00f6060803d951600f63f3803d8b8200f6158803d97ee00f6121803d9b7a00f65f5803d8ad200f6290803d86f200f6172803d9c4e00f671f803d9cbe00f6207803d8dfe00f6763803d887e00f622c803d88c600f637c803d9f0a00f6233803d841e00f681f803d822600f6087803d991a00f6859803da14600f61b8803d821600f610b803d949200f61be803d97ea00f67dc803d97fe00f613b803d89ea00f601e811b8a36046e19e811b8336046e0ce811ba10a046e248811b84b2046e08f811b9eea046e0b7811b82e6046e7c6811b9efe046e2f6811b9f32046e7ca811b8a22046e7d7873e821b143c018c0af00632f8c018c83500630274018cbeb00630454018cbe10063083c018c0c100631f9c018c5350063) (q (ReplayFast.packedGroup 6 0x2562c08095a16602563748095a07e0256545809597c602567338095812a02763ca809d87860276728809d894a0276121809d86d202765be809d970a02761a7809d9b7a02765f5809d9df602764d3809d967e02765fa809d9f7202762b4809d837a0276290809d86f20276172809d813a02de05b80cb8942032e6c980cb8052032e11880cb893e047a05bc9270be102765f5809d822a2f8204acd93012b2f8c04ac74b012b399c04ac0af012b00c404acbfd012b160404aca8b012b40fc04ac371012b429404ac57b012b42cc04ac6e9012b2fdc04acbff012b170c04ac007012b1f9c04ac7e1012b1f8c04ac4a5012b0da404ac243012b36f404ac4a1012b127c04ac0cb012b040c04ac3f5012b2fcc04ac4e5012b139c04ac4d1012b2fac04acf33012b003404ac5c1012b045404ac20f012b025404ec09d016f0ac405bce51016f393c05bc64b016f043c05bc113016f1e5c05bc1bf016f06e405bc1c7016f0edc05bc2a7016f0d3c05bc17b016f097405bc275016f2fd405bc0b702330c0408cc33b0e15027675d809d97d602762b4809d8a4202761bc809d85ca02765f9809d80520276118809d8b820276107809d812a0272081cbf302072fac081c56902071484081c37902070b94081cebb02073ccc081c5c10207083c081c09502070304081cd930207192c081c6a502070274081c0c9020708c4081c6350051032e01880cb97fa032e27280cb815e032e2bd80cb97fe032e25280cb86d2032e5f580cb8b02032e5fb80cb8e96032e54580cb88d2032e12180cb800e032e3f180cb8fc2032e3f380cb97c6032e00680cb92f6032e06581038206046652b8119883e046626d811997c204664558119914a04660a98119813604661ea811997ea04660cf81198476046602881198766046608b84ce820702bc081c03102072ff4081cbf702071604081c74b02071294081c34f02073ee4081cbf5020702bc081c03102072ff4081c00702071f8c081cf33020715ec081cbff02071294081c36902073bec081cebb0207004c081ce6702071f84081ce3702071604081ca8b02071d2c081cbf70207090c081cdbd02072fac081c56902071484081c37902070b94081c1010207390c081c70102071044081c6fb02073b2c081c45f0207114c081c49f02070cb4081ce5d0207103c081c6ff02073b1c081c44b02071174081c46502071bdc081c0cb020705b4081ce27020738fc081cbe302070fd4081c97b02071394081c4d102071f9c081c5c302070dc4081d0a5020742cc081c6e9020740fc081c00d0207364c081c029020708c4081c21f0207173c081c5c102070454081c20f02070edc081c2b102072f84081c25d020715ac081c117020719a426740cb97c6032e05780cb8062032e5fe80cb97ee032e4bd80cb8942032e26880cb8af6032e5ff80cb894a032e1b480cb97d6032e00380cb8fc6032e3f380cb8b02032e54580cb8e96032e00680cb8b82032e08a80cb841e032e15880cb84ae032e5f080cb822e032e07680cb8bb60462045cbf7011725ec045c6f10d51019e1868102800f2f8c003c067000f208c003c067000f2f8c003c827000f1d2c003c0af000f00c4003cbfd000f2a2c003cbf7000f022c003c1ad000f2fcc003c125000f2484003cbf5000f19bc003cfb9000f246c003c92d000f3e34003c0070197061c065cebb0197004c065cbe301971604065c57b01972ffc065c06701972094065cf3301971294065c243019736f4065c36901972fac065c56901971484065c37901970b94065c10101973bec065c46901970fd4065c6890197170c065c37101974294065d0b301971ba4065d03f0197399c065ce370197390c065c70101971044065c6fb01973b2c065c45f0197114c065c04701973944065ce4f0197192c065c779019706ec065c789019716d4065c1c70197389c065c2db019738fc065c4990197397c065c40f01971bfc065cec70197112c065c45d01971194065c6f701973e0c065cf9901970004065c4d10197139c065c2470197364c065c029019708c4065c3ed01971014065c40d01971c1c065cec301971114065c4590197118c065c6f9019709f4065c20f01970edc065c31301973dfc065c25d01971c14065cf95019719a4065c46101973ec4065c1db01971154065c35701971054065c6f301970a14065c46d01970b8c065cfab01970dbc065c27101973e8c065c58d01971654065c26b0197300c065c51d01971bac065c88901970774065c6ab0197032c3514125894a04960578125806204965fe81258af604965ff812597ee04962c08125951604965f181258e96049608d8125935604965fa8125815e0496018812597fa04965fb81258b0204963a5812597c6049654581258af604965ff8125894a049608d8125935604967dc812580ce049641281259e6604961b481259df6049675d8125802604967338125848604966de812597d604962b481258a4204961bc812585ca04960808125811604960c48125883a049671b81259c86049638081258822049637d81259d96049622f812588a6049656e8125955a04960d681259f1a04965f98125800e04961fa81258d1204962e1812586e204968528125a16604963748125a07e049625081259b26049601481258462049616581259c7e049672f8125881e049637f81259d8e) (ReplayFast.packedGroup 6 0x26ac031c3fb00c704345c3401197ee00463a580118fce004622080119f1a00465f980118b86004681f801197c6004641380119da6004641e801197fa00466de8011894a004675d801180260046003801197ea00467dc801180f6004609f801182de00462b48011836600461078011875e00461ac80118a42004600a801180c6004625f80118a76004616b801186f200461bb801184ae004600880b385ca02ce11880b3816605de2f68177820205de16581778cca05de72181779cbe05de3238177855605de37f81778df605de76681779d8e05de2248177887e05de177817786d605de229817788ca05de24c81778dee05de28881779f0605de7cc81779f5e05de237817786ae05de379817788da05de7d581779f2a05de7bf81778df205de231817788b205de2e28efa82df12940b7c74b02df17145f5413f83aa001a09dc12d02772a2c09dc13b027f2fb409fc4a5027f1d2c09fc5c5027f170409fcbeb027f0ac409fc359027f083c09fc0d9027f0a9c1d4413b825a04ee545813b800e04ee5f6813b894a04ee3a5813b839a04ee2e2813b8b8204ee5f5813b841e04ee153816a825b0494096cbed025b1604096cbfd025b20f45f141258e9604965f68125824a04b62c0812d97ee04b6545812d894a04b6096813b93562df2096cbed025b0494096cbf50257001c095cbe7025707d4095c58102572a2c095c14b02571294095c74b025710c4095c4e50257127c095c73102571acc095c61b025717141aa411f800e047e5f6811f97ce047e0fa811f8296047a092c535024b1d2c092c4a5024b001c092cbed024b2f9c092c1f5024b2a2c092c1250257045c095c5c10561047e08f863c824b2f8c092c535024b001c092cbed024b2f9c092c1f5024b2a2c092cbfd024b3234092c14b024b1294092c74b024b2fdc092c119024b2fcc092c63d024b058408fc175023f05cc08fc16f023f001c08fcbed023f07d408fc14b023f129408fc74b023f2fd408fc07b023f11dc08fc1df023f171408fc5c1023f2fac08fc437023f0d8408fc1af023f0ccc08fc10f023f044c08fc0e9023f029408fcc01023f0cec1d04111822a1ae2057c74b015f1294057cbed015f2fdc057cbfd015f001c057cbe7015f07d4057c14b015f0034057cc95015f0464057cbf3015f1ae4057c115015f2484057c345015f0e04057c9c9015f270c057c9a5015f0714057c0af02230d44088c23502231b64088c04f0223133c088c111023f1eb426940af815e13d208ccbf702332ff408cc9270233297c08cc11902f1046e5fb811b97fa046e3a5811b924e046e52f811b84be046619a8119974213d208acbf5022b01ec08ac0e30c35040e1468706819702c412a40c788de1bba05bc4650ded02be5d08ae2812b180c5f14031924e11ea003c00700632f9c018cbe30063209c018c0af006300c404acbfd012b15ec04acbff012b129404ac369012b2fac04ac007012b2f9c04ac20f012b025405bc727016f0f2c2d84095815e0256018809597fa02562bd809597fe0256252809586d202565f58095841e025654580958b0202563a580958b8202565f18095800e02562688095893e025204ecbf7013b248404ec9ab0235025612c809597d602565f380958fc202563a580958f8a02561538095970a02560b58095967e02560e080958efe02562f4809582fe025663e84cc800f0254003cbe3000f364c003c823000f02bc003c031000f2ff4003c007013b1f8c04ecf33013b15ec04ecbff013b027405bc369016f3bec05bce67016f1f8405bce37016f160405bca8b016f1d2c05bcbf7016f090c05bcdbd016f2fac05bc569016f148405bc379016f0b9405bc101016f390c05bc701016f104405bc6fb016f104c05bcbe3016f025405bc3c3016f2df405bc9a7016f06f405bc029016f08c405bc2cb016f38fc05bce5f016f103c05bc6ff016f3b3405bc45f016f114c05bc34f016f3ee405bcbf5016f2e1405bcb3f016f172405bc2a7016f1f9c05bc371016f429405bd0b3016f1ba405bced3016f087405bc5c1016f083c05bc449016f0fb405bc2b1016f0e4c05bc16b016f117405bc405016f045c05bc10f016f044c05bc0db016f031c05bc465016f103405bc6f7016f1c1c05bcec9016f10fc05bc459016f118c05bc6f9016f3e1405bc467016f02dc065cbf30197113c065c0e30197127c065c22d098102de76980b79c6e02de5fb80b78b8602de81f80b792f602de49380b7866a02de5cb80b795c602de1a880b7949602de52b80b78a1e02de0e580b7880e02de0f180b7850a02de76280b7887602de22a80b788c202de38280b78a4e02de7d180b79f4202de2e780b7861202de06080b7875602de0aa81a480033bec000cbeb00030fa4000c2e500030404000ce4300031c04000c41100031bec000c41300031144000c45300033e34000ce27000338fc000ce5f0003103c000c6ff00033b34000c44900031174000c46500031bdc000c49d00033b1c000c43f00031164000c46300031be4000cf8500033e64000c001016f15a405bc029016f2fcc05bcbf7016f170c05bd03f016f08c405bc585016f0fb405bce51016f0b4c727409d812a2042033c06717c102560578095806202565fe8095800e02563f180959e6602563f0809597ee02562bd809597fe02562e180958e9602561b88095a14a))) (q (q (ReplayFast.packedGroup 6 0x174006c0af001b31bc006c573001b2fdc006c0b3001b0044006c74b001b0064006c139001b0ed4006c01b001b07dc006c1ef001b084c006c4a1001b0f84006c4e5001b42cc006c371001b09dc006c83b001b4294006c51b001b4214006c211001b1664006c491001b3cc4006c825001b3b4c006cebb001b004c006c451001b114c006c4a5001b0c5c006cbf5001b01ec006d03f001b38dc006c21d001b1bb4006ce43001b1c04006c00d00bf15f402fca8b00bf1abc02fc0d300bf090c02fce5d00bf03d402fc2a700bf08cc02fc84d00bf172402fc9a700bf36f402fc2ab00bf368c02fc0f700bf1ccc02fc6fb00bf148402fc03300bf3b2c02fc37900bf112402fc2e500bf117402fce2700bf119402fce3f00bf1bdc02fce5900bf0a9402fc6ff00bf3b1c02fc43f00bf116402fc46300bf1be402fcf8500bf119c02fc05f01df05cc077c31501df1c14077c46101df1154077c43b01df3b0c077c70701df0a34077c40701df0fb4077c23101df364c014405f876a017e37e805f97ce017e1b3805f8e92017e129805f8106017e028805f899e017e26f805f93f619fa00dc00700372f9c00dc4e50037004400dc4a500370c5c00dcbf5003701ec00dc14b00371d2c00dca8b0037067c00dc4c100371cc400dc1a500372df400dc0f500370a9c00dc1df0037128c00dc5c90037006c02fc04300bf03fc02fc1b500bf03dc02fc4df00bf0c8c02fc03300bf017c1d540b3802202ce02e80b3815e02ce63780b3800e02ce5f380b38aaa02ce2a380b3816603be41280e881670064059c01101671d2c059c0b300d103a65f580e9835603a610780e982d603a612c80e9893e03a60d8852c815f02bc059c7e3002102be00880af80ba02be5f380af97fe02be00c80af8e9602be03480af97d602be10780af893e02be3a580af802202be00c80af80d202be5f580af800e02be25280af827202be1da80af825202be19980af951602be153816a8153095c054c291027101a6439813880bb004402ec83b17f900665fb801997c6006625280198022006602e80199516006600c80698af601a65ff80698e3201a65fa8069906e04aa00cc01900210176008805d8b0201765f1801990762ff2008cbe300231294008cbed00230064008c5810023004402ec74b00bb1b1c5fb401997fa006641e8019802200665f68019894a00663a58019803201765ff805d8aee01765fb805d951601764d78b7c8033006402ecbed00bb2f9c02ec74b00bb001c02ec1f500bb0ac402eca8b00bb129402ec05d00d312cc5c2405d803201765f6805d97ce01763a5805d800e01760fa805d951601760a5805d97fa0176008805d894a01765fb805d8de201764be805d8ade017610b805d823201765f9805d820e017611d805d81360176078805d8a620176253805d97c201760ef805d8c0e017617a805d815e0fc200ccbfd0033004400cc117003303ac00cc0ef003315b400ccbf70033006402ec6bd00bb001c02ecbed00bb2f9c02ecbfd00bb051c02ec1f500bb052c02ec4a500bb1d2c02ecbf500bb046402ecbf300bb18f402ec11f00bb11dc02ec17500bb129c02ec115038d00665f6801997ce0066003801983ea00660a580198022006625280198e96006654680198f6600663638019894e006608d801997e60066547811080232fb4008c01100332ffc00cc57b0033001c00ccbe3003302cc00ccbe7003307d400cc0070033129400ccbed0033004400ccbff003315ec00ccbf700332f8c00cc0b300332f9c00cc14b00332ff400cc97d00331d2c00cc5770033312400cc00d00330ac400cc1170033043c00cc1130033042c00ccbf500332a2c00cc8290033017400cc09b0033028400cc0e900332f8400cc01900d313d4034c0a900d301a4086c4cf021b0144086c221021b176c086c365021b2fcc086c477021b05a4086c1150a7102a625280a98e962df200ccbf5003301ec00ccbe70033052c00cca5f0033049400ccbf300330adc00cc47d00330e8400cc3990033077c00cc33b003300641f3406997c601a65fb8069934e01a60588069867a01a612b822680bb15ec02ecbfd00bb2f8c02ec82900bb001c02ec57700bb129402ecbf700bb02cc02ecbe700bb2a2c02ecbf500bb01ec02ec14b00bb25f402ec74b00bb051c02ecb7d00bb172402ec0f700bb0174034c12500d313d4034c0a900d30144034c36500d3067c034c14d00d311dc034c17500d30edc034c069021b0454086c24d021b115c086c209096102a619e80a9800e02a62bd80a997fa02a62e480a9824a02a65fa80a997ce02a65fb80a997c602a64be80a98aee02a662480a9801a02a626780a9829e02a608680a986b602a632e80a986da02a6054812d8ab204b60a6812d822a04b6164812d898e2fca092cbf5024b2f9c092c351024b297c092c1a5024b2fcc092c477024b04541db410d8b9204365fa810d97ce043619e810d829e04361ad810d8cba04361b6810d815204362ac810d829a043608a8268816720f45fe406397d6018e10780638b0e0d62008c12d002342cc008c12500233ccc008cbed00231294008c00700231d2c008c37100232f8c008c83d00232ff4008d0a5002315ec008c6e900232fdc008ca8b002304ec008c7e7002307d4008c1fb002307c4008c29900230a84008ce3500230044031c92100c7) (ReplayFast.packedGroup 6 0x1be2ae806f885e01be5c3806f83d201be2e4806f85b201be168806f80de03da06dcbed01b709f45f540c1893e0302068c44f01a32fac068c20f01a30034068c11b01a305dc068c3bb01a3070c068c51901a3060c06040af97d602be34c80af85aa02be0b580af837602be0e080c0814f2fac053cbed014f09f4053c00d014f0384053c20f014f0f94053c49f014f12840c44091896e02462ad827480c70034031c12b023101565f5805584fa060201dc5cb07ed00665f18019803200ee5f3803b97d600ee006803b906e038200ccbe30033006401dc42317f900665f3801997c6006641b8019951600665f580198326006601d801997da006613e8019801a00662fe8019822e006604f801997ce00665f18019813600665f080198bb2006632f8019841e006606c80198d4a00661c9801984f2006624f8019894a00661cd8019a07e006607580199b7a00667998019812e006605080198fce00668598019970e00664cd8019935600664d38019837a006600c80558666015622080558ace015625e805597e6015605880558886015635684ce80333bec00cced300333aec00cce3500332fac00cc5690033148400cc5a1003305bc00ccbe7003317ac00cce27003338fc00cce5f003304a400ccecb0033112400cc45d003302dc00cc0130033114400cc4530033364c00cc02900331cf400cc4050033049400ccec7003310fc00cc45900331b8c00ccf850033119c00cd0a5003309f400ccbe300332f8400cc5d90033083c00cc00d00330c4400cce6700331c9c00cc71700333b0c00cc43b0033115400cc70d0033006402ac26300ab095c02ac17f00ab02c402ac105099900667c280199f0200667cd80199f7200665fa80198972006625e8019897e0066040801997fe006624a8019838e00660e18019a05e006629b80198a3600660268019837600660f08019861e006613880199ca2006610580199f5e00660f5801880772f9c01dc03b00ab2f8c020c83d17f900ee5f3803b8076010641b8be280772a2c01dcbeb0077064c01dc20f0077128401dc23b0077029c01dcbed007709f401dc1870077015401dc041007700fc01dc00d007717f401dc11300772f9c01dcbe3007720f401dc4a50077036c01dcbf30077034401dc1c90077074c01dc0af0077018c01dc3d9007709e401dc091007700ec06ec39b01bb070c06ec0dd01cf2e1c073c18d01cf26ac073c44301cf0bac073cbf501cf0c1c0e340db8fce036e2208be681a3064c068cbeb01a32fb4068c27d01a3083c068c23b01a31284068c0a701a30104068c25701a300fc068c18701a30034068c5fd01a3045c068cbe701a32f8c068cc7d01a320f4068c4a501a30594068c7e701a30664068c39b01a32e1c068c5c901a326ac068c9a701a32fd4068c0b101a30414068c4cd01a3158c068c24901a3034406dc0e701b71a9406dc4db01b7036c313410597d604161a88105949a041652c8105831a0416356810587760416267810584f20416082868c83332fac0ccc20f03331f9c0ccc393033305ac0ccc1770333036c0ccc0dd03330d440ccc443033308f439d419397c6064e4138be6832303ec28d4001801a000618880019d7600065ff800180021ba201ecbeb007b083c01ec00d007b09f401ec03d056506365fe818d897e06361ed8394831306140c3c04104b106065f58181841e060602083e482f3054c0bcc3a502f3098411d404197d6010625f8041897a01061dd80418d4a0106020827882ef2fac0bbc00d02ef083c0bbc11b04e904ae1c5850a82531c040954015802a04a20bac701025104060808e4482df0404721414f8dda390a0a6c231059504fe12083ec827707e43824139840e1bda096c1fd0df104ae15586fa8253104437d4125854a1bfa08fc40f0dfd047616782e48127024c394411b8e5a2ff208cc71117f9044636a8bec821b17fc5f641078bb2177207ac04f0c8103c6546848081df1f9c10140e9822e0472059c7e7040102be1328bea80bf04e45f6405d8e960a9a006c00d17c5006e52a801b950a2b6200cc0c7029100464378138801b0044006c837001b0174006c0af001b31bc006c007001b2f9c006c011001b2094006c019001b1f8c006401997d600661078019851e006612c801981d2006624f80198a260eda006c011001b0174006c0af001b15cc006c019001b1294006c74b001b04e4006c00d0037213c357400d800e003602e800d815e00362b9800d80220036252800d97ee003618b800d97ea00363a5800d8032003609c800d876a0036859800d86e20036059800d84ee003641d800da14a003628d800d904a0036769800da07e0036842800d98de00365f3800d843a00360a5800d9c6e0036798800d9d76003677c800d801a006e11d801b84b2006e04b801b8142006e24f801b9b26006e0b4801b876e006e1f0801b8b32006e2e7801b8922006e009801b88a2006e229801b862e006e7dc801b8dda006e721801b8e02006e2be801b9516006e357801b81a6006e121801b9cba006e426801b934e006e6de801b8556006e6d1801b8e66006e3a3801b8df6006e014801b854a006e765801b8462006e37f801b8892006e1f6801b9d8e006e22e801b880e006e21f801b88ca006e146801b88b2006e37b871a801b0174006c49f001b089c006cef9001b001c006cbe7001b)) (q (ReplayFast.packedGroup 6 0x11e1318047867a011e1d8804794aa011e19680479cb2011e38b80479d86011e21d804788aa011e3868047808e01262d280498d4a01262898049870605aa023cbff008f0c4c374400397d6000e00c800397da000e545800397c6000e79980038ad2000e29080039df6000e8598003801a000e18880039d76000e00980038006011e7698047814e011e1078047843a011e16180478bfa011e070804784fa011e22880478142011e04b804781b2011e075804783ea011e22980479b26011e1c9804784f2011e35280479b7a011e81f80479cce011e1cd80478b42011e2528047893e011e0608047970e011e7138047876e011e0dd8047809a011e4cd80479356011e4d380478202011e29d804784c6011e728804784e2011e0de804797ea011e7dc804782ea011e0e1804789ae011e25c80478102011e72e8047827e011e7658047861e011e85280478dd2011e8178047823e011e72080478892011e76380479cb2011e22e8047887e011e38b8047816e011e22c87088007000c023cbeb008f0034023c7e701c1009e13f802797fe009e4bd802786be009e1e080278116009e023802797ea009e2e4802797c2009e04d817880072fac001c00d00070384001cf3300073bec001cebb0007004c001c01900072fb4001c1f50007399c001cbeb00072f8c001c827000738dc001c56900071484001c3f500070034001c0550007092c001cd93000700a4001c11d000705bc001c17500073b2c001c45f0007114c001d03f0007043c001c11700074214001c1ff000707cc001c02700072a2c001c689000720a4001d0a5000742cc001c31100071294001c49f00071284001c4a3000736f4001c15b000738fc001ce5f0007047c001cec70007112c001c45d000702dc001c06f00071c5c001cec300071114001c45900071b8c001cf850007018c001c467000725ec001c92700071814001c35f00070e7c001c1ad00070f04001c3d700072fd4001cfb900070cb4001c16d0007269c001c73d0007101c001c28500071054001c45500071c34001cf810007000c024cbff009309dc024c0fd00931d0c024c51b00931244024c527009309cc024c31500933e8c024c167009310a4024c1b70093068c024c28b0093072c024c0490b2d000e4bd8003822e000e4938003866a000e0d68003873e000e00680038622000e02380038316000e5d680038176000e337800383c6000e37480038006021e7c583c680c70064031cbeb00c72f8c031c00d00c70154031c24b00c71284031c02700c720a4031cbf300c7018c043cbff010f021c048c0970123089c048c0d901230e4c048c5150123070c048c4b701230dfc358408787ca2faa031c01900c72fac031cbe300c70034031c05500c7092c031cbf300c71284031c02700c720a4031c063010f0f94043c097010f089c043c0d9010f0244043c393010f1ac4043c5150c6501be72c806f880a01be325806f8b6a1cf2031cbeb00c70064031ca8b00c71294031cbe300c70034031c05500c7092c031cbf300c71284031c49f00c7045c031c02700c71a24031c82900c7321c031c82700c7083c031c81d00c72064031c11b00c705dc031c35900c70eec031c39b00c7027c031c6a500c70d0c031c3b700c7133c031c051034501565f6805584fa2faa013c22b004f2fac013c00d004f009c070404792f6011e49380478bb6011e19a8047810e0252013c00d004f036c013c24b004f0064013cbe3004f011c013c02717e5011e11280478942011e08b804782a6011e5f0804782aa011e0a1804797d6011e5458047801a011e4bd8047924e011e1cf80478bb6011e1e08047866a011e04a80479336011e4d38047810e011e31d80478806011e5ff8047869a011e0f380478856011e1dd80478a02011e3528047896a10ba013c225004f1284013c4a5004f3ccc013cefb004f3aec013c019004f052c013ce67004f2fac013cbe3004f209c013ce37004f15a4013c521004f2fb4013ca8b004f055c013cdbd004f1684013c16f004f05d4013cecb004f0614013ce1d004f389c013ce3f004f397c013c11f004f3b1c013c44b004f1174013c0b7004f004c013c45f004f114c013c3f5004f0034013c0db004f092c013cd93004f00a4013c73d004f1014013c717004f3b0c013c445004f1164013c6e3004f3e14013c467004f40fc013c117004f4214013c155004f050c013c153004f1a24013c829004f4294013d0b3004f0c44013cf8d004f011c013cbff004f09dc013c51b004f018c013c161004f01bc013c70d004f1154013c415004f0a14013c11b004f05dc013c055004f0b8c013c515004f0974013c02704e101be7c2806f9f3201be5f5806f81f601be16f806f8e8601be10c806f934e0caa023c4a1008f1294023cbed008f0034023c0db008f092c023d03f008f043c023c019008f0614023c1ff008f07cc023cbeb008f2a2c023c14b008f055c023ce67008f0554023c689008f2f8c023c829008f4294023c827008f0fd4023cf33008f42cc023c311008f170c023c09d008f2fd4023c06f008f1ba4023c04701bb394406ece4f01bb192c06ec81d01bb206406ec17701bb015406ec1bf01bb10bc06ec39b01bb05ec06ec55f07d501be112806f894201be252806f97d601be006806f812201be358806f86fe01be1dd806f84ea01be352806f8736) (ReplayFast.packedGroup 6 0xba4026c6e3009b3e14026c467009b00f4026c619009b050c026c169009b027c026c1a3009b014404a403da10a00f65fa803d801a00f6306803d873e00f65f9803d9f1a00f6337803d81f600f616a803d8e1a00f642e803c80932fb4024c00d00932a2c024c24b00931704252404797da011e0068047850e0aba001c003008f2ff4023cbe7008f20f45f1403b907a2ff2001c00300772f9c01dc83717c5000e54580028033148400cc2bd0033368c00ccda10033033431a400397c6000e5f68003801a000e2528003800600662e082ae80070064001c00300772f9c01dcc7d007500fe04f803f844e00fe35384ce807b3be422a403b97da00ee3f3803b888200ee5f9803b800200ee333803b935600ee5fa803b80f600ee4d3803b935e00ee2e4803b894200ee24f803b894a00ee006803b8b8200ee2e2803b83b200ee0ea803b866e00ee34c803b849600ee5ff803b807600f61c6803d822e00f625c803d813e00f604b803d844e00f629f803d84ae00f60e1803d816200f6044803d899e00f617586ac8033003400cc019007b179419b40198fce006679980199d76006600080198afa00667338019802a006676580198026006600180199da60066224801985de0066229801997ce00665f680199c6a00668598019801a006625280198cce006624f80198942006619b80198d3200662e080198b8a00661218019869e00662e48019934e006609e80198e6600665a38019849600665ff80199b7a00665fa80198a4200660898019897200663a180198b42006681f80199b260066197801982de0066014801980ae006672e8019829a006608f80199c7e006676380199cb2006621f80198e2e006617680199d86006605b80198876006617480198dc600667c2801988ce00660778019841a006614a8019807a00665f080198136006603a8019803200fa01ec5c5007b2ffc01ec7e7007b00b401ec5e9007b108401ecae1007b15fc01ec487007b2a9c01ec0f1017100ee5ff803b897200ee1c6803b828e00ee11d803b81ee00ee01e803b8076011e046804787e6046a01fcbff007f12e401fc311007f09dc01fc49f007f3b4c01fcebb007f0d6401fc03f008f0b1c023c03b008f1c34023d085008f1104023d0a5008f2fcc023cf8d032100f6257860c8033129400cc6670033128400cc22b0033089400cc6990033171400cc2430033172400cc72f17fd000e5f38003904e2f8a000c0010007000c00ccbfd003320ec5f140038032000e001803d951600f6000803d808e00f63f1803d97d600f6161803d97c200f6107803d8d1200f6024803d86b200f65f1803d893e00f641b803d991200f6260803d807a013602a804d8362013634c804d89fa0136148816a80932fac024c2c300932f84024c20f0093052c024c155009319f4024c049009b13f4026c291015d01260aa8049829601265f58049858601265f08049841e012613e80ae808f0004023c82517c5000e00080038006011e5fe804790762f8a001ca8b00070064001c0010007011c001cbeb00070b0c001cbe10007083c001c04900070134001cbe300073224001c3590007025c001c09f00071284001c49f00071294001c7e700070154001c00300c70364031c06300df25ec037c5db00df03b4037c4cf00df02c4037c06f00e7096c039c6a5076d01be644806f876a13f2031c00100c720ec031cc8900c70064031cbf300c70344031c3b509f9000e5f580038032000e0008003841e000e161800397c2000e24f800397c6000e02a80038d12000e41d80039912000e1ac8003812e000e04f80038942000e2528003801a000e031800397e6000e4bd8003924e000e2ed800380e6000e0768003899e000e0588003800601be0c6806f8ace1d02001c20f00070ed4001c00300df0c5c037cbf500df0ebc037c4bf0151018e00080639076018e64480638032018e0688063876a13f202ac0af00ab0ed402f404d893e01365f5804d841e01363f3804d951601360fa804d853602ba024c7e700932fac024ca8b009319f4024c049009b0ed4026c27d09f901260aa8049829601265f58049858601265f08049841e01263f380ae808f0004023c82517c5000e37a84fc80030034000cbeb00032f8c000c00300032ff4000c82900030384000c7e700030064000cbed00032a2c000c03100033e34000cbf3000317f4000c97d0003045c000c16100033ee4000cbf5000307d4000ce670003364c000c10f0003044c000c2c300032f84000c27d00030874000c20f000320f4000ce3700033b4c000d0a300033ccc000c56900031484000d0b300031294000c4ad000336f4000c5a10003389c000ce3f0003011c000c3610003027c000c0a10003025c000c0d900030e4c000c6a500030e6c000cb870003266c000c9a7000306f4000c00100931454024c1c30093079c024c53b00931314024c35b0093063c024c3b70093095c024c65d00930294024c085009301fc024c171099d011e77d804797fa011e41480479da6011e75d804783ea011e7338047843a011e41e80479c6e011e0a780479cbe011e08f80479d8e011e21f804788b2011e37180478026011e228804788a6011e0ba80479d96011e224804788ba011e05b8047893a011e5f5804784fa011e1078047a146011e8598047801a011e18880478286011e0aa8047830a)))) (q (q (ReplayFast.packedGroup 6 0x3a401fc127007f048c01fc1cf007f02fc01fc0b3007f01ec01fc0f7007f025c01fc227007f00fc026c259009b095c026c675009b05cc05e40498fce01265f18011800600465fe80118d1200460058011800200460138011801a0046008804980d2012602f804997fe01262db8049876a012608c804980ca012625280498cce012619b80498d32012638c804990920126149804980fa01265fa8049811a01264d780498b920126198804987a600f616a8be080770f7c18e40238fc61a22005cbe300171294005c243001736f4005cbfd00171284005c0010017199c005c9a7001704f4005c52100171684005d0b300174294005c00d00170c44005c0270017195c005c2770017146c005cbff00171d0c005c71900172fd4005c5c900171a64005c023001715f4005c2330017000c005cebb0017004c005c6fd001706f4005c03b00170a7c005cd93001740fc005c02900170534005c10100173974005c12900173b2c005c03d00173b4c005c21d001712e4005c38d00171124005c73d00170bbc005ce4100173964005d08500170494005c7e300173b1c005c689001710fc005c11900171ab4005c2ed001701b4005c00b00930234024c04d00932f84024c04900ab01ec02ac22100ab00fc07b4049866e0126733804985aa012642e80499df2012622c804982720122026c09b0749012625c80499da6012624f80498afa012675d804990ba012677c8049858e012641b8049825a012671b80499f0a0126203804988ce01261428049856a012609d80498126012635a804989820126112831a807b2094013403b801a0d4a011c00300472ff4011c27b0047009c011c2a300470a6c011c1ff00470004011c4a50047199c011c69900470c5c011c6570047090c011c5c900472fd4011c023007720945f1402397fe008e5fe80238942008e00680238232008e1c680238972008e0368023811a008e19780238ba6008e07c802380c2008e1138023804600ee035803b84b200ee1ee83aa804f2a2c013c00d004f000c013cbed004f009c01dc1f500770abc01dc4a50b81009e0008027807a009e8518027804e00ee5f6803b8ada00ee81f803b97c600ee001803b9e6600ee859803b801a00ee188803b9d7600ee252803b8b8a00ee1a7803b970a00ee5ff803b84ee00ee5fa803b968e00ee28d803b809200ee259803b808e00ee3f3803b80760136842804d806201365f9804d8cde013602c804d8842013627a804d95c2013619e804d833606a2024c82917c500f65f6803d804e00f6001803d801a00f601e80498222012659885c0807b000401ec233007b012401ecbed007b009c01ec56d007b2f8c01ec117007b000c01ec00d007b129401ec49f007b128401ec667007b135c01ec337007b1a6401ec71f007b171401ec9a7007b2d1c01ecbf5007b2ffc01ec5c1007b179401ec32f007b1f9c01ec031007b2fcc01ec66f007b016401ec02d007b2b8401ec397007b121c01ec42b007b1ce401ec3b7007b186401ec7bd007b136c01ec253007b027c01ec5a3099d009e5458027804e00f6006803d800200f6001803d97da00f6088803d850e00f65ff803d894a1712013ca8b004f2ff4013c00d004f009c01ec5e5066d009e7998027804e00f6769803d9d7600f6733803d800200f62be803d802a00f6765803d889200f6006803d800600f65f6803d97fa00f6026803d935e00f66de803d809200f66c9803d97c600f6119803d934e00f60de803d857a00f62d0803d843a00f6713803d820200f672e803d823e00f6763803d887e00f6176803d816e00f64d5803d852e00f63f3803d802600f6177803d88a600f6852803da07e00f6859803d862200f6252803d893e00f6250803d866e00f62e2803d827a00f65ff803d84ee00f6014803d8e8600f625c803d8a3600f639e803d9c8200f672c803d8e2e00f6761803d887600f6174803d8dc600f67c2803d88ce00f601e805182d21952026cbfd0ccd009e545802797c6009e0018027801a009e02680278222009e0138051825601464bd805197e6014612886b0804f0134013cbfd004f199c013c9ab004f2fd4013c99b004f26bc013c5c9004f2fb4013c00d004f000c013c111004f0a24013c4a1004f07d4013c14b004f0124013cbe3004f045c013c001004f0154013c351004f113c013c4d5004f1a24013cbf3004f0cd4013c02700a30144031cbe100c7026c031c3a500c71874031c0c500c71e6c27f405197c60146083805080ab000c02acbed00ab2f8c02ac04d00ab209c02ac00d00ab044402ac1f500ab052c02ac24f03490136252804d801a01365c2804d809a1792025c04b0341014604a8051899201460a08402809b2fb4026c049009b364c026cbe3009b0fd4026c2bd009b090c026cdbd009b1684026d0b3009b4294026c00d009b0c44026c001009b1714026c277009b146c026cbff009b2df4026c9a7009b0d3c026cb85009b3aec026c57d009b399c026c015009b3b2c026cbfd009b40fc026c117009b000c026cf33009b004c026c7e7009b09ec026c827009b38dc026c16f009b3974026c11f009b3b1c026c44b009b0bbc026c453009b0874026c4b9009b1d1c026c065009b1ab4026c717009b127c026c13d009b1d0c026cec3009b00a4026c445009b1cf4026c2ed009b101c026c0b7009b0a14026c415009b) (q (ReplayFast.packedGroup 6 0x2e5f0800b8456002e5f1800b8936002e005801592fa00565458015803600566c98015821e00560898015a10a00568518015894a005679980159d76005673380159da600560aa801582860056188801580460056143801584fa00561418015852e00565ff8015892a00560af801597e600567c680158afa005600a80199d9600662248019843a006671b8019829e006672e8019823e00667638019887e00661768019816e006677c801988b2006637180199f0a00667cc80198a6e00662e180198032009e81f802782c2009e055802797ea009e7dc8027935e009e4d380279b7a009e09e80278e66009e2d080278052009e08480279c4e009e39e80278922009e71f8027880e009e21c8027858e009e14280278812009e3868027856a009e10d80279f02009e21480279f2a009e7d88027818e009e0a480278b9e009e0b380278bda009e29c804a8047004c011c0090047052c011cbed00470034011c00100470594011cbe30047126c011c97d00472a2c011c22500471294011c2af00470ef4011c18500470964011c33d004713d4011ca4900472954297401b878a006e36687bc80170004005c00d0017045c005c6df00170f14005c7e700172a2c3de400997c6002641e8009804600265f1800992fa00260008009872200260068009802600265458009893600262538009894a00265f680098012002e3f3800b877a002e3f2800b8fb6002e023800b8512002e5ff800b82be002e10b800b85e6002e5f9800b8036002e31e800b847e002e11d800b813e002e04d800b97c2002e17a800b80ce002e259800b879e2e22004c02300132f8c004c97d00130004004c3910013004c004ca8b0013129c004c49b00131294004cbed001300c4004cbf300130024005c2170017002c013c01b004f009c016c2d5005b00b401cc039007b1e0c01ec349007b2fd401ec297007b016401ec5df007b1ae401ecad9007b1ef401ec4db007b11cc01ec57f0c45009e5f080278cde009e013803d8dca2fd201cc49b0073129401cc97d0073085c01cc03100732fcc01cc391007312a401cc4a700730b5401cc02d00731e0c01cc34900732fd401cc0590073177c01cc62d00732b6401cc4f500731ef401cc4db007315fc01cc33d00730f1401cc2bb0073168c01cc5a9007322e401cc2270073037c01cc4cf00730edc065401b97da006e006801b816a006e0fa801b8d72006e23a801b82160452005c0010017126c005c4a500172f8c005c97d0017085c005c03100172fcc005c391001712a4005c4a70017004c005cbed00170034005c2af001707d4005c00b00372f8400dc66f0037026c00dc2c300372fd400dc23b0037248400dc34500370ee400dc2150037006c140400b92fa002e10b800b8062002e5f9800b85aa002e016800b8f06002e1a4800b97ea002e02c800b8bbe002e316800b95b2002e27a800b8f7a002e26d800b8afe002e19e800b8576002e2d1800b8b52002e45c800b81be002e36884ce80132f8c004c97d00130004004c00d00132a2c004c03100132fcc004c4a70013126c004c4a50013004c004cbed00132ffc004c04700130a1c004c1f5001300e4004c16900130edc004c00b0013002401ec059007b2f8401ec66f007b026c01ecbf5007b08ec01ec3b9007b09142e54039807200f6524803d94aa00f61ae803d869200f6027803c8073002c01cc4f500730844392402d924200b6547802d877200b6016854080470004011c0130047045c011cbe300470034011c6df00471f9c011c24b0047126c011ca8b004700c4011cbf300470434011cbff004725f4011c4a50047085c011c83d004718dc011c02300730d4401cca550073000c01cc52f007331e401ccbe1004f026c013c04f004f08ec013c23f0345008e5ff8023863e008e56c802393fa2e22009c83b17c500464bc815e801713d4005c33d0017172c5704001804e0006000800b90762f8a001c7bd00071f04001c195069100065458001800600065fe8001804e00060118001804e00063f1800197fa000625080018002002e333800b934e002e09e800b894a002e121800b9b7a002e013800b8e32002e19b800ba166002e852800b801a002e188800b807e002e13b800b8a36002e5ff800b8022002e08b800b8072002e00580138466004e001801389fa004e64d8013876a004e42780139df2004e81f8013a10a004e5f180139e62004e76980139d76004e29080138b42004e10e80139c4e004e08080138afa004e72e80138252004e76580138892004e22e8013816e004e009804988a201262298049894201263a18049893e01262848049837a012671b80499b2601263a380498052012609280498e7a01267638049880e012621f80498206012622c80499d8601263718049887601267c2804988aa012623380498e1a012604980498982012611285a4807f004401fc117007f002c01fc001007f009c01fc873007f1f8c27e401197c60046008803f8fc6009a01cc00b0073000c01ccbfd0073000401cc0270073003401cc7e700731a2401cc0490073045c01cc4fd0073326c01cc873007316dc01cc3b50073019401cc3950073129401cc66700731a6401cc12b00731c6401cc5c9007326bc01cc9a7007301f401cc29300730cbc01ccbf5007300e401fc08d007f015c01fcbe3007f007401fc117007f) (ReplayFast.packedGroup 6 0x31401540d197a201ba034c0dd00d32ff4034c4a500d30384034c03900d304bc034c13300d30244034cb4100d314ac034c0d100d30174034c06901cf03a4073c5af01cf039c08640d1812203465f680d197d6034613e80d1841e03462fe80d18726034608b80d197c6034603180d181a2029a074c09101d32d04074cbfd01d32f04074cb8901d329e4074ca8301d300e4074c12f01d304cc074c05d01d301a4074c5af01d30484074c5fd01cf045c073cbe301cf034405b4069807201a65f6806980d2039e0628be281c32f0403740dd894a037624d80dd80de03765ea8bf6814b00e4052c27d055d028602e80a0808f0174023407b97ee01ee5ed807a808f0274023c133008f04dc023c0a5008f04bc023c04701bb01b405040db89362ff206cc039055d03565458b7e81672a2c05940d3804a010e021825c81a3019c068c339019f027c067cc850475033641e8be280df2fdc037ca8b00dd032e17f8614818b2ff4062c039018b2fb4062c1f5018b20f45f34047813a011a059c4a501670ff4059ccbd16fd003600680b399760312006c091001902065f0808180f200d203fc09907f101ee5fb807b8126020202bcbf700af2f5402bc08d00af129402bca8b00af01ec02bc05f00af2fdc02bcbfd00af160405940018002015a009c07f002500a6000802880df01bc0094027804e004a016c0010059012e0258012808f0004023403d800200f2064c1570025031e0678012818b0afc00940c38aa6004a060c001070d02fe0798012817b000434a408f811e004a05dc661002502e60008374816f000430540b582ae004a059c4a3002502c62568012815f105c00940a9846e004a053c00109ed02961a5801281430004278409d8c1e004a04dc33f0025025e4d48012812b26740094093935a004a048c9a3002502364d780128117181c00940898c92004a043c6f1002501b6641801280d718e400940678c8a004a032c00101a9018e349801280bb1a3c009405580021362026cb6b09f10066000801997ee0066490804c802b2f145fb401380022f92003c27d00e900065f18001800e000600086c2800f0054003c067000f2ff4003cbed000f004c003c089000f2ffc003c055000f001c00ccbf700332f1400cc2af0033021c00cca8b0b81004e00080139046004e02e801397ce004e00a801397da004e033801397fa004e02a8013800e004e04380139516004e000801397ee004e5ea801384f6004e0318013850e004e30080138972004e08c801380ca004e00c80138936004e11780138452004e19b8013802601ae34c806b97ea01ae251806b831a01ae12b806b80d601b613a806d81ee01b65a1806d81060e32031ca8b00c70174031cbe700c70054031cbed00c7019c031cbfd00c72fdc031cbd500c709ec031c05500c7001c031cbff00c7018c036c40b00db12cc036cb4300db2fac036c20f00db06341c4406397ee018e5ea806380ce018e5fe806395160cda02ec8310001015600a805597da015602a805d83ea01760318be680ab2fdc02ac06700ab023402acbc500ab015402ecbfd00bb2a2c02ec06d066d015602a805d802a01765f6805d853a022a02ac08d00ab005402acbed00ab019c02acbfd00ab021c02aca8b00ab0abc02ac74b00ab017402ac58100ab2e1402acb4300ab0154048cbe701232fac048c14b0123083c048c431012305ac048c49f0665023600a808d80ce02365fe808d81122ffa045c01501172fb4045c08701172a2c045c2b101171d2c045c06701172ff4045c385011712cc5c2408997da02262bd8089850e0aba043c001102100a60148be4810b2fb4042c27f010b15dc157408192fa1aea03fcbf700ff2f54047407d97d601f65a1807d844601f63d184f880f701d403dc4b3171101d601c82ac80e7132c039c151066901860308bfc80df26bc5be406197b60182036c0150bc900665ea801880d7171c000404597ce011631e8045833e0116022853880d30a24034c873055d019e5f18067906a0002031c5fb0001017e29a805f97a2017e02f806397ca018e5fb8063935e018e5458b7c80c3297c36e405f8002017e41a8be280b30b040e1405797ca015e4d7869480ab000402ac83117c500ae5f6802b850e0aba012c02b004901365fb804d97ca01364d6816280972fdc025c9a900972fdc025c971078100e601c804b97fa012e41d8be2804309f4010404997da01260fa82ae804f18e41a340238046009a023cbe5008f105c2c9403f82ca00fe04f85b2807b2f9401ec9a306e500e624d8039802a00e65f28039894a00e65fb8039935e034a016cbe5005b04c4016c135005b18e430540298c0e00a6322839c804f18442ea40238f0a18c2009c4a50025006e30887448033045c00cc12b02c100560008015905a2f8a009c5c9002714f45be400180022fda006cb4916fd00065ea80008013071c004c473032d00060008009801200365fe849a801717fc5f640098012002e5f3800b907a2f8a004cbe3001320a4004c001001314ac004c01300132fb4004c00100130034004c00900172fac005c5fd00170384005c20f001709f4005c3930017030c005c0d900170324005c23b00170614005c4a9001714ec0e140098002002624d800997c600260208009800200262548009802600265f68009801a0026004800b82ca002e0a5800b82a6))) (q (q (ReplayFast.packedGroup 6 0x2fdc014cbdb005300e4014cbed00530094014c01100530364014cbe100530574014c03d005302a4014cbf300532f8c014c01500532fd4014c0790053004c014c01700530064014c47f0053077c014c26700531e14014c2b900530a24014c02d0053025c014c4cb005315fc014c325005303d4014c0ff005320f4014402d815e00b602680b6803301bc00cc0c70033023400ccae90033109400cc02d0389005e00b80198966031a00bcbf5002f01e400bcbdb002f11fc00bc007002f272400bc28717fd00560098015804a005601c801597da00565fb801597b600560088015815200565478015812600564908015802e005650c8015828a005600d80b080272fdc009c97d17c500465fb801197b60046008801380de2bb2008c03900232fb4008c011002715dc009cb4317fd004600880138296004e2ab8be6802300e4008cbed00232fdc008c0c7002315dc008cbff00231604008c0330023045c008c01300232fcc008c0110949004e01c801397da004e5fb8013818e004e2c08013802600560208be2802700e4009cbed002700cc009c11700272fdc009c0c7002715dc009c013002b2f8400ac03d002b2f6c00ac025002b2f9c00ac04f002b00fc00ac7b1002b006400acbf5002b11fc00ac079002b160c00ac029002b077c00acbe3002b027c00ac01501c500fe5f0803f97ce00fe027803f847a00fe1c7803f97ea00fe03c803f805200fe0ef803f81c614ca01eca61007b297c01ec235007b193c5f3402997c200a615c8029808a0202009cbff00272fdc009c029002725a4009c9c9002500ce01c803397da015a00bc047002f009c00b401180222fda014c08b01710096012802980722fb2012c1f5004b2f9c012c83d17c5008e5fb8023810e01ea00ec49b003b129400ec039003b15dc00ec01b003b16f400eca49003b2f9c00ec049003b0abc00eca55003b2a2c00eca5f003b2fcc00ec7e7003b2f9c00ec4a7003b141400ec01d004701dc011c09d0047022c011cbf5004702d4011cbe10047013c011c2b900470d74011c3b7004711cc185401d8fce000e001801d8f8200765f5801d80460c9a00dc4a50037126c27a4017813a030200ac5c9017900365fa800d8afe00361d1800d81be003623c83b680170eb4005c0bf00b1001e5fb800789d6001e19a80078b921062002cbf7000b001c002c05d000b0014005c0950017002c5f1400797c6001e003800d97fa003641a800480173214005c087014d001e003800b8122002e545800b894a002e5c4800b97aa2fda003cbeb000f0014003c159000f05f4003c00b000f0034003c581000f001c00ac117002b029c00acc8517c5003601c8bec8017002c006c03917d9002e002800b9682002e5ff800b803a002e5f5800b851e002e0be800b82b2002e03a800b822e002e053800b990a2f8a002c039000b2fb4002c00b000b0034002c091000b0074002c015000b001400bc213002f005c00dcbeb003709f400dc4a50037127c00dc0b30037006c012c40b01a9006e5ff801b8972006e5f5801b82d6006e0698686802f003400bc091002f2d2400bc0d50949005600584a0800b00e4002cbed000b002c002c00d000b0074002c091000b001400ac1c3002b005c00ac287002b09f400ac289002b2ffc00acbeb002b017400ac01b002b01f400a401d8e9600762bd801d951600765fb801d87862ffa00bc00b002f12fc00bc00d002f024400bc039002f2fb400bc017003b2fac00ec20f003b129400ec49f003b02cc00ec0d5003b102c00ec16b003b0e4c00ec38d003b1a1c00ec0830085006e02e801b8122006e050801b80aa006e0368be2802f003400bc091002f2d2400bc0d50949003624d800b97fa002e005800d81a21292005c069001700e4005cbed0017002c006cbeb001b00a4006cbff001b003400bc27d002f083c00bc005002f021400bc507002f15dc00bc69b002f007400bc393002f014c00bc063002f005c00dc03300372a2c00dc03f0037059400dc03d003718fc00dc0ef0037081400dc0d70037019400dc0250037129c00dc01b0137130c04dc0ad04b900fe01c803f97da00fe005803f97d600fe13e803f841e00fe014803f97fe00fe283803f872600fe031803f801a00fe08b803f847600fe04f803f814e00fe04a8bf6807b1f9c064402997fa00a65f1802997ee00a64be8029810e0332005c00b00532ffc014cbfd00532fdc014c029007b021c5f1402997ee00a65e58029813600a64be8be280172ff4005c0390017002c014c20f00530034014c11700532f8c014c029007b2f8401ec12f007b04cc01ec091007b02dc01ec0cf007b054c062400d97da015a005cbfd0017002c006ca8b0019002e01f800b8072002e5fe800b801600f608b803d812200f65a4803d807a03763d180dd97ee03765e980dd97121292066cbf7019b2f2c04d402980ba00a60148be2807f2d2401f40c5819a2f9a01fc05d007f01a401fc4fb007f13e401fc039007f2fb401fc287007f04bc01fc133007f024401fc0c5007f15dc01fc0d9007f1a8401fc0b7007f00fc06eca8b0c7d03165fe80c595160032034c069018b1d2c062c039018b2fb4062cbe3018b031406ec58101bb15dc06ecbf701bb2ff406ecbff01bb021c06ec97d013503163a580c580de1292034c0dd00d301a4062cbff018b2f8c062c039018b) (ReplayFast.packedGroup 5 0x5c003c3bd000f2f9c003c08b000f2f84003c153000f01dc003cbe3000f008c003cbf5000f2fdc003cbdb000f030c003c0a3000f001c004ca8b0061001e01c800797ce001e5f0800782a6001e027800797c6001e011800797ea001e15c80078582001e068800797ee001e5ed8007855e001e4be80078022001e0038009831e00260058009801a002604684ca800f005c003cbe7000f013c003cbe3000f0344003c4a7000f0ef4003c153000f2fdc003cbdb000f25f4003c013000f0d74003c1a3000f13d4003c447000f0cf4003c051000f14e4003c009000f140c003c00700432e9c01d401197ce00465f08011809e00460a9801197ee00465ed801197c600464be801180260046008802186ba008627a8021867a008612c8021841e0092008c0390023005c008cbff00230344008cbe700232f84008c04f00232f8c008c02300232fd4008c2b90023129c008cbf700232f6c008c2af0023054c008c97d0023063c008c3b700230094008c20f00230084008c00b0023038c008c01102d5002e2e4800b801600a626580298afe01c2012cbff004b2fdc012c01117d5007e00b801f97ee007e143801f84fa007e5ff801f80222faa000cbf7000300045f1401b906a2f8a00cc4f500330514047401780722fb2007cbe7001f07d4007c0a5001f003c5f5401597ee00565fe801597b60056072801580c20056493801580960056369833480232f1400840138936004e5fb801397a6004e598806e80230234008ca8b0155003e5fb800f801e0046045801197c600460338000801f2f8c007cbf7001f006c007c927001f00e4007cbed001f2f84007c15d001f00f4007c013001f0094007cbdb001f0044007c2a9001f02a4007c0d9001f0054007cbf5001f01e4007c019001f079c007c017001f02ec007c029001f1324007c4dd001f179c007c5e3001f032c007c02f001f00d4007cbe7001f069c007c099001f003c00fc477003f2fd400fc037003f077c00fc05b003f0e8400fc399003f007c1824029828200a60468a1880332f8400cc03900332fb400cc15d003300f400cc01500332fd400cc07900332fdc00cc01b0033249c00cc01300332f6c00cc0250033004400cc0d900330a2400cc0a900330064014c47f0053077c014c7850053099c014c04b005301cc014c0270059006e01c801b97da006e5f0801b82ba006e01e801b8026006e012801b97ee006e5ed801b8022006e054801b81b2006e5f9801b97c6006e00a801b97ea006e03c801b802e006e00c801b88fe006e003801b83be006e3c2801b84ce006e014801b813e006e642801b80d6006e044801b886a006e373801a8053)) (q (ReplayFast.packedGroup 3 0x2fda000c0db00031294000cbe3000320f4000c05f0001000e5ea806e8003005c000c05700032f8c000c829000300e4000c01700030344000c00f0003006c000cbe700030014000cbf700032f6c000cbe30003008c000cbf5000325f4000c1170003004c000c0010007027c001c067000701ac001c02700072f84001c0150007129c001c1e70007054c001cbf3000701fc001c3e50007030c001c3ad00070094001c02b00070a1c001c01d00071414001c01900071f9c001ca8b00072c1c001ca550005000600b8001803600065fb800197b6000608b80018002001e00f8007877a001e003800997e600265458030800f) (ReplayFast.packedGroup 0 0x2000e25280038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20020000000000001200200000000000002100010000000011a0000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20020000000000001200200000000000002100010000000011a0000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x20020000000000001200200000000000002100010000000011a0000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 55, 56, 60, 96, 112, 117, 173, 185, 188, 241, 253] 0x20020000000000001200200000000000002100010000000011a0000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
