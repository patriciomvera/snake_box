import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0x15226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c470881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda13425845) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f18d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c43786d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ca1b432825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1021842c851) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5602c)) (.fork (leaf 0x1161a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1111c5)) (.fork (leaf 0xda1a432845) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13625c49883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10e1dd)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434839) (leaf 0x114621440))) (.fork (.fork (leaf 0x101153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2644b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10e1e9)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x107145) (leaf 0x7)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d459835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3945686d)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0xba1540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a473867)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21c434865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x111195) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4d62234)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c6a859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x104147) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622b4558a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161f5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32835) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda19426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0x1922a444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca31461845)) (.fork (leaf 0xda19431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c66851)) (.fork (leaf 0xf61bc3584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436851) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432825) (leaf 0x123816))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x114a27)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2f45a895) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1141dd)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3d877) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19631c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11018f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114e22442))) (.fork (.fork (leaf 0x108153) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x109159) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1111e9)) (.fork (leaf 0x13623c45883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x10d1a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce39471863)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1181ed)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c63867)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1de3ac678cb)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10e1d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4768d1)) (.fork (leaf 0x117195) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1c43684d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb5d64234)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10716d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc70881)) (.fork (leaf 0x1161a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0x19226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x20238460881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c437851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104177) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2cc4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1121ef)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1101b1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1171bd)) (.fork (leaf 0x1021842c821) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15626c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d452895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1131c5)) (.fork (leaf 0xda1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1121dd)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1101a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d18f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x103153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1181c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459833) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104159) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1101e9)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x87)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x104a07) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1be36c678cb)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4768e9)) (.fork (leaf 0x115195) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb5563234)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d452835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb155b2b4)) (leaf 0x1161b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11718f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15222414809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc59893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3646b897)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11e23445883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a473867)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b839) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10a177) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x5d03a)) (.fork (leaf 0x1722a453889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d44a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1151dd)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11218f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10f1f5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1da1f43684d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b452825) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x15623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1111a7) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10e1c5)) (.fork (leaf 0xea1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16625449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c53867)) (.fork (leaf 0x10c17b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1d239c728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a432829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x10d1c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x10e18d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x108a0f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa25449815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x112a23)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c7423584730132124c1384339962604cc28481aa866f0ce419b421f9206087c48443bf84f61dd437486e0877704cc24043b796421dd41daca9f15050ece3a8875706cd0ec613d86e90e521b821d7c1d105110e5e4318902872b0a245b7828286ff242c5e2890886f72b244814377901620345964375953e2a8c1e94371961a022c14a80d686df26844d1826c86db2b24590436b92b62594596436792260d9a1b4c945127e2cb21b3c91704e50cde19b826a86b32acc54f856486af211c4f789b686ab0eb41d5826a86a70e241c7827086a33ee47e442d985b237e21a7c2d91bed0d3616c8df486970b646f9434985b237c20bfc17f1a090d160bf8d02868705fc680434182fe33fa19fc17f19f90b061608cf6867b0b0467a433b858233ca196c2c119e10cae1608cee858f0b1c66c4329858e335a193c2c719a90c961638cd286470b1c668432185ae31fa18fc2d718f90c7616b8c7a86370b5c63c431982fa3172167c2cf18990c5e1678c4a85a30b4461f42db85a230f2162cc2f05b60b14610430785b63072182cb070df10c0e583866486032c141814119960a046204acb090129014e584805285ff0bfc4258b1c85cf219c4ef42e592c624c2171cb0d008e034a170c6c50d8e2cb216fc2790cba195a16ece0f10d6384216ccded000237ba0d5c1ab16250b4e040807a859b26944d3826c85970d7401c8364858f333413d8cce858333ac6768135962604d2159ccdb16a63372158cd071a120ab60b58b1282ff33e41478cfa8017002c6548cb880170b740bf82d719020b2463982d318c60b3c62982b305620b0416382cb055a002c7e38fc517c5002e0058bf0855b0ab45ff42cb85963022163c2c7182d0b061608c2685630ac461b42b3859a31120bfc2d7059205f416782d1192632546428c7f18de31c46338c5f189a30fc16c82c50566307c6108c1b181e05fc60642d9985e0b6461542dd9932329a16dc2db181609d460642db8566303a16cc6af161d0b5e63a827d18ed0b260be82d318c105f616b82d905920b141598c31186630ac60f8c211836303c0be8c0c85b30b4462042d7859e313a169c2d305a20b3462142d3859e3142168cc39000630ea167cc4704f23122166c2b1059230d2158c2c105623092160c2c705823052163c2cb058e301a165c2cb059a3f147e18be0859b002c5f742cb855a2ff2164c2b1058a308a158c2c10562304a160c2c705823012163c2c705923f0c7e08bde8593002c5f642c7855a2fea162c2b105663042158c2c10562300a160c2c1058a3f047df8bdc858b002c5f542c1855a2fe2159c2b118020acc1608fbd1f762f62160c00b17cd0ace1568bf485630ac41598fbf1f7a2f6a159c00b17d10ac65fb82ad96122fca005cb0517c900260048b9900150aae0048b9700150aa60048b9500150a860048b9300150a660048b870015001e0048b75001500160028b3d000d0a3e0028b3b000d09f60028b39000d000e0028b37000d00060008b35000509ee0008b33000509e60008b31000509d60008b2f000509ce5858b07165109c65848b05164d09b65838b0b164909ae5828b09164509a60058b030011099e0058b01001109960058afd0011098657a800a84bf29c4005425d94ce002a124c9810015091e4be800a845b220c003422790fe001a112c87b000d087e43c8006843b21d400342119062002a107c82b00150836390800684171c7c00342098e36001a101c719000d080636f800283ff1b7400141fb8db2000a0fcc693000d07de347800683b31a2400341c98ca6000a0e1c651000506c63278002835f192400341a98c8e001a0d2c645000d068e321800683271904003418b8c7e001a0c4c63d000d0606306800282ff1824001417d8c0e000a0bbc0070c0a00120bac0070c0600120b7c0070c0200120b6c0070bfe00120b2c0070bfa00120b0c0070bf600120afc0030bf200020adc0030bee00020aac0030bea00020a6c0030be600020a5c0030be200020a4c0030bde00020a3c0090bd6002a0a2c0090bd2002a0a1c0090bc6002a0a0c5d9001104fe2e88008827b16cc004413b8b62002209cc5ad001104de2918008823b1484004411b881a0022084c40b00110406196800481f70cac00240f98652001207bc327000903d6192800481e70c8c00240f186420012077c31f0009033618e8004818f0c6c00240c585ce0002058c2e5000102be1718000815b0b8400040ab85be0002054c2dd0001029e16d8000814b0b5c00040a385a60022050c14b0009027e0a48004813b051c0024099828a001204bc1430009024e0a08004811f04f400240798272001203bc0f7000101d607a800080e703cc000407181620012037c0af000901b6056800480d302ac002406781520012032c0a70009018e052800480c3028c002405f8142001202ec09f0009016e03a800080b301cc000405780da0002025c069000901260338004807b0194002403980c6001201bc061000900ce02f800480630174002402f80b60012016c059000900ae02b8004805300cc000402780620002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18d6000883a8c6726dc58e463193c22c7a317c9e9163d18b64f18b1e8ba722e458c42ab8556174a06bc0d7161918964778b1a812b10fc04a462380020ba2310c8bd163111ae2358b1c882b09ec07e43d187a22c6a1eac3d516350f5e1eb8b1a87b70f6c58d4299853210521ecc3d91635187e147872484eb09e403d40d181a22c32069c0d31619035606a8b0c81b30364586403584ea00d2197c005065d11ce2398b1c88df11bc58e446d88da2c72238c471163918762418b1e8917122c58f448989122c7a243c487163d149e1508526835b06b45894197832e2c420c8c191162101ae001806a831b06345884195832a2c4230ac27b0dc10b5600382d48c2726e458e461193762c72307c749162118363a18b108c171d2c58846098e8a2c42303c9bd163918161558af2870f0e1c58c437d86fa2c62301c00915f518065408b208bff26cc58e45fd95122c822fdca85164117e65418b208abf157c59045f7850a2c5a143c287162d0e561ca8b168beb1ae458745f384f2195a2f8c6b3161d17be35d8b0e893f1ad458743278d6e2c3a18ec499093e2caa168c327063a331464c8b0f195232bc64e82d119061a84642431d99520c722f6ceb309623ad20c7c18f162117ae189831106f62c7a2f4c75d06cd179e4988bc7126d16f62de8c2c863b0c74659441388263e322f2c4131f1516b62d68c588b4f169c63445e3949e28b226ec241047e09c417b84dd06c9178610b8b550435177e7b38a571ed1177608880a10431176e73183911cc917666c787c31b21175e75989191d6917564b38b0e81e70d74079835e8ba3374c15f8dd08b9f36746cf8d8f1b22360c5b98d7a8b97398c4628e648b9304cc24445c586ca12165a08360873308dc117848900c2148a1c1c62d161d06ce0d98b1286d32a5c5488b2c863f0da449b4319922a244459640db961a036c5a080d685af08f411b42c98e521cc413642bf962e0afa0fac1f503e609aa163c115098d0b061f3891916350ace1c18b1882ff2c7420f84df08d505f62428b1e822f09d430a4115822a045c58840bb9cc60e64732400b856617140bf82c1059e33a4163831f0632002c0be82c905ae33246658c990b92320c65d8c5501762c322e4cc5d18e217246428cbd18ce1a9c58745c998fe31b463e8c91194632a465a43198632323464c8ca0863f326418f8ca3196e002c66545c58562344a159cd271a4a171468a82b31a2d17161678ce5067a0d14194c2b11a210b3e19485c5063a32dc167831f19491716663831d195232ca18ec2cf19323282168c2c519110b3e1628319191d0b1618e85c50b920b3c16885bd058917262d68c5a8b8b169c63545bd8b7a2c3c614862d185516f658c8b131856014461445b79bbe001c6f045b59c3a001470f45b39c56229471645b19dda25a477545638b62158c58e8f5d14923d7a2d8cb111eba13e47af45639eba13cc7af441388263e2429e8f8688272c742098f890ac63e1a209c413164116be7d482ab1f550c867d880091f650c7e18c8c910642169c1648c6e86330c7c2d785ad063116be2d38c6c8b5b3154586808d18ad0ac61588b1685bb16b47088e0f05ba0c5458f45ad9632383c4348e108b5704a40dc81b28b532c842078a808b4f319421f8c668b4b09cc13e8270843b2c74112821d1365168e5168bcd144d168651d8a2a8b273cf424e8f3e8b0b2c744dc8bbf137515fe1d4839f04e1136609584d88af72a0459045638af6156629e8b1c8aab158c590455396422b244cc8a808a9f26444c9826c855b0ab458b453d953a15fc59044dd847a08fc12182710736137459541d583a6075413542cb86ca0b2c58e847308d603ec29e4547808203522a2ca99130e2a2229ec09904e114de433890c8a6b2d2c10c4531847e043410d452d8b0a090c10b44dd89ba0e741b2452b83aa01ea292c899113e09b2291c493092a09c2290c0b5016e09aa288cb19070e25dc587450b963621244a18a9909c5140658d88f1177e23ca273c35306bd138e4768b1a89c326d458e43f7921a0fdc48144d9847e08da047c22f046a023c26ac24104e1134604580d289973cf44f98f3e842308441248b2c898f08545a38218821f2c7424a810f08e113160a88394897b122c5ac848489773a2446a8e8a896b1d643af8b2c89672b2458f833888273e1c7c4841315422c6a258c925123e09ca254c88f134a289a250c67d0599126e4ce899b04d90e061c08b1888ff350c6ac447d9b1e09146c8447b959211e64318477921a2e84483446991ea2c6a22fc90d1746242a22ec85d12150a061408b1688b32c7c564836f13c5115e7b882a11ee511465b5828087ef07641fb440b962e0aec205444b911224e2224cf3d1e7e27e44fd8272888f259c1bf443f8d062c3a21ece851d3510ee77c82991df510c67c9843088732e142b2441188223e72218c4111f3510be20c842288571bc4139442590ae242a211cb210b360fd2210cf3d092e3cfa209cf870b1e3e22208cf9705523e62207c7830f0209b2206c9631215102e58b81eb04fd06d60da8b12880f21ac58f440583f209ca200cabd158e2cb21facb2103ae0fd21fbc22d04e50a0e1418b1687eb15e42b2427f84fe2c5a1f9c96312750fc64488a28870b0e1458c43ef855216d208bc1170dee2c72144c289162d0f3e2b08b20878b0cd4198826a8787) (ReplayFast.packedGroup 6 0x2b242cf8b1e891f124424741d9921a076448146e38dc61852293ccbd197603a607180e904e1072e0e585268e3f3aac760407d80fa09d238ecdfb05fa37f238dc16904fd0c4e1898622834b06940c4849e835318240d4860a8e330b2451347179e463cd47a34715858209c2389cf670a323da2247c48f16551c2e3858b1e8e2335b46c1470f8eba1832386c22d1215101658786811212087c20285f48e17123c28184888e130d9c13988571219082e270820b0c0d1c1e59081df0b2315f42af45598cfa17ca15bcb1705220adc1ca42ff8b22156217ec2ff05fa2c6a37dc23316ae08d237ccb1103222d440cb40f3962203cc35c81908def03b40758b2a8dcf186408b46e5883a106c135443793522c8421b899f163d1b8615f843f0be11b7e082812f08291b76082814f08291b6e1af8b7906c5089e308822709c11b6642086348daf27bc4f882728dab2a6c2fc453d8afa14f42fc44d1961a0a9c26846d385720b0c5954083963615f404183d283e307c40f7826a8da32c34153807f01a51b3e178826b020e10a40f786c7825a1052362c435086609aa35ecb1109e2044c35dc18d16ba063a35cc1b9037a09c235bc08b07a51ad617d84f106b9163e21485698aee15a225ec4bd163d14ae03f852a8a7b14f42c78b1c8d672c441538105031d1ac65908a99131e17e2335c995132e09b232fc9950cb7217431a4657914624c21ffc94707fe2c6a32ac08701ad194e78d8f328ca33c6c797434d9e1a3b841a6464f9d723b32326ce8f1d51192e7478ea28c9339a473e46479c7a394a2dbce3d1cb116ce2db85b28c8b36546d546439b2a36c22e8cd691afd16d66b48d8486570cac6ac42b1856234d22d8cd1b1a6916be1588d2e8693346c697433b86920cec32f8f0e869316c478e433b86760d3432d8ee286770c6c32b8ece86370b7432a8eba85bb0b743298ea485bb0b743288e9085bb0b743278e7e85bb0b742e88e6a85bb0b742da8e5485bb0b7418d833b0692380a16ec2dd1c7d0c6e2d7831b0c9a370a2d7c5a50c9636b22d2c3a90c92365a1d4c33f0c8e360219fc33f0c8a35aa19fc32b0c86356a195c323067e3512191c2b1065634c2169c27900260d5416942b186460ac468e407b84f202d404081e900f50e7e1d488c711920e7c2d24563904e204a28fc9790cd513f6532885288af2b7c506440995be214202ac40900a90c2628f84fc860f147c18442c5858a32bc18385af19850c8e16283230ac632c2209c4570825199633284128cd3115c33446af8cca19a2356cf391e991aae79d8f4a8d533ce47a546a59e2a3ca2351cf151e4d1a7e76b85a68d373ac476346979d5e3b1a34aceb11d891a4e7578ec48d233a1474e468f9cbe39d2346ce611ce91a2e7308e768d130d2c72442d99b6e0b62343cdb905b11a166c68da08d07362c6d046799b1a368a33acd611ae9002e0058d508cdf002c6a742c58cde0b14645466f990e327a190cfa106410d167cf8320867b3e847d243299f3e3e92167c2cf1a710c5e1678d3680170b3c0058d3a85a30c5c68f42cf8cde0ca41a2833d05a20b3c673466f862e348a336c3171a410c867d1832088233e5420844139f0a104a334cf83082517967c085e48ccf3dfc2f244579eb6115a332cf5908ad16f67ab85bc8cc73d542de45ad9ea216b22d8c65f1e15169e77485a6869f3b9c1a7443b9dca10ec2d88ef2887710ec780465f8cb6197c76f85b11ddd197e21d8efc8cb73b2c32bceb70cab3a84329ce8d0ca339ec327ce670ba339442dac2dd1c750d2e705834a868738241a143419c0a0d022d9ce0106750b761a485b30b6a37fc16e8e128b6b16d471045b38b6638ba16ccdcd05b10cb66e4832c864b371419245b79b820c6a1a4c64d069216dc6df85d11ba916de2db8de28c9b36a4325cd930c9335f4323cd670c8b355c321cd41067f34b4195c2b11a310c8e6608306856316bc158833f0656337c65f832285630ac468545af995a158e6438c9a85b7306c16d435198320b6a190c351064216bc7d7432186423eda1a8c3510ac616bc7d6456386423ed222bc4571ede158c7b2445788ae3de22dec5bd1eda158c7b145bd88ae3dda2d6c5ad1ed6158c7b045ad88ae3dd22d3c5a70b623bda2d3c43b1e090d3e1a785b11de90d3e21d8f02869b0d342d88ef0869b10ec77f434b86960d3416e8e1a869b16d4714434b8b6638da1a1c34306960b7470c434b8b6a389a1a1c5b31c690d061a0834305ba385a1a1c5b51c490d062d98e3286770cec1a082dd1c290d062da8e22867716cc71842d985b20cec2e88ddc867716dc6f5432d869e0cb42e88dda865b16dc6f44325869a0c942e88dd8864b16dc6f3431b86960c6c2e88dd6863716dc6f24317862e0d0c1688ce306750c5e1588d0e860f0c1c1a0832d064a3382183c2b11a190b6e18d85a70b5a0c5c16d83070b7919060238b0c8c7f3b7476d863f1db60ffc76e463f928e2c6a0bdc977161d05e60bc817b013a139a29bc59b0b3a14dc58f463d84f201fc03d4535847e043429a85308a5709e429545458a8a2c82174c00105e2106c17440fd84f6058c09780fc8c772b2458f8acf077518e658b8295075d159e4998ba712750a1658b828116c20a122b0cb210ace2dbc2b040b384fa02ca2b2c565164115762ae8b208c6f159c590448189022c7a1e9c3d31635))) (q (ReplayFast.packedGroup 6 0x534431886481732c3449880b906e11816557860491172b5c4458b1e913f0b3440b489d88da11cc08a84f30c11225e0ef8894902f2a7c40b4895852a085a40bc76b102d224e1d8826c911f03645a680d08b1f109c214826a8ad315a42c7842704d5214e4298b1c91172b74566856108322c821d8c15502961d9c1d846418c821822443c63f0d45221671c8e409107132c58f488187460e9c595487f89ca1ec4416486f90de175c58d405180a22c4a02ec05d00c2085a43ecb0d010a036a3efcebd08771f7c768843a90f71754498487993fe3cfa25acd3d096a34fa0e7cd3d039e34fa43bc06900e2085a032c06500da085a43ac8a511360d943d88b188bd334f469f87470bd121ce47088e509c121c6106827290df3acc1f68eb490db008400f8527161921ae44d896d12610e9e73183a71cc921a61fe83d090cb153c4218634874739941d18e6290c3398c5c18e648c9f193c1a6439f8e8e0e7a42fc4cb1e623c6478f41959622065c5a1819490b32c7c24a812b0e7d215e13688a112610b9e52a82e690ab05640ae826a90a71bd451d84e090a3123c07080e70a4503e607c8270909f084c03382189097360c6cc47178cc61f7438b45ab8b562c4a422c1bd0331135611f84d4907b2c3402282a701a120ee24080f1091120e61d5883785de0cc43b64835850e2d3413f483392ce179a418c1d10a5915165648544905f128c59547d19b1e1f446c8440796220a6c0c84315862a101a416c36116ee0d7a3f6c36f0fd91ffe26f84e689bb137c26e4497892e12b458f827113f21ffa415c3f9165520a63ee8f22904f022c285482596ee0f5a410c7850dae2c7c098873e903f12944f98b1e903b04542ff481b92c6240a40bcacd1515121658e84df06660d4c24282ca902b2c6c1ed8b4907a9204e1ff8932900b201458e4809963a2a644c38804811b023458648078f0a000c13844dd8db6010426e48058c662eac3034803808a063a273c33309cd200608582128fff000c13947fd963a0bec16547fb90c618d23fcc1050fef0a9c10946d9911a1b623f1c04107fa1f8a3fac04106bd1fce02082708fe3223431a47ef930e1fb65648a8a8d431a8458747eb9c9a2c647368e6f0b9638e432347e9808a13ac1ae45598d3215623f3cb210e4217ea3f2c0d300ca03521baca9b06ea0bec58e47e385f6137c1ae4093831e024c0c84327961e0c9c5cf85ee812f084c04b82168fc30bd41b24713820209c21c1cb110dea28ec304405180a20e0c58c431590d20c5458c469f99520b12332c57d07a50d461a886648c7f18fc34f434d8e2618fc1a645ad86a216b219dc5df0e2618fc16d871d06763cca21dc63f087519b62ef866c8b671c742d943418e3a0d021a1c71d06851a2638e8688862f177c18b42d18bbe0b42158c2db0bbe0ac2167c5df059d0ea62ef82db07510b7616d871d0bbe0b722d7c2db0bbe16ba2d2c2db0bbe16946d5432b8bbe0b6c19543238bbe0b6c19142c58bbe0b6c162433f8bbe0b6c19f8d848ceb002c33a46af86a21aba209c351082519a61a886688b7b0d442de466386a2198a352c7130d491a8e38986a2869f18fc1a745a78c7e3b642d347df8e263c423eec7131e251f6e09884148fb31a6449847d782c6059c13547d5963e05ce099823682e305c40b9826a8fa711f46ce47d18faa1f4413947cf81ea09c235ecb11008a0a9c35e439f9cc60e7c73247cd8076034a3e5c03b0db51f266c7825b1b211f1e1c7804106c51f1658d808b0b1a0f423e1cb17052a0a123e0c1150dea086a3dfcb1702d21eee15d82868f733cf43c28f3e8f6f0b6c2ef8d2b06551ed64c785fc8f670ffc49c47b187160e3459547af86a60c3c1c344e3811602342714627961a03545a380d88c2f189c30b81168f570214120821a89a32c3402283fd09a11e8e58982bb026606ca399c58d0e6507b60f687a185760a223cfcb190bb639c23accd3d0e861d64588478f8822199c218878e8f3715e40ef84c68f2f28fc38c479593e6129c58f4793947228ba3c5cb1d153219be42184e08017177c33787931a521e443c5800a8f270c5c00547918e863452389cf07086e3c222efccdb022a33721a8c5df163e1c4c58942db85b619041a8478f9f4e0c823c5c2d1059d19ee34c867b0be51e1e02f805d01ad1e165028a0304e51dfe0b4816b144d1df61ff85668a3314642848a2e8ef702e4499470d8d321a7413643b184da126c38283b0893f263c54541af832606bc24f418b8bea062c2f84225844a1c323bccb21159a17ea3b9c50909b51dc62798b1c8edf2c4c0278b130a2e04cc0b381aa8edb0c4431146c182020fb413846bf8d821afc5964393872609c203ec09100f91c6e58b82bb0e351d9621f822e8ec72b343b0c68112051d6e7a38f4908423cac798473381161cca3abcf311e85073669e81cd1a7d1d4669583488b0f13bc2c382aa8e9f3a4c7538ebc858b3264162474d810e1ae23a5ce6d0e93390472b47479a7a1d5469f47459e7a281479f403381ae00cc06947439a7a070469f474186ce11dc1bf885b0cee09ca39fcb1f02fa2df4244473d96221bbc3aa860a8e77245c33b89088e6f3c7c79847359aca35b2399c11304251cbe16486e283ef11a40fb84e28e5b2c744c788491472082a395c51916251c9e06f82d48e4b079c0f4826a8e47076c0ee826a8e43) (q (ReplayFast.packedGroup 6 0x125e0d488710c150e4e79e8f3f13f6125a05dce631cca02ec1c9470995321fba0bfc94302fd156639d87088a930014139444b903e201a205c06510f90d6604c8472842319f42f841a78526213a0bfc9630895029e121823d165501e62ad855107562c6c05580c5000201e444d82e50d42029c58980af0e3628942ac8b0e815f147452a83ba814f1a845898b1702d6102a03cc17f0a9214ec2ad855107562c6c05380ab015e031400088d311be2c344718b1300f2239c58b4079962e2c645878967126e0ffc3e3894513322b244158359052a237415d80790b8a0d8c27c8047008a23a415980510f861efc2c388eb145a178c0d3821314a608bc08a843f0c1e17bc1bf89150421239e15d816b0b0d01e61c4835309aa08dc03c84c691c715442ad8b0d0d421f0c589435986b2185454548df87562c6c40b8b0e91a702ac0628b1909822c4a2acc82b12ce269c53d8a7f059a1c3433e8559126e234c484482b914623b240bc8911286159a16fc77705bd18563ba877704d913ce201882a82ff156c2a888df02fe2c32260c8e7163d12164688a8a858f226c1f9417f8002031405780ab014e0eac2a8855b0a7615242428b1b162e0a544778817159a23c414a88dd0f02269c5458a99163a238c30a8115058e084c2358221047e13cc479817f098222444a1877b051523ce513889116260d4c47587c291e309b445188ed161d23be58c889b05ca1a841428b1291db1a7441c48eb818603041b148e98a3a12dc51648e3826a1c145898b1f0a2e120243dc89b05c9205e40b82cd114621ec34e8b0e90f720e458744859636238c4cc848510f62c7c44d8b1911ce2c4a471c67f0f062b3454584850be6238c49b8967161d239e28b83ba890b1a64587417f963a05fc088848491bb090446e48df855a2c5c58982bb0b0e2c3246ec085112d13e627984f9163a28ec588433996260aec0b483388e332c844c787188d9336f41578dba859f0b3c6958d32892f3cf424b8f3e8a3b14743958b1914aa2c7a2ffc5ff179e1382361c6c30d9209ca29ec53d0b1a263c58e48d98d02062a466c0c701de0f62465c10101ee0f62186c30d0c45231604380d100de0f62461c4df05e20d721ddcb1f0b360eea2c8cb2106aa1642460c1bf03762caa0bec013001e2c7c362859b026205f245ec27109aa0224458c06510ee01740594451945e2ecc512402d805a00f40d641f583ea163c20a4283962e114414148af95a6180a41fc83f0c6922b63508930914f175c75e489d962e0a54290828090eb022c109486586ce09cc42d890c909b08645a5821a9073259c49848358b160aaa417c8a11146103a38cca990fb91a1651d87188cf31a1433c8d8f1b22361c6bd8b72901f163c2bb85608fcf228c513428b852a077c14547dd964217e45de85fc8f432c5c0b487a08fab042c07e46a5913a2c72351c89110e90e661cc8b1e8c7f18fc35245a78b4e1a921a0c5a70d450c961928340862f0c5c6a542cf859e3532352c7dd0d490d2e3ee8f2486870d0c38e834b1c951ed61a18e468edb0d0c722434f9daa0d3a28ec51d16250abe1578b0c84eb059413a4759802a1db237dc15b10c91b7e32e85588d6f056c45342e785ce2c7a338cb1b0b1a1ada32cc59b0fcd19565668ac90e421f52320c7b5164117260a786de8b632c7c2cd85c886af0d5c58e42d3801a0b4a1d8c15f0761167621988388b273cf479f8593105d125e25784968b0f20d458b44838ed2196433885f2819b2c7c06680fb09050c0e046830286030bf4180453f85fa2c1c42644f78eb234fa276c66d0b6113ae32a8b0c817302e44b38b0e87c31ddc3ba83cb9146228413643c9959217f21e3c4ef09d22caa1dfcb210b86157a1deca9916410ede769834e853b167c2fe42979642269c1db4291886e26642af4275915a2c7206cc67d06fd02e606c80b900d201c403188a3114222bc0f582750b361bec589427584ea0aec589427580c601c403483e907c20f2c1e383c9017203641f688a3114222bc5878b1f06fe19f413a81eb077a08e411a859d0b32243414b8b1f07da01bc031807100d2036405c88a51146228444d8b19115e07ac11a859d121a08e41e48b0f06fe19f4136827b077a0a741488b0c853b0b5429f819b16250a5e14e8297062a04d445188a104da09ec24d889b1632229416486e9077e14fc27585b90abe0aac2c384d309ee16144e18a2c89d7224444d8b19114a2cac3d88875023a0acc0d38b12852f2c4414b85b909d50a7645188a104da224444d8b19114a0a74588880f05921ba4276829f16190a7614e8296806b013c01a453f85120a1c460853f062513ae27a82aa852f224459584eb10e90a3614b828d165513b659587b110ea0d8c2768640915f0f2c59088b116422c3c45e81e10eee22ba45ec6990ab2239c49b48b184da0b341db81d1112a2c3213ac1d1115d036605c83c707960fb4034806300de0ef445188a104ea22f406c8681161d09d65908acd1162103c33f88ba81b322c41bf8909163e2b742b084350866230413a86c5161a00ec06c48c18a422c3245ec1e103be2c8456688b10cfe22ee59088a3059a180205cc3c700de02e23b6c6c50ed922e62c78312916b22d459048b7931e2a642fe48b5953e1de63b5877891632b3448448af912a2c32456c6d70de618ca455c6ed0c2922a64cc8b20914f) (ReplayFast.packedGroup 6 0x11a62348f3c8f1f3df43c74a67845e018411b49ef93de2c424f0cd990c85201e4f0880687370e6c26a4a659d3e3a9a530cb1d147221242704a5d9286259c49b46378aee0d5431b496b9632219c4b54291930a2c742bb83550521296e2c7863694af11fc2da4501928e0ff428049b182de26c2526c943112224ea525c9670e1a24da520c07f0b1d1ade45086b6937339bc4dc410796220a6c0ac810693c329046cc474b8e962782523c353139527f665e8cbb13fa149a521c3530b8911ce58e847316a211b24aec93f12ba24ea520c5d91af5191632285b2947b001436146f98df2065c518c11509c128ae3dd8b1293ef010c4bd4971829e25c20c8c1bb03211d9e1a58f348c8b279c32247058ece1c12438ce391632393c2ed86488ccf398c73288710ccd218668b8b11162634ac3a189f68fd726e443087ea943f395c50440ed997a03b465d4a1d88fa3662499c943112224ca0c7cb11008a063a50dc0e510a111be27c846e942f0a3c1384a1585760eba508cdb30659283e79e87951e7d11d620c852308e928366a389b4941728a45e88a248fc30e243f0467b820a1f6a32ec65d0cf5282673689b8940b2c8454f87770bf1101e022840693ff02141a949fd851e1b0a4fcc2e10dad0e6e1cd80a693ef0d2423f42d583c6079413542b985720b524fac9430acd19ee3b4867a8f7b1f1c138470387120cba379cb67046111a62348f3e8c3f1c0c4f886f30f7a187a10ac215169e085a4f7c105032927a623f8d6e93cf11fc2e845e58b5a10c62f2843093cb390c72b49e39cda27864dc8e9292432124490419596220a4c0a8819493b320a47be89d893bf3a9c3ef49dd95322a2a192cdaf0649276e1388353065d276679a8f470f1f198c3c7457b96422664565882f0af5274e59086150769014e02880528f2726143c949cf8e9626e24e5c36516860d8a256cb1d0af2044c278858f08d511a625684af04e107de4248a9903ed0a9679e87851e7d08b6116846883230a940c847058e0a22aa4b8c1ef12e127162b782168c93191c32449bd8d4221ac58741818302126a4ddc7670ed209b24d8c16106ce25d633b844692d714944d8424f9b1e093c6c842dd85ba175c327495b957617f249cc6eb079511be2378b1c8ab325cc2ac492f84f60f2a463c89b12da24e23a5ce4f163238e42ed874a8cb7210c32d47b78b7a1e3a301c9750c051c8658e884712b5197e421865e8e3b1c842cd85fc84af363c12b8d90882b041420a46c984fa09ca333c8c704e5177e43389730d022b5c481456b8cce10c21a6cb210ad616542b2431b8ad615c459542db9cf224bc4b586c9069a1c7416d85df06363b32348c96b125e1eda19dce7912d624bc364833a8c9339e432446759cf21a4221ece7908790ac649782b0875324bc4b583a885bb39e44b5892f0d920b722d7c92f0b5d1696497896b0b490cae497896b06550c8e4978322858b24bc162447f92d611fa19fc96b125e0cfa2e7c96b0ce9002e4b5800b1ac235da208c5cf082110c62e78430937339e474049b792d6357a4dac96b1ab926ce73c8e8288eb044c2bc847493632c644b9862b0ba518de590863716da157a091c12308291e3e2e786690f1d1e163ca827d0f091b86095823f09b21b84119420183f6080427049af808a03424d6c1150c662f4440e48c9935223224d5c4f90321200e27c8a3b10062c424d4ca9901162c6a4d1c7950c391cae39585091449190e3218324820f2c44022810693432dfc1ad499f84e20d4c1758362820f2c44083818f89e2063a4cbc10b11a5263651d8a2c930728e44c78a2693030284138497f80de012407c497d931e1e4a48ec09f0132065a092c849123903fe09280ff082925ee278835a92f3044c46949779c9a218472745cf8b9e2c7c7c78ad91f21173e7c7859f1f21096e6c485ce84af096c12b827082af055c5894971820e1b1a4b5cd5303c235523e9cd7b1b0e1f4a0f0c1e1162d247e590891f0ab911be2398b5508dd25a626a85e092cb00f413848f59e863a9c7988ebd11e9139e02184e68e2f3b0438b496190523cd24adcb1d13de181a4abc6450b651ffe13880410ffd254658e82fb0aee11ca4a6c2fb06c9252e26a82710112086a4a4cb1d13de2012125cd8f049636424a0c2a70f5524f615d8b168d9b32f465d86cd0d962cb245fc89b117d24d631a826c8473135411c469f8d3e24be64186a11909201e6b78d83100d24b64a18566917f25b445f492b8eda396a38bc3b70e2d249e0e4890692432c7451c8606923f2e2c2aa425386a6094c3d8491d9636250c23449058d02243a47fc08d0116189247cc36711f224040c540fd8d8a03f247ecb1d04e20be41e1457f9cc615fc73248fb864a36646d748f78ab61544140409d813a09c247ac43b1e3d23ce386886a875f2c5c14983ae87b723cc300406987a601a41ed43258d920c922d9c6c90b650cb6364832c8d0f1b2434342d98d920b62479cbb90bf923c617f85fc91df0ffc44d856691db0ff458d474d94aa28ba13fcb17057609fa2b9c3db07ae0bd43a6456d8ada15cc46048e7962e170c38d48e3826612321dac3b51641237e58e8111092a11c239acd9d0b9e176439a48d38b1a084a464c2ff1536084a3cac81f0f2a09c238dcb170f7e2d3438d475d9a7a1d7469f48719cc62324732480788fa3662225c7950895)))) (q (q (ReplayFast.packedGroup 6 0x10e659084390ab90ba619882e88c07208c30140fd801e03f223fc47f1d650f261e48b20967f007400c81cc967b008c00f81cc8d6701143594b3b962605443d14b39870e00c41be46bb8d762c421a7c34f1d7a3afc2eb8e8b0c9521464288b1a930f261c1e4476195ae1d8259bc8a7069d2aae14785ec954b2a945558b2c966b14745164b339386240a04ec1b3162a02721c2cb19070a2d141c34b3195922432597cb1b01160f4c1eb809701ea22c2594cb0d00661fda3dbcf431ef61eda50dcb1f09162d6c243471585fa0f4a23fceb510de1c520e2cc99161a32a4587847f0d2234f469f8747038a28f2338cb1b05f619c2428c2ef07a51cbe4288a1b01be148a37fc6ff0e5d25ae58c8a5512d517d640c85f48433075c053821895df2bbc58f423b80e2018c11d4b2794aa26142284b25963e1cfc5be8b150a452c8e4cc8ad4962b06cc01781aa961725b44984b01960228a2584cb5d03592c1e51d804516212c1613587d7009e06da4a6c4df12990ba618882e896072c7c3628aef861e130210ac08904292b5652a889b08a129260e882930a69144658c817b0a222d141c2477194921dc24fbc1d102c6042c3634875852a15f40ef8874920f077c2be80968ff7242456a890688b70e3c4fb43c390821fea1d2c5d71d150c3658f8aef04e10bae175830c867f2c7413882f707850c9619f8324873b259c1cb41cb88b6072a129c23f0482094c1ce83a504e1139e27280190036139a57cc06715f12bc654d87ee8def2bc459043278dee0c9a1f8c3f116032f545134ab5963a228c1e5854f15692bfe044887707b92bf64a389ae95f70f2c2b344c5962e0a6c262482584d60f1401ac7d700690f5658d882507a92be658d8071104a2be23a8c66d162634ac69987508e6b35b43e98d890e6926be586829b135d2be6038806707a92636156898c838b0714589492185f60f72403c9211639190e5888b0d008a1f94079433f8d3e19b46998a0d1ade0cfc4038642832306445884acf9476289a54bcf2b13923cb201fcb11037a00fc37c45a59af61692335c07f0cd507564b38a96839b34f469f8b13039a2b3a098c26b03aa04c411b4af7962e07743e14af583c21f0a462c839161d1c1e59085c30e0d190e34f866d1a6628341a4847f118a35941d4847d0c852bce18a848095e3166c1e74aef8a460c3c2454aed82221254236446b96422a64235404b809606b2575c58307dd2ba665485ae8fef1c04458466b82261fda235c66b0bf10d661ac846a95cf0c3c24649ff822227fa572c1a908552b8e59085f90bfa078432a4949963a211c4a44ae1919e242a56fc3110c75095658e8a3b130a095256ec43d0d252b6e1c685c484a30e241c78250880b062c2024255963a1bc44f8858484a309541284ad5862a14421a2c98906891b2e65e86cb19752b4e18782708e430c54245442b963a1b5c3088721085522c626a88b104e1039e26a80e7014d2b3e0e28270818f03dc06348658e8e1d744324acb809a0aca1c0c04d07012b1e58e84a39476263c270449d8946127459540c7818e18722a2c545164122de5298b2c8eaf22dc5904121820604840fa4259963e3cb4210875684ab096412a82708b93078c2e447518ea22b163c88a0c90f321e479e490f825206b242dcb1d0de227c430941af8d020d9c42d8ad7121d06960d281af0c1d22c604288b095830c5415946178c2e09b255dc67d120527e64f589ed13f117c602885f095730c5443382b2956f166c099822e91c7166c47141738b3605ca425cd6d10960c923a8c4ed0ea21a9255ac6eb09c12ace18a8902955f2c7c09484950e7d1c0611f8aae8dc71c04371495f92be0c7a557c111098d0cb66cc832c955310dc51249b38cc63a4c7a38ea7136529fe3b68a7e954f21dc1384aa39ce219d22ecc9570bb20e82550c4f909c12a762e58e38880f101c5884a978d02242250fcb191c9e176c50f433d8e462272190c33d06412a564848bc1120d2a4675e834e95131ed472d4a8787f2029a542c055023d0d1642187fa86530ca41a246c3997a1b0c65d4a83971a157a32dc9910cb52a06162834894ff396c53dce71136929e674f864a94ef27c41fb47bb962e05443dd4a758afa022c10b4a1d997a1bdc65d42d7856a0b5a4d9cebd1e6a10ec1a544e389c6084a462cd651ada16d450e467b9d5a3b02301cad50c050e866b283a912ae11f21cdc9171215094e05383a10735094612982510f6105660ac867a907f3cf42258f3e893f2b3424f457396360ff42b947d5961a231458d41f5802e004c0fa40fd83e6004c07e46fb829a1bea344c88d107d1a1e20e81db0fa90d0e343834285b30b641a1441185b21a2219ec41106790ca620883288ceb26cc33a49b793663a624dac9b31d2d0c5e18b89b6859f0b3c4db432d9b6a0cb2352cd49136911ce23986a494e329c4590480f901e2c8233dc1d30cf507de0fb8b1a94e7259c587427582de09d24c5c14d0df51d66008875890230abc4084971885225c2382c98b0e0926b64d68b1c91d313e44744119822a0462182c115060929c62be83550ac11c5e755871694df10ec3268ebc8c6f163c31b41e583ca29b603f8212947b32f465d8a3d0a4d27160eb8cbd197603b437b80a7138929ae08a8a6094d315e42af45b39d823a7c75541538616188a0a7c153029e09aa2d2c5a50b65) (q (ReplayFast.packedGroup 6 0x2e9c59042c185822c6a3fdca950ff5223e4c38b208c6318c458b488d803e2e523ddc7bb162d218651c8b90836b2b240da433583c2277201ac33500690cae0af832a8ea3223c58643db87b62c8236ec0111759074e0e986dc8b4b259c55d43c3829625aa007c163001d0ebe44683c2838b34ac18b869f0ea2169458984111c722c5c6d382d914222edc43082bb161e071468a8151075e1a8441941c58d3e07125dec67917792efe50882d8977b2e7c16c4bbb947e22445134bb9858a19b25dbcd731ade096a5a2cd7b08fa2d125dac2f70b8916960058d730cf114562b383ff0da1104634f866d059e002c6d384110cf21d446b940cd819a031c1ad43a987521692161c72f16260b0c099851500da148a4aac1d70e0113f64a784fd12a91fe65c7826a8bb3022c2be81e383c61fe22d2c5d90b490b5600a800d05aa19aa1bacb1b07fa0dd41e982fd05f6214a2f1ca350bc52ece04587f88143028426348a78c9a229a5d8c02100320a5426a808503a217825d7c6150dbd02be0578b128c13011c022860894f31a044b38902943f3a2c3268a788347068c2e94a039e7a3cfc501881f0d922c443f5c7431625083650f87eb14110826104820d0b0926e604588d28c8f28244dc89770c8d2e860ef8b1692ff2e8458d48ed92fe1f2a338cb1b07fa19c2428c8ed10a1130658f831109812eb658e801505e212b22d0c9850b41241656b890497570f941ef88c08f9b2c3404583fd052a1f3226dc33302d2136a298c2a70a612ea6045852c974f2b342078600974b0abc2fb45098a3a14245054b09961206aa3a6ce4f1632176c347452985ee09c20c6c89b0e99019e03480670a5208d2033c07100ce0f620bcc17903192e8e0868b6697430ff45c7463d8e4618f25cfc735142106e6589815103712e762cf85430c0109fe3eb827e8e9f10ec4e7874e972b006401088bc95572aac23f40f196262c7c2d883bb01e2018240dc86710351a3658f830f0926286a041cb1b075a020a2e4c4350b911a2e345868d12ee396a1a4c69f069118860998620971734cc506479d97162c723c6c78d0f3a17ca478c08b042e29d447849f38b1a1c023ddc1eb0f750fbe59583ef13e6127458f4827811a209a5c1cac915152bae15a82bd165517fe2ff8b1c828f051c0538aea8c63074414a85f68c5b2c7c3168bd50c612d166c38d9c95db153c56749ad8a2e2d122d6ca390b5905fe350817e8e5b2a64396481d903a2c72364c75d0d9107161a481c48feb1fd426a483587fe24da1fdc3fb10691e4e448879293431ae40d94807963a2a64403481d822a20745e986128f3f0bf427041b9824e06e40d9469b87be0bd41e845ad960e13e44d041b7809a06f40db406182662c540b98ab700c22d5a29acaed164110c672787b51cb61a2c3cf843d136a3aac34d88870d523b041db88291e6a3d1c3318413065210c42d68f431e623c7c21d8ebd17063a9a273c9ad100a181c27c86ba89cb14d427284e70fc209c2310cb951625068e0d1862097371a044b3821e9733259c3b04b97962604bc5cac517035526864d08b908dbb04b436e475583821d545884b939a2a061c68b47af96320d4c28b83810f5d2c1635c8b0495f30d4c18782b2832b008c00f8b11021a1ae40ca4a6b842e086c17f8a6a948f147458a40b3821a291a044cb1b10ee022457c80b296db0e245b64b9189f22c1c1ae4b8f9636022c2be885081772c6472780bb0d1d2e2e3038bad0c252e0e7208b82970f224451c8b0096a32d445904b83943e3a4a02cc6c500b22ada5c0c389071e22f2058c89b168d009e058802704d5063e5888113031d2dee4b1893096ef01c41e8484589f2137c51640e381c6021c06846b587fa011435a44db89be143c26d4581963616041f483d085db0bb40a94043808621125bacb2113320f225b9c57910012dc609983988247251c1ae41038206048a08bc8a3022d093e29082828497093c1254b6d85ea0d8a5b5c4890b3e1802359c6b316212da62cf8ac9123d2d16099861c84971f44001824b04e1259658e898510a5027e04f8964836b2c842cf856503d500d605b803b006906ce58981b3168a06d25b3c1d7098d0e763408ad707392d965af82c916ba228c5804b5f933622845174b5d8592126c5164b5b9642166459085bf03d61592118c86b1266393c71c892a80db017c03682308d931d1c36481cc8a2b2c4c28a81330059274e45088a313a524f651387d905990aae1568b13127a0a2214fc29f05552d464c78b5096b317b4001847e96af0274094827096ab258c5264b538116241a5a8ca9b0bf12d3e1668b2096973cac4e38f2c85830be416083d096932c842bb84190ded1ebe3d78270968f26645a1ca5514491bce379822e95db2b241e48bb90c012b9621d8a7994f23afa56cc08b042623242be85fc93bb1a841444899959a277232dc8990cb52a0e5908a830aa927764c789dc8e670a9c3994a6983a20a543d54121963a237c5bc812094bf29a4590459f8b3e2b6458f4989963605840b783670c4905d60ba816f0d862c3a18bc3171a7a0b3c1688d171a2a2d9469f494f96362c341fe894e89f72c443b884fa8dff2b94588432b82aa1bfa01ac01100690c96195832492d705244b543c393120f0a090caed1639003e0078120824b049458d41f5801e07d23edc51d14bd07be21a81ef0fb5) (ReplayFast.packedGroup 6 0x3c645f947a993b227ec79e44139e32104c58e47a78f4e1ea44814bdd9e322c7458f8f2d08422fda490c5771241043e58e84f1021d2d664e78bfe8ffb2c742bb87fc83472c7c2cd80030a4616c425e851d062a068a257cf3d1e7e12bc4fdc697110e3a9c55783b712c21ab44ec8a3d1e7e0c844fd88cb16b22f9a250cb1f0266259c5ab84a10ba52ace01a8b1b06aa2f723b0c163006a2c6c2ce835517b61f5a3adc8670ec1104e559875b0cc6232c2098320980f07642a44c058f222e2a601cb1b010e08ec1e84c0191960c825ffce9313b31a5c7538887155e27625e9cb1b07fa2f4a5fec00f177d2fee020838f06b52fe61e287c68563051c3c882b093b31aa41db89d897e73c7c5f94bf5947a3d1c5fa832897ef20a44ec4bf58cc6232a38bc7170ad52fce78c8b1d15661d6c33188cb0652104e2098bf18d5a20a42108f2a97cf1f7c3318f1f0eb52f8e78f8ab297af393458c868f153a1db23b1c85d0ec51aae34b8ea7110e1a0c35483b70d5e25841908f470d552eae16886911952096c64c866c8d57198c2b546a59a661a92328c6511e890d2e1a586aa96f30d2c79b482990521aaa559c8291e6d2abe7568ec28d2f3aac34b46839d563b0a2e7c5cf0d0519e62e786788d5f3dec35746699ef619a22b5cf7b0ad528f67be86ae93473df433448cb9efa15aa2f9c08d0be51c562c287148c4b167c4d141458c4a2c6a0a1c1450285022602e8065011101a60348b1a893f1dac24f46218c422c4a332c66516351c3e4658b1288db11b458e45b58cda16d201ac00d00691b4e5eb8ac48cdb13b433645d38e1e1222248cb1f02661cfc24885170e160e2c1c786d31529060658c8a5508a206042e94a0d963e145c557497796f23a4a1f4c38b07d10ac61588a0c87d30fa458d4573887a1a522b6cb1f0266166c28b8b1b1606020433044c1963e10cc26043e987d215b42b9470f8b3e2acc50d458186a61ec4043858084232c3c4b382108c372c4430d870e8ff32c7c36284c104d507c61fe859d16da07c403047158e2a18423dcc2e709d634f459f81cd0336024411c46bf82ca2aaa275cb1b07fa0d543fc40af862a02ba06fc59301be20fa036c06d09d50b8643c8bc905c21afa253cf3d1e7e1d142538a3c8e8f0b1469987b90b5e2f9c5f145498e8e1d742a447b58f6a25dc4db48df90f22f2459640ff886a03fa18dc31b0ded0cfe58e857911be0cfa562ce4d16322a2446041bd86a606f413849ab9136257237cc9ab0df108367218e57041928062bc812091bf2c742bc88de848b36441228d8e8ccf008c010857e82cb05840b286668037006400d857e918329ec54e8b8c8ae72eac2b947b9958a13b22a4c54903990fa658d88c10ada1ae404383e907ad1afe79e8f3f10f21ee450086be97df167c25e40e381c62c325f6c2eb04e12fae2ce8bbe96ff2cf451e497b8bda1f7a35ac04507fa0bec35a8b7f12f52fa621b898f08712e9e241826c96d7191c749462f9a662e9a173cd7b16d5080e58f886714aa18bc10182e697cf19b43c889e897cb2ee43e98be50e8634543368b7097cb27a45b84be39b06287a5f0ce8b14f52f7e50489b68e2b1e7417f871494b72c842bb8a5a955f2abc186449f9536127a034c2fb0aee01a25eecbbf17b72c6c1fe808117a52f5e5448bca971b39045eb4b0994aa2c225b5c9e9171918364f48a56832735b45b54189832606243064bd982663caa465c1330a2e232a5ebca6b13692f565288a35145129fe2ed8a7e97a72c6c17d857707a52f461ff893a979f135432a46459af611f43224bcd8af21fda5e5c5db14f52ede23e884a971b360c50fc47d11f5229e6b28bb68877229c21d48fd91be23f2332c08b0cc906f60de804d00d5053e0a78b128d3f390434f477382d21dca3b0c9730ec10da600383688b6f390c2db48a7914e287a5b1cb1f0c3a2e3424348af94a622ba36ac6d5164117de58b828916c617da5e4cf3d14023cfa333c6670bb62c625e3caa312ee19d210ac241042926d653d89b512ef25dc72b4037976a1fda015c037005606b25e1cacf16392f0658b82bb016a18e25dfc03504d52ef650489e10e912ed61c48bb4948b251430249c9928e159a017cb1302d21e8c017833889bb2c7437a8aad148a17fa129c25309b9268e4e489a296f323ec4e74b098a4a1142276c4ed0d4a34ac1a448cd8d022de2087c10f067d232e5848b128cc3232c466861c8c4b27c436b83670cc218922cac5950b321ec25dbca5711f611f25d6c43b16b23af25d3ca0d0f22051a5cacb170e4a0aaa5c8c9e70f221742287c51d0a1e28b21cdc6770735189658d8ab10c4917c62ea85f08fa71a443e94b7992e6240a4a8c34913cd1c4e4b1893088e30bdc381446d88e22de4236435992a20d643894b719af611f45b5cd8306592d5e58f81330b622daa0a3c1470d4a34ac54047eb8cda27a43f58d149577173c5de442396421064211400b80161a4433c87d3177d2a565b88b1e85632ee415849b59ce626d24dbce73136d19d673986748f6b39c44db468b8f6a1a2a535c7b51cb91db63b6868a8d3f1db472e4317862e35c2167c2cf1ae11a461678d7280170b3c00545b58d2216d22e8c6910ba119b63488d6e89db1a7c27642c58d3e19b20a3c2c509d9050e0a1814693bb1784535406180c22c4a4c3cb57162509fe13f8b1692d7))) (q (q (ReplayFast.packedGroup 6 0x273c74989d90066283a0d2c53306e9045e0b58b1112ce2c7c5e18aed13021a7449b83ff0065027e58b82c3161e259c0038b1f0a2e1a0415d809f0d4209dc05b80b50d8a18841dd85f1062a1e9a04fcb17057618e458d809f1c7210441fe80070bb62c5c01a8b1f0266130415d82c30b8603c458e849f161e1a047458d1505a22c4451d86f51e2e3b247a78b6f12ce145c7968e9f1b4e05ac0b182630fae0d5413c82d3010213b42b6807d19521a440e681171136228445183cb1c9e153c4dd88ab065634ac34787a5150210f40d289e90bda096c3498a11110e24ac53d871f076e25843568a3d0642232c3318f47054a01040d6411782d62c4451d8b1f0efe2f0c4c881170b6106b601680dc813f2c7c0998b1705762c440788b1d0586170c5b78b0f12ce001c28b82af0b86224458f813309820aec51d8b6f0a2e05ac0b1816704c61f5c3bf8bc306aa09e4040807d0a9e16c4577869d0dce014406d809f03590abe14482af07061a642f3438391222c745888a3b0dea2c7c1c187310592153c3d18b1510821b6430d879d062a0e663c28b62822f2d8458882c915da1a7417187870066035c08b8271013e014448743739032208c59642998d3a195a078cb17058616e42df8b6f161e259c0038b1f0a2e106421282bb0266166c1dd85b1156e0e6421f8299000e2c5c21282bb05862dbc58f851708321d840784299809a2c7c3978315149a242c48c8491008201ac0e3848f07f20a641b986da8a8f03f43fc41238d4202d42908937078a0bc40914425961e109432e8b1712ce001c26085470d42148449789308a8f2c5c15d863905862c5c0038035163e10642dc85bf0a2e058c13182770b621fe4397807f01b5142619089cf1366232a212cb1f0832001c28b83bb062a2c5c15d8425161e1a044b387a70a121a842f886208a132c5c15d863887072c4457686190705109658f8b170ec2001a161c007162e0b0c15d84c103e6161c3eb852115ed108e58e89910cdd0f0e58f890302662bca161c1df162d0a8638685e68347287415086cc81ab3c5c39b4007961e2c644b98b17000e219c15d81eb11ce226c4de887b07ca13140c08b10800f2c6458b82bb078603545878b1912e62c5c00381eb163e0aec55b843f084a226c2cd813314ce239c7a781731af6175c6548bb91c9a3a7c6d3816b02a2058c0b38b111a2a051c00587d314222f5c4de8bc319320c6c58e870b03461f4421185bf0b72098c7648b5507ca24ec71c89471256142444d8b1f0b362f9c39585b113020b0c2a345098a1223ec6c1866d04862872284cf190b9639043498887163a2c7c5ee83b70e3e26d474483551691108e58c8b1703d626f43e143c3937a18e218dc89b16222f5458f8bc30dea28ec2848a0b0c0a0eec52c831517ee242a003cb19162e26f40038b11098a0aea003c00716322c5c4de8295072a0aea0a1c9fd0cd9001e3158b0f01aa2c64605865d11361a0458f85d7195225cc7268e9f1b4e2c5c0b4816b02a2058c5b081671e9e2f0c5ea8d15028e1c0c58e8f191d922d5443d89ab127638e434e89450822227c1e185bf0b72108c00386cb175615e4508812117ae24ac18d854106aa3a2421e8693110e2f741db871f14f60e8c440857f0266123c11d814288472cb418c84228e072c5c0b48b0f0cba226c32d8c09029623ca315c1df162d108e56181d487872c7c58e842281ab2c5c06a8b1105762c6444d84c50d420b9206acb1703d6239c58c889b161e03541e18a5507ca18aa06acb1705762c6444d870316362c5c06a8b1d02c6059c1aa86708e072dec35086388c57126c228452f962e07ac15d8b1b0b0e07cc0b3835517b6296a22ec89b164d035658b862b03d60aec58f8ab7087e166c0998a6702e6239c58c889b16362c3c4b98a3b08ba28ec58f859b026607ac15d889b07fa05ac3bf8bc30a122fa44c0827704c6010401680d488bb161c1f287130e620b242a7885d0c6a117428c870305fa018429783e70a962052389cb1f17861c4c505462b96322c3c3ad862b161e2c644b9889b0d4224c2315c62b1622011458b829b16360ff404580d28c572c6444d8b0f12e618ac35089308c572c7c3158b1d162e2c6c60683ad0d0e1f342754c0d8ce22c72315cb19137a303458b85c316322c3c44d83e5163618ac6078295162d303e1ca82ba8c57226c1fe8b1702d6098c576869d0c56045c04582e2981b2c646088c0d181e0a12608c6a111360b92607c295162d30360ef8b16981729643014c098cb62ffe1648aec97cf20ac16647138a3a03c218dcb1f163a106478c85d71d3e1c4c744843d0d26221c5ee83b70e3e29ec1d183a706351c4e46a8577111624221f2c6990e250f8e1f183e4978710dc20c8bc28c2f1c3430b41f3962e058c0f98586901b11842e24605928a203430243f1947e22441f848b787fa2c7404080870ffb0f142c787fc90172c4437a8985035228b42f1880b101a22da5c1ca9f133218545c141259d12049453d89cf17cd2fde588831910160ecc3054425922610924c0cb1f0266166c2d8883b130122163eb85868b972a8c5e385cb11092fce1e586848e072c7c51d889b17e50fae1ef870287cb0bec2bb84b107d6000c5fb43df87be0f94595458196360bec1fe858097ef0f1c1ac4bf38a3203c25f3ce930e3e3a9c1db87df0c7e1d9c3548bf493f7) (ReplayFast.packedGroup 6 0x13aa031c0ff163601141fe8b6d0b7216fc0f582bb02a206e40318b1b07fa01140c3807c80c706cc096852105de1f1c1388067010e018c1ec40ff9a2e2ee40a387d314223a2c71c84110bb6393c347843d163634ac54082e703ea3cac28b81f081e32c5c15d84c50d42259c49840cf962e003c15d84c50d4220cc587409f947613e4203807d87d220b2034cb17001e2c3c0038b1b12ce1ad444889310d42131415d400f9636001c58b8b11057607ac07f800f163a15dc03e803507fa0bec04f877117f601a41d583ad06aa1f5c5fe858f03e604b42a08a6706b20d4c1e880cf06b501a658d8b1d05f60ff42bb8bdb00d220542c78358813f2c5c04f8007006a003c58e8b1b01e2152c4fb835481e3003c3388b1c81c72e2c42540cf8182033c1ca409f9636003c58e82fb07fa2c5c00380350aee07ac47382bb16222c3c4b3805903e6161c297829106aa2acc0b58ac917b601a440a80010662109c2f18a2d0fce027c2b4831314a618540aa859916621b8c3f6891b06d20f8a03ecb1705762c44587896700b2224451f80e30bce1a8431c400f81fe2c5c0f582bb000e2c6c03e8035001e152c2a083ab075a0d543eb812d0d8e081c11b400f9d162c3c02c8007162e2c6c58881eb11ce01f40d28e3908220aec22e8e4f0bb61a3c21e80351a563b240078f17099603fc6bd8f4f1a2a259c74f8da7053203c421f867d156e01ec79581170e520b2442b80010d4e32645df8ca9197a13b41a4812d17ca08bc2a1874703e9045e4c28b11159e0f2c13d84ea81e3001c5878059162e2c440f588e7001e261408b88a1114a03c416487290e1a098c17e878d10a5098e58d83fd0cc907d671c8b8d16b103c65888a3b130a03c4516411794762c5c15d896701c624c4350863880fb016458b81eb11ce003c15d858703e6059c0b58b871622117451d80e3114a261407f8ec909d638e42088b1b07fa01640038b1703d6239c15d858702d634ac0f9816706aa3c5c58886f509963d3c68a82d11d163a7c6d38015016a0204276807d174a1c5465487d31e5606a430489f1150228442f68b6d0f7210c2078cb1b170e0ff45888a3b130a259c22381170f3a0bf43e380f0822f270459940f1962228ec37a89851636184438a82ff010e20541f38a1704c5003e58b800716362c4402c8a3b01fe2c3c157803507fa003c13d8ab306aa2e3a007cb1b162e07ac47381a505f60ff401a85b90b7e28ec15d8967022e056c0a6800111422d7c42b8aed1566038c3508b95002604b400782b703ea291c2c0846106b6033c5e980f10a821d94223411796360ff44c289670e1a2fcc13c867d088e24c4452808b022d0abe02c8985162e07ac47382bb0b0e05ac07187e71142060c2974263962228ec491891b101612c20d2c98512ce22441d787970d32179a0c1c61515e103fe58b8b11161e001c4b380590d022b5c1d8839d0e1a03fc0038b17161e016458883b1073a1c3456b868103d6239c68a89671d163a7c4c286f51476127c22e8bf304f21da424185a5173607542f98c991d92179c49b89311a560ffc12388a50bb6045c78b81831c721044727868f087a0d2416884ed0d22132c7a78da7139a27c436b8f2b0d861d744f4825b142224ac53d89d91d26273c654832483071e74308853f155a13f207fcb1d126e0ffc2f380ff04f21da40ea85f31262229408bcb1b05f61f1c07840ff879624c2078cb1b07fa15dc17d8bd305820f441d583ed17fa09c204fcb1b05f600d40b1877f06aa2acc45283cb084e027a071c16902d62c0204fc3130b4901f658e86f5162e05a40b187d7131a0d5404089c70e2901660038b0f162e2c7c28b896705862dbc02c815100fa0a6401a809f0d4209bc05a81330b362c0c3fc81b704f603fc42b82710cba299a04fcb1700b2131415d407d962e016414d815105862dbc5878967000e2c7c28b8b1b00fa1a8413780b7016a1b14099859b16061fe40db80ff0d8e24dc13883ff14ce1a0438787a300a2060c07185ee80fb01642688b1a80b303c458e8b1705862dbc5878967000e2c7c58886f5147601645588423053200d403e826f04ee02d4362809f02e61fe410386c680fb2c5c03e82bb0c71027e32e826d04f61fe2048c9310d322ffa03ecb170586170c587896700b2293471c8411000e176c01a8d1509da0a640788b1d1562175c1688b1114761bd478b8ec91e9e2dbc58f85171e5a3a7c6d3816b02c62d841318091162e0b0c0b1816b161e01644b38007006a0a640788b1d16221bd451d8ab108462dbc58f85170d0219744dd826d0a9e22ac2c281350b361fe43d689030e760f0c18a854b16c601f422540918fa62adc0b981330ff2284421f809100ae09e43b6831b022e036c2a78e4f114a2ad42c2892b013e2a8c744869314f6221c38f83b712c21ab40168a0f13023d1c2a6878e813f0bf428b83fd17d6235c3e382d31212242c3c383150c49016658b82c316de001c58f809f057613040b981a504ee02dc02c8521040e1b1a0d2cb1705862dbc15d81a5052a0a220d2c2c3162e170c58881671636058c1aa8007013e13043eb8081161e2c7c28b80f1163a2dbc15d81730b3604cc533826304f2045c44888a30a9e06941fe856d0bb63a2c71c8da71a2a0b4427687d31422226c727892b14f6002c3a6843d19523c5c7648f4f1e5a3a7c6958a810f72)) (q (ReplayFast.packedGroup 6 0x28ec3b88f1908262ed478f89fd0fbe3a9c74989cf05ce32a419140cf89da3d3c6d380cf0996261437a89bf139a34ac79583490d520b9c51e8508819f13b47a78da71e32104c78f87df1d4e3a4c4e782e71a560d22034c00f00ce2c3c02c844712ce2c5c14c82bb000e09b413d80cf008a1314350893711a2233c0348964819f2c3c0338967001e2c5c0f588e7053209b413d8059112638e420880070bb6206c727868f088e24645c189b110ca0b147648f4f006a175c74f8da71a2a13b43e98a1112562a8c349806314761dc478c888700fa3a2453d871f076e104c78f87df1d4e3a4c4e782e71a560d22062c8cf1269027e0228068810f226c5a1407d963a0d541fe88b71241018e13686e90592126c2f18b5d0c0a294c5fb4009801e019c587805913622c5c0f588e71e9e0aec71c8411000e00d42eb8e9f1b4e07cc2c3816b02a22c4468a82d11d9213b4004815f02b60004450899b073a148413f83450fa62e9478c8a110eda01f42cf8ac9010e0d5402d8e89045e10f40cd86931a5634f4443834905ce2e3438f83b700c62c244e7407d961e003c02c80091336056c0a6815f10c6228449a8479119e2bea004cb1703d60aec2c381511a2a239c0078b0f09da0b44588816b03e6019c02c89b11c72104400385db006a175c74f8da70012167c5648ad70fa628443b6809f087e19f44808ab7045e3cac0cd8d2b1a7a0d241738e4114d62f1c349807d14762c740628b6880fb2b242cf8ec90bae01f40a5899d0dd22d744e08f3f0b0a033c1aa8b6880fb3b242eb8a4b00fa112406783550522239448f842a813f2c5c0f582bb0b0e054402c80091592167c58881f3013e28ec58e80c516d1027e0078b0f00b2111c58b81eb0576161c0a888e700122afc5648ad10b3e2c440b58007006a027c0aa82791496234446789650b1e0fd204fc9111622027c0a586e916ba293c1bb8a4517ed033e7208a6b1e9e3a245c6871f076e169c3548a3d0652232c3318f4712c23c64558845d0249031658b87c307ea03142904009962e07ac15d858702a23454473800f161e32642768ec905a22c440b581f300ce01644d889671e9e38e420880070bb600d42eb8e9f1b4e2194004843f0cfa1a0455b87d31e5628443b680f10d4202d4290893719520f144a38945019e28ec3b88b1d1e320bc42e2835d072202f465d832305ce027c720814b133a29ac5e38b830d2618dc4438e8914f61c7c1db8063139e219c52a8203117e18a43a040cf9c7210446d38d1509da0b443e98a110eda26c44b38b1110ca3b247a785db0bae3a7c067814b133a1ba45ae8b8314aa294c5278e4f17ee34ac495847706922a8c4e182e70d263cfc2c286371d1210c478c8ab1024903c658b82bb0c61018e58e89fb0fbe3a9c74980631d11033e4b3829904d9002658b81eb0576161c0a88d1511ce003c5878c9909da3b241688b1102d607cc03389671e9e38e420880070bb600d42eb80591d3e369c40d84471206087c727868f0012052c0aa83b10dd235ec3e98a1112562a8c34980cf0d4202d4290893719520f144a288d1119e12ec4b28a7b0b1e0bc438f8313076e01e42d380ff16ba294c5278bf6819f2c5c15d86308013019c71c8411000e176c00780591036393c3478b0f088e2c5c0f582bb0b0e054468a88e709da3b241688b1102d607cc01a85d71d3e369c3868a4b128e234446784bb12ca10f4349809f04f21b7c32e87d7078a163c3bb8d7b0fa60d34508892b14f61c7c1db85a70c622d3465487891d3e175c7a78b111a2a3b2464c881b12ce087c07f8447019e2c44377828f05e21f1c48a873d0c12182c36d835d133e0ecc3a9831f071a0e2c2778009014e1c9c59540cf9a2a2c442eb8e9f0e821b0c3368d83019e03c40d440ff8ee203c45da81431b0503c651d877113f62ed43ef824b12ee3a9a067c6f508fa27ec47d874e813f259c14c826c810f2c442cf8ac916d215542ae8b1d05fe10dc37a8a3b0dfd01f61e5861680d313c40914067801e2c3c4b38a4c80c70d5403d8636801f2c3c0038b171636259c02c800f02a20a6c0348b1d00c62e141d58299057607ac3dd84c50b7e16e42a585410d42148436389310bce24dc13d812d114a0ffc42b80450cfa111c123807d147613e45198a370322101c41680f303821ec453382a915ae187c033407d963601145b68b1705762c744c28151036606fc0dd86b9030a08ec601882d05fa0e2c3d8879d049a0fba033c3730809018e0348b1d162e003c14d81511636001c58787bb0b7e16e4067804507fa03c4452809f00b2001c58b8069163a2c3c74f800f1e2e033c07888a11146060c44d88a5008a0aec26280b71d9207ac4738f4f05361eec2658ca902a21d0c6d380631d16033c0038b1716362c3c74f8059001e01a458e8f1701e2226c02283fd114a2db445188a10576131405a80b70d420a6c26589670d022b5c24f89bb00ce26ec56b8681163a26144b386f50762224c49b8ba70be606e42238715048e27ac4f889ed0dae1014001837304e2137417e87d480cf345c03385a50be62e6c64c8315135e27f46d38ca91772051c348866d04b6284471c84110bb6393c347843d162e0aec26280b5016e3b2414d87bb0b7216fc0f588e71e9e05443a18d2b064a07d479585170c422cec2cd86c511c601440df83cf02720c9a033c3cb04f6) (ReplayFast.packedGroup 6 0x20ac4b38699022e09e43bb867d0be622943eb84a107a21f1c18884950d8218ec48441399636001c5908b17106e1f5c13c8be7161d04a658e898f16a20f84567412791e62c3a040cb1f0a2e2c6c17d83fd162e059c5b0800716420f6c2cf8acd0c760c4409987250fae1cfc1178a950102016c5fd844f06e9049659089990a6901be58d82fb000e2c841fe8b1716c205ac0b48b1116322c8c44d89bd163e0a542c6808b06e21f1401982e300de148c092898f08e611b43cc8789040e07f432a85fa824b2b3c513877111f9012e7208ac51cae1a5c35588871d261aa450486af003605941908aab0e2d00c6020835b0062012a091c00716422c4451f8b1702d622440b48bbb134e12a458781178e1a20e207fc779164103ce2b5832081e32c840f0872515be17ea06ccf4f17e9033e09484950919027e2b8829e810f119c406407d8d320b7a03dc96711b101a64b381ae80cf208c4b788ae80c7189c43e87f280b31a243cb400f980a13b2004cf4f0cc5001e5878da7162e3a7c0038059001e019c71c85db08220aec0f588e71e9e259c14c8ec919320b140318b111a2e1d0c14d8045098a13b465486a1137a24dc4988e4f11421a3c5c180090cba03643e98913119e234425d8a11087a01a458e8f170996261413a84e70d860c8c17381f51e562a5c4e685a480132c3c0338967001e2c5c00481eb11ce0a6402c82bb00c62c4426286a1126222845c18e390822001c2ed89bd1c9e1a3c49b8947016a32a464c8d1709da011414d8151058a3b242dc8f4f006a175c74f8da7093609b413d826b013e2c7478b84cb0dda01ec58e86ed15620d5c2658f17114a251c1628d1709da1a445888743119e12ec13a85ff0df210f436184f9142606ec336832301e60d7c382825b16e20b9c2ca81f517b2299a03dc447087e1a0455b87d31e5628444958aa30d26221c3548a3d0642232c3318f4712c20edc38f8a7b1d1221cc17785ac80d32c44083809e80c72c5c587800f19320b14764806712ce07ac47382991e9e0aec71c8411000e176c02c8e9f1b4e01a45e28ad115922afc56b806302be056c450899b0c6a2bec5848857068a1144470893f128a393c3508f19149e27544e08e89096a1a3c26286cd1a563cac79f843d1a2a2e2c1a48ca917ca0b9c0fa406380d22c5c7648b0f001e019c02c89b112ce07ac47382bb0bae001c74f806302aa1a6433e80d9149623cc48885e9128a234446a88cf0976259403d84c512e2027a03dce390822176c727868f087a1a4c56b8abf15922b4464c82c51e9e369c68a84ed0fa628444958a7b0e3e0edc2d3807b147628d478c84130d9a3c7c3ef8ea71d26273c1738ca9064501ee68a84ed15ae2afc5648ad11e9e369c03d89850dea26fc0a289eb13f20ddc0c485ee80f73c642098f1f0fbe3a9c74989cf05ce34ac1a4406380b201a456b859f161e019c4b3800f162e07ac473829913620aec00385db006a3a7c24d826d04f61ba403d8b0f00ce259c0078b1703d6239c14c826d04f601640348ad715923b2415d8007006a3a7c6d38063098a1a8404f893711a2233c4b240638bd2246471c84110bb6126c16480871c9e1a3c136827b058a3d3c2eb8d1500c613b451d87710fa63c6403e8a111d1224ac21e8a7b0d261c7c44383b708263c7c3ef8ea71d26273c1738d2b069101ee223843f156e08bc11a8f2b024e01ec68a84c5013e2c745588a3b0c2227045ae407b887e38e420889670532126c16480871c9e1a3c136827b15ae2b242cf82c51d923d3c2eb8da7162e13b43e98a1112562a8c34980cf14762c7478c807b1a560d2203dc0b91c82273c3da807b0f51033e71c849b0592021c7278da7058a13b43e98a11125609b413d859f1e9e2c5c5ae89c11a563cfc2c28349017239044e787b50e3e0edc2d386a9147a0c8446586631e8e1d9c3ef8ea700f73a4c744835500f6203a05cc2e704821522034cb0f12ce003c14c805900d2057c0ad88a11336218c23c80c515f501a658b8b0f001e3b24033896703d6239c14c82bb000e00d402c8da700d210fc33e8681156e126c136827b0dd202e426286a1126e027c58e8ab1147625943088b5d119e270c23b40b98cfa126c164808704da09ec7958681087e2e0c4d8896710ca3d3c2ed85d71d3e345405c85db1c7210441628d1509da1f4c508876d09360b240438e4f12562a8c136827b1e562e0c7a7891900c628ec3b88d2b163a3c6403e83491d120b9c53d89cf03ea3a4c25740b988ee033c51d8771163a03c4744835507fa01f403d80b90ff903c671c8411058a13b43e98a110eda393c4958aa30d263c644438a7b0e3e0edc2098f1f0fbe3a9c74989cf05ce34ac1a440cf8bb638e420882c509da1f4c508876d09360b240438e4f12562a8c349826d0dd209ec7a78b5d1602270c4528d2b1e7e16141a482e71c82273c3da871f076e169c3548a3d0642232c3318f4712c21d9c78c87df15623a9c4df8e9305fa3a241aa807b117209aa034cb0f00ce259c0078b17053201645c18007006a206c2238903043e01a40aa82790d3219745258931128e234446784bb114a25940678d1502a2011427886cf06b9033e00785d71d3e019c71c8411000e176c727868f087a1a4c58b81eb11ce01644b28b0f1362259c4328c99058a3b247a78da709da1f4c508892b14f61c7c1db85a7019e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4a0f3c9c103cd08e60f487ea845f07a469585af0fd608bc589423594222aec5eb422f94ae1e442da420d89f20d820dcc1b9076d081e20788988407137c19b877283fb2c845468abd0bf907d65898517071e013458a81830fad00160e882bb0266001411c8bcf087e087a0f9c2f507d507c628b863a83db11841b241e985622c4a0f3c26104ba1f6a0dfcb131a5606fa0e2c86f0fbd070645387430295035602b80d4837f1d0c4a841bb9642263c30041b995561c7a03ecb1f1e5a1084354807c836f1f7c1d281a8835f015c78b41a98c9a2b920d2ca65155d0646375858480970e9c333804a83130c54197418792e61d8a0c2c1330576166c533418396320c4419882b282e32c6457c827082cf2b340ea415f8a462b9c138415b905e22ea0a5cd651a2a16d40a5414d8b4a0b220a5c8fb08f9051600d86be808705441498b1d022613c402181448287170c0a1414585262c74089857903be163c256884f0a522c7408885dd08d9050e20f84da8273137c19982f707120d92094c61d17121202093ca8f12b504962178b20821f2c7420c81df0af2044c149884f021d048e7268b19142224ac46088fb048903fe196847c81e3083474940c5977a3a4a05cc1d105ad01f658e8f19084201f204ec3ab075a05c2037c2cd12d500c67a3803080db3c845bc405990521ab42658f2c80af1084441404b83a20e8c00d828d1179002e022887e800f001c590804b163a263c54d8b170576002c14d81510bf21ddc3ba833507962312025c0071642012c02c89a5161e20ac02b4059800e012c58b82bb00160a6c0a889d3076a0cd44988967161d015e5d78be68097012c005800716422c6c35a8891161e015c4d289a7022d015e0258057161e002c58d86b511222c5c15d800b0536001c092806f07b620cc58f877d0b3e1a84099806c80af012c0058b1b0d6a22440038b2100ae26944d38117161d015e025800b16361ad402b86a110662c3a02bc04b00162c5c15d829b02a2001c59081ed05060a240f381e9024a0aec0a88b1f0266145c0db8523173a2d5c30e841b061e2c12025cb170016054415d8b19137a18e2018c8290f6d002e00580070249002e025800716422c7454d8031086e17e40038b2100161ddc3ba83ca80172c440258b1d147600c421b8b170efe2c7c09982bb000e2c8454d86f50c22002c28b85f903c21dac1ed8ae30e3a2c545338625061e261a025c007006210dc02589d3000e00c421b804b1642002c02b8b1705762c7c0998b0f1712145c54f871d0c3a0c5414b8a050bf20784117843f1056159c2ea8ae11269015e00388b500972c7c0188133000e10dc1ed859f00de2c5c20e841b0a420272005c031086e345458880071642369c58b8b1901e22a7c44d83b5137a015c15d8b21153e10dc58f871d02660ed43b581d1045e10fc11b87771632226c79682d1082e2e242108f4f08a2147430e8d2b062a0d2402c80c50d4a38e478c87d3001628445eb8ec9163210341f98917097602e40254057963a214c4218057099e2bd2025c43d00950316567898b140a0b2202bcb21018a015a078c0f116222c7451d8031086e2c5c58c889b0efe0aec4de863881e32c7c0188437162e106c20e8521000e04cc03783db0b3e027658b82bb0c7219c4379805b0fad015e5908a9b0bf100c60038125163e015c0038b21163a2a6c588898f147600c458b83db0daa1f742cf81e10eee1dd415d8133046e299c1e5851910760272062c7770d0902064c78ace80fb3c7c7a382590cd216f42b5832080df2c8456683da80af001c5908081134a269c02b8f4f1442045c58740578102001c5908057161e01bc5f34057818a38e40038b210102263c78c89a7134a01f42ed81c5024a2c7c099851708423cb47648e9f1a2a0b445888da716363a2c1fe8057161e2f9c47981170e1a259c33e8e4f114a174c34787c7092a13b421e847f0d26221c35486af064215ac3318f4712c20edc38f8a7b125628443e9878d01fd03160038b210102269c4d28891022e2c3a040c07d162e00d40038b21024a2c7c09982bb0a2e00c41ed859f159a18ec188872514ce2c9203ec031162e2c644de82bb0c7101be33e807c8097393474f804a80af0bf417d8b1d0dea2a6c2514031962e05a45888007164201bc54f8031163a1bd451d84231642263c14b8a0517e500c6003806f1642048c14b803100ae269404080c507fe292c58740c580820e3c36d88a5022e2c3a040c007164222d402b8125163e145c58b8167153e03c45b08007024a2c7c28b8b21152a19643bb8be7161d015e00388b5024a2c7c28b8b1702ce2c8454f80f102660a5c5b089d3140a0f6c38e863b045e0c5421f85d5161e24ec485882b018900c6003812500de2c8414b88b502462c4458c8081006226944798b0e8063226c58f8133000e2c8454f8b1716c205ac0b481d10e3a168c395822f0ee22a5458b8b61005a010401882f10fae015c3a8408187fe0b1a037cb1702d605a45888007164204a400381251e5a2c7c5908e8b16363a7c09181c51c722c5c0b48f4f1a2a0b445888da700de176c2108ec90102263c4d289a71e3204e40938e4f0d1e10f40a182ff077203fc7598693110e1aa435783210ad6198c7a38961076e1c7c53d892b142213b43e94143800e2c844d389a5024a2c7c28b8b1b05f60ff458b8b0f17ce) (q (ReplayFast.packedGroup 6 0x145878d3d09920df40d083870b862c84267874316221d7469f875507e618ec4b383a30bfa180417f81e101f61d0458d836b161903ee590863b161a121c14a80fb03760cf458e436b8b8618040f085c10b760a5412888f0800b170c590844f163a263c18a8d3d1a7e1d0c588875f09ee2c340fe829506d60a54590874316222cfc18786c903762b3422e800486d72c7c56483c903762a4c010836b180d11764b38b0e83770fcc59e8b3f0eae06ec3208b1b03c20bfc45e444f8b860fcc586844f062a2c843a18b111332074456483c905fe0cf4010854914e60762227cb1f061e07345d8433d87e60a5459f87f6801b003400a833c85031a84140444b8d421f0a224c963127510f621e8b0d1632226c1ac829512c62c3c1f282991626153c3bf8395057510f65898a3b161a2c64588843d052a226c1ac8395057510f60a88b128863226c1ac84d0814716e42df8b1b161a0ff4003829516a6022c0ef8a7510ea15f444d83ab0a82152c26887cd01b60f8c588835501460bd4593807307a22c7c41d850307bd10be1eb803310ee1f3a12bcb8d14f6095c4f0409389f2024a215c3530f95109602286d110a910761bf872112150f6e3968b1c822318341ed40a1963a0284088846c8837280458e419388fa35ec6b28bb9059e2d140c94205840a0f42209c6a10bed08d639a8234880b0bf440443f3800e2c32049ca3b160e024a1f7ce390bb6104434743858e46200413540f9870a2ce407c43ed852a2c4442a818e873f0744155412394223934495812314f60e7c3064193828e064a004c7670d5a09d4004832087d7008400e8b1d1e2e283c18d43e980fe00ca1f1c7cd00661c8c205827081c32f4406940df84fa038406f43e183a21e82122c8fb0489076e0ed899687b70cb423e42d596220a9c27c8b070d75086e2768711000e35920bcc157130504362bc82d481272c441af8353021a024c0bc821a8143026405043d98efa2c3a1e7c0b507890f0e4f285db17bd0eee2ed825a874f21043f84181963214940c0433795ba0cda1d2c5730cf6221c1db86a912c209fc14b88cb064105964f285db13c5006e4958b1f08423cb43a4801b02ca0cba00dc92b1d162c7c2108f2d0da6006a0dccadd14f60e9a00dc74904ba0a84443801b03720e920d7c4e915b500262b58297035e00221dacb1d132a1e2a062c7df13ce0312003c00716250ece03c82f10eb10ec656e8b8d074f221c38f83b7074b2c7c796842106350a8653d82a0865f2f7c13082df065d0e8e4d289a71442045a1cec12b15a5027e20184ef0b72027a1c8c00716250e0e44d835886573b2434786d3065508ee64c823a8657097438f832a82ef3a9c7448b1b1d9209745578887076e03544b087df0d5a3acc75a886f04fe24a40bb83208657221c195437795020d121bac6a110662c3a150c26113c60a82186c85906190a860d2832e82df259c150416192c622244a1893a80b33c5c4438b1d034a016475380d502de05844bd409d9642170c14a870703be02721b4c527093228721b0cb210afa077c541435b857e062a1a7c349069d027604e828086b31a845858b0e86af175c33d423b99522c3c4f38b7f0475038e68a82d116221c7c16f8eb31d6a21bc3a489250a92038a1a8c25712ad06be39b81af1e310b5e0a882d686531b4c3a4825d13c63a9c5578a9106510d3e3a483458c1a287a154c2a91e85095e333801b04ad069e0ef81a681b30edc3b380d8818b031475342df8e3e06942eb82de867708e40d28ea7069d03561db80d485372f7c71c8871048e0a6a19bc71f065d03562d380d48497393458c89e504950cce75389610fbe0b8a193c82917c60c9a195c6a9076e0caa197c887076e0c6a195c961064f09fc14b88cb06410b8e58e8f1709960b8a079c32717c63cac5f8842101e507165ef8263056e221c74586a90bae071214dc1a5076e098c7538887036e0a6a191cb1d1e2e132c4148be301e5035606a832316390ca63ef85a7064f1d9c3568275064215ac14b885f00110c962db8b6a86473c64173431f889a11942af42598bae096218dc961105203ca173cbe317e209fc173832082ef0e4c0bb40f19c9a03c2079c275052e03ca173c8cb052e00242108f2b0e6d0a6e4148be3053507ae0f582bb156d0b8e39b8f4305b71ab400482da84972f7c54e824a81b3169c06c42b797be278c13081a5056d0b7e74589e280c32c4c15d81eb163e145c2608aef0fae018216dc28d04da0c8216bc16b159e2c42130ce9f04c1036635680d8856f221c1db82b685a7258414b42c3962634ac16140d58ece1ab413f832111960a5c06a8008838b1c7c13f83b7038a0c82161c74307410ade4b0882905370a6c14b8c00856301442f741c592c205de14b88ca80b33a9c55783b712c2016413f832911960a5c004883f038a1cda0b6c891125901a60b6817700d1003e162800f16250abe5898bb90c5d0aa616d8f21067500267a4800885373d1c4d142979e8e0022149cf1f0ca50a467218a6a851b3d3c2f2427f9e9e28f213acf4f0d5d09b67a7835084c72a8c34b42618cea1a5a12ec43d0d2d096e551869284b319d434a424d93d2096a125c647136d091e3238e948473282474a4005800a2c4a0fac1f5163101be0378b20838308e40e0407d80fa2c7209cc1390ffd049e0938b2080f701ec587423b9722) (ReplayFast.packedGroup 6 0x14140e581ae81630a54174833f07d22efa031c399162e20ac15d83970af22c344aa809f052a077c435889b11de02c41c183e508962c7c16685bf0a861534099872b02e61c2c41d80e700c5099e133895e8323064458840f581ea0f5a1d9c097085d0e661cc8b16842b0ff41538214845b075c1c7838904590e8e061821287370bc42e24399961a077c4738b1285bb129c16e4397800e2c32129ca8704a50df6417889886df15e400381cf176225545214339800e2ec4291432380f20ecc202875885cb01e45c742d583aa2c3a160cb2106de0f22158c70d161d0a2e249872f00c5090635087cd162d08ee3268b36845b13541538ba31161085610a84e4843b01fc4b441d98032007c01088b0839f0a54231846705e21c8c536826a839b05a40b5815101022c420d0ca3b05a9012600483231e5900e601c804901b905d61e2843d02e9067658d835512fd00160028b12832304340bacb11163a1b741f64123963a211c116863281eb03d43324005961e2c34002808b1636048c58e874316221d7469f8d3d0eaa0674590843d034200842a482c1032100160ce8b2102462c7421e81cf033a2c8458681cd0afa1d0c58881a10042152469e8d3f0eba1d5459e81d9000a12c41ec82f507a100163a18b11034200842a4800512ea2c3a002cb3d1a7e34f43aa874316221d740028b0d033a2c840d080210a9207340e781d91d160fcc23e81750cce048c58e8a031e2e2cfc23f8e9f1a56359418b8f2d161e32a44b3867705320abc498890b0e6a326434c822f15da369c19682c91576052c42e8e4f06550816217866483b30fcc43a857d0042229444d82f5006a0d4c1fe866507a20d5425880ef020209ec03b8511079619cc1bf8bef1211073e0d087431622067459080210a92048c0e7819113622c3a0e7c43d16390736002874316220684010854902ea199c0ce8123163a280c78b8b3f167a11fc74f8d1505a234f469f875f1a560fcc6b2831709ee2c6c74483490d4a1cd40e6874316362c440d080210a9206444d88b0e839b2c64726889b164e0b946d38c991e5a32ac55d8a1102960caa0c8c2bb0342067459087431622048c58e8a3b0eba2cfc58f8aef0ede145c1878133161e10dc3628b6312ce0a6419c82790f0a06441e541a187e6067459087431622048c58e8a3b161a34f469f875d0eaa073436481a103be0a54534824111ba045453a82ff163608741b3845d08bd06861f981df163a061453488dd163e045417f8985044d0676586874316220fcc0d0800502462c744c78743162228ec586829506fa06743a18b11000a048c58e898f161a0a545dd8b0f1122259c456839e833b1d0c588800502462c744c78a3b161a0a540ce85a3137a0e7a0cec123163a263c1f98b0d052a1d0c588875d1a7e34f43aa8b0f03a206740e78167159a2c6c25888f115b2022c17a83fd040906763a18d151a56008459e8ca915020abc5888549161e19dc4b38005161a00d472783ef1c720fcc23e866702462c745018f17167e11fc74f8ec90eba359469f8d3d0eaa35ec0c987111256096c11d88870e3e0edc0ce82ad0e522f040ec82c11605076618d8f2b1e5a145c2238ac903f20e5c5878967167a2cfc3868117114a0ac40b8419d8576008459e8b0f12ce001458680350e862c442a48123163a263c51d875d1a7e34f43aa8b3f01022cd451688a503b20fac1608b1f16062bbc0b880b50a9a0674145437d9632168c4de839e834307340e881a0858319dc4d88447163612c4045857d05ea21a20eccf2b1e5a275c4ea81d884772f7c3a4823b13c1048e587874316220df40108549161a34f469f875f0eba1d5427b8b3f12ce19dc1cc8b191136048c1b3839b0ab211244ae8447062a167c4a28b1f0802148c1d18b208247001459f8d3f1a7a1d543a18b110eba2c341be80210a920e6458c889b07ca393433b896708d2199c59e847f1d3e3b2469583f31aca0c5c68a8b1b1d16022c2c682f905320ff46d387c50582003c1a48abb01de0404206844712121cd4347885d163e3cb42cf82c9097a2bb421b84191e321e5c19b8e3902450e8e20c84bc873300841cc867712ce0d9c1cd844712120c5458f859f0a46145c30e813287332c6c17c858d011619dc4b383fd0f8a0b040778101088e242458f859f13590df61f98b0d039a2ec21bcc96d0e1a24c21b5c891125a2c3a19ec6a107290ce669f84f70e862c4469e875f000a0b9458c851714762c3414a875d167e24c404886a10d322644421898b15da1dfc2288739072a275c309819f07310b9651d889b12da24c434e86990a9e024457684510e7229644ae8aa50845073e1b3816683772c7c28b868c83572c842fe888f0c760c3c58f41a1852a2cf459f8021176229a436488b1163a045417f8a3b131e089a084c2f907be0f7207dc2950576104c4984005800a2c3414a81d10f7d0016002889b161a0a5417281d10576104a002c74316221d7469f8d3d0eaa2c64002817b01f60c541bc85c3164213240b482bb067206ac259813507ee18b207dcb0d161e170c59080fb1636205c1f982951632132425f84d7099e2cfc31d83a303a21d5c2fe8b1d05fe2ed43fb40fb87e60a54002817b1632170c59084c9097e135c26785c10b76073c59e8b3f0c760e8c2fe860105fe078447882bb1162029c20981090bce1f82002c4d71632))) (q (q (ReplayFast.packedGroup 6 0x1d65898f2b163e0e640148b1b004a2c744c78a9914c22c340598f2b163e369c7648399161a0e5c14a800508fa35ec0148b1b004a2c744c78a9914c238e47448f171aca02d41c1843d1c9e32a42ed83ef17720b3c5a28a11125629ec05c808100522c6c0128b1d131e2a645308397161a345468b87bb158e14cc2a682fd045a074c03a40b9828e1c4447d874904b2278c4438357076e258417180d71a562a02059c0e716222b54695814c810300a458d8025163a263c54c8a61128e2c5c059889b01a22c4c695815d162e0e640128b1d131e00a458d8a990166034458982bb11362c6445088a3114a077c586840316820fe44a3859b0a2e061409984d906a602e43d7808102f62c3c49b86a10d32112c07381091622271c51d8b5c82bb2c7c795814d0d4224dc4b38b0e829b2c642ed80291d12393c71c8da7072e359418b8b45142224ac53d847d1af60e6458683ef000a3b2458d80251e2e039c1628d1517161c4447d874904b2278c4438357076e2584171834901ad042658f85bf0a9a12742d841079632176c7278e391aca2ee41678b45142224ac53d847d1af6051c38888fb0e92278c1ab83b712c22c341f78259110e2a0406b873705b63d0c16e865081cf0aec26240d79632176c7278e3908fa23ec3a489e31aca191443885d714dd0346566882f151502ce0148b1b128e159c58740939d3e175c4ef408194c218cc2c282fd041900a65868029072e2c3408a8875162d00a61fe8b1700520e640128b1d1532024c5888ac711ae3ad4586898f14c238e420882fd147616141cb8d651a2a0b44167808b0afa3c5c00281df052a225c4838ec90102229444d8b191c9e176c3e3868f1d3e0df46bd8b4508fa22345c088bd0f2a0d8c01d80b315921c246958b8b06921c444f380d11e562d2c4e6892716c9034607f89e11b4e24ac1dd87490c8a221c5ef82df0c920edc123833281672c3414a8b1f0b3a0c3c0be83550a4209ac1cf863d166a088c5b14081963a263c51d8873161a02043bd82aa81272c340148025163a263c54c8397162e21d408a8a6107fa10c458c81df054e022c2be888d01262c341cb8b17008a10c458c857d0116078c15388a5079e175407040938166024c3cf4075878a272a031c097154d00a658683fd161e018c58c896d113600a41cb8b0d011615f458b88ad03be0a5448380d680c72c341fe8b0d072e15f40148b1703be0a54045890701ea0f5c43b827100820e5c58b81df0afa2c3414a808b00520f5c43b890710a2199443a80f504e210bc0688521007a01cc03a8b13057606ca014cb17075a2c342ad80790aa22c4c3eb8587057500961cb8b0d00c62c6c0458b1703be0a545a981db0052009435080e70aa21f0c58940e780c619c458640d79636022c1024029961a2c5c14a81df1636022c33883fd05f60b942a883550f8a148444e803b005223b406e402580c62c6c1cb8b0d01162c5c14a81db16a6077c2bc88911026039c29080d30066035c032827101ea23dc012835481cf2c6c586807905e61992031c063161d028614a81df0af20282065c7c3162502860508a41012d02c617e846709c5018e0318b1280db20a40368293052e3d0c136828d064101ae14a8b11031e041c0c8810d09e205741e2836e80c72c5c586829503be1af415d80b100c605ac1cf8587178202dc1c1854d163227dc29083cf0ff20004178831315920532031c39707322c5c40b8b0d0d7a027c14a857912ce01ac415889b07ca0b1c0318187059a2b340b3840f090901ae58c8035019601ac2df854d010227dc452836f039e042427484610f8e0fe410c406b962e205c4b38397016215e458680cb0a9a27dc07388a5079e0f14498807f0a5601ac115889681cf2c5c1cb881712ce032c2a689f70b7e2c345d8857912aa0d4c01a80b10212010407386db00fe20d43fc8bbf00d62b24178831314f1042658b8397102e259c065854d13ee150c5868bb10af225541a9803501620a540ef87f7141a2ed417b82ed133223a4135852103ca14ac229843f083a0dec48c818881970e5c58b8b0d176215e44aa8353006a02c415d829503be18c4143844b016a058c41a87d7078a163c36d82ed0fe502c658b82bb161a154403c85570c6227dc290406b9e322c5c76488171c722c342088da7072e359464c82c5059e2d14508876d0bae3a7c2bc8955176215fc0318e4f1256096c4438b1906a635ec4b382bb08fa027c14a81df0d42112c19e84c50b7e150c2a8854d02c6345410d88fb0e922f7c38f83b701622294035857901160ff417d8a75165206bc11e810880d73a244f18ea70fbe2f8c5f881cb0082013436d80e700fe032c3eb806b05e2188c2f5819b0ec9072e71c839708fa00141cc8b0d043623ec3a4857912aa2ec42bf89e31d4e1f7c04f829503be35943fb8469176a0bb414b84e9177e09b403f83211a56271465482a9051902c658b8ec90732205c2eb8e9f072e15e45868955176215fc6d38d65058a0b3c5a28a111c72018c727892b08fa00146bd82bb0d42131468a821b11f61d245ef871f076e20ac14a833d02c6077c225854d0aa23c64208876d04b6221c58c8967139224f427c80b1163e3cac4d889611a560e4c14b8bf1069209b4322832110e20a3411c88f481cf2ec42bc895506a6010436d83f9013e0a540ef8897042608f412180a7078e) (ReplayFast.packedGroup 6 0x36601280d881ab009406a41e3804a0c7a0f0c02504fd077601282e683a7009414d41cb804a0c9a0dfc1f11641059e0b38b20824b009409241b3979e2c820d0c81d1641067e0128b5a83372d1c5904197804a2d220c7c02514bd06260128438830f2c8c590417d96622c820bcc0250ded05d65638b2082e700941a6415f93522c820aec8c916410566012859082af00942b0414f88f62c820a6c4591641041e01283f481fb00942b240d7934a2c82068c98f164103165498b20817300942af4081934e2c8203ac9e3012501b61628b45059e0fcc6b2403f961a001c58e81dd0cd500a609985170fee1c04010815e804b2c340128295162d009658b8b0d00ea0454040889b1632009458e803f0dd60f2c13c802900da2c4a052c2d117161c447648e9f0bae0d24062406d963e00d42a340299d9200141cc808111362c640368e4f07de009458e898f00522c6c54c85db174201d401f86eb079609e40688d7b114a38e47448f17072e35945898d2b05760c5c5a28da7014a2844299892b0f760a1c53d8d15131a1f5c654814715021c441a2864501ae1d24192887104b20d5c11d888717c60b8c7958b4b064502961cc8025163a263c040889b16322c341cb8075022a2e843d584c7047e0d4c109803f16260aec37583cb04f222940368a3b014a2c3c03a8025163a263c0148b1b153200fc37889490d86020444d8b190bb63a24727806d1c720e5c0688d651a560c5c5a28da7142224ac53d8115161a2e84263823f16260aec76487ab07de1bac1e58279114a3c5c2a8854d0bae15cc64c888701723cac07e8133177e07d45f640b99d920e640128b1d131e00a458d8a9911362c642ed8e891c9e01b471c839701a235946958317168a369c508892b14f611f46bd800f0e2223ec3a489e306ae0edc0028f1712c20b8c57480d6814b2c645868285050e23ac06180c102d61f5c4cf8b35014a2b2a040cb0d004a2c7403a803f0dd604541cb8b0f010214cc0f281170732009458e898f00522c6c54c803f162e28ec5898b0d087a00d45178075022a000442186fb04d620144e180fd163d02061cc8025163a263c01f8b1703be28ec5138b0f055a0a0441c406d80522c6c44889f5161d00fe1cc8025163a263c03a811516222c34153803f0a3a020444d806c81032c345178a2502ae200a036c0291636009458e8a9900da02043f78b1e81032c6401f8517162500fe0148b1b004a2c7454c898f00da2a2c01f8b0d072e2c441538075022a075c3d5859f008a0204452889b163202e417e8107163e05345868b11161e259c41a86a1162e039c589414d86c60d4c116812b0a6214ec29c848900fe1d640a7891c820f00a458d8025163a2a6403687ee817300a458d8025163a2a6403687ef0102226c58c88a500522c6c0128b1d1532263c0368a8b161a0e5c58882a700ea04540eb87ab0b3e2c7c05c820b0c0e0534040839707322c3458882a700522c6c0128b1d1532263c0368a8b11362c6405c86071d923cb458f803f00ea045456681d70f56167c7448f170a7201e459f8c991a2e369c5878ca91a56041a0a6c21303ca2d9c47f823f029a01e40b886c5009e2c4a0a6c00306cd02e60128b1d161a01d408a81a1162502061cc8025163a263c5868b1100ea04540408157144e06845894081961a00a458d8025163a2a644c7806d15160e5c58882a700ea04540eb87ab0b3e01140cb8b130d721fbc03a8b0d022a2c4c0eb8b1f03de04cc41d84330a9a227201fc399161a0e5c58882a700ea04540eb87ab004a2c740148b1b1532263c448882712fa28e44248179100e27741098b130a3a270401f8539130101b61cb8075004a2c740148b1b03f601b44a183db0a1607dc18281b10dfa147c181406d962e009458e843d161e3b241cc8b0d072e2c441538075022a078404087ab08fa359468b82d1059e2d146bd8e39082207ec53e802916363a240128b1d1e2e176c2eb896704360cb43b68da711f62e3405c85731c9e221c3a489e306ae0edc74f873b1d4e20fc3ef806d0c9e192c43881bf12ad02e644d865f11e5020658980291636009458e8b17131e2a640688b0d00ea07ec5888045022a2c3c4e48109087a020407e8bbf0002045a040cb1d163e20ac35b820680eb009458e802916362a641cc898f161a01d45668a8b0f061e040a68b11008a00a458d8025163a263c54c807501a22c3c04086a1107102061cc80291636009458e8075162e2c34040898f15322b34545878101a207845898109087a29843c1814d032a0b5c14a8af50fca0e542a680b9162227bc0cf841481730d4c0ba80b906c5053658e898f14760ed45f94109852a01fc05a80d280eb01d458b4079963e1e5439f839d091501d61cc8b0d052a075c04080291636009458e898f1532298403a8b13057606140b98109162601d4586807901cd04265888a3b158e161417e810903ae166c15d84d902e604cc0c28b0d016e02d421e86c50a2e0d4c0a6804109aa1e54573414d86c6229422889c700c104263e18639073e153416b898d0b462cd445289c716321f1c4c040b986be02ce17e8aa080f32c3458780b7016a1b140128b1d087a1a842cd839703ae02040148b1b131e2a64530804502b214841e280790eb20bac17e84e109f20d7c1c7838b071a08b42ba856f15d61364047835312ce017c0428afd126d)) (q (ReplayFast.packedGroup 6 0x2734482404b85a2359416780051a562e2c39a8a110472393c2df857d161a022c106829503be35ec0cb847d0a5a05e4025871119523c5c21a88fb150214845448645073e3a7c4f283f103a5032e5c383af0e5205bc58740b99b4e017c68a82d1163607846b282cf162e00145888d2b17161cd45088a3b130a063411c8e4f16322c4c26580590b7e15f4586808b1d92083414a81df07560eb474f87d7161e32a44b38a81068a2a24065805f162228ec58d8985031a369c68a82d103c235941678b17000a34ac5c582391d3e3a2c727873514222c4c0ef8b0d075a0eac6548a81068a1b4c12e8b190a2e132c02c85b90b7e15f4045829514ea3b24106831513ae1e4c2288e39114a176c01a82510e920b9c15982df13c63c5c02683b706823a9c23f80b881972e64322852d0576012c4f2833d0ede179c1738f1703a5016602f8d1505a22c6c0f08d65059e2c5c0028da7161a34ac5c587351422016479582a907562c4c0e040599636017c02c8b0d01162c5c14a81df04b2076c0f18355016e1f0c589405983c2359468a82d1059e19e458b81df1b4e0b6402c80cb0e99016658b8f171a56017c0ef81e10196393c21e8e9f1aca3b240028da71a2a3a2c2ed8ca9028e01646d381e11aca2c5c002805f1a2a0b445c58a81068a3a2c0788b1b03c235946d38b17000a017c68a82d1059e19e416c8b0d041a3a2c09281e11aca2c5c10680051b4e3acc75a83e70a4e32641d4412583de3cf479f881f0a4e32641d4405995020d14369825d00b1032e58689bd0195041e21b898502f22c7a082c14905c9017e02f84d11635023e50a8b1680bf017c58786a11065017e58d805f163226f4268405f962e2c6c58683fd008a086c5b68205024a05fc35a8b1d01a205c4153808b020a0bbc1ae89cb0fd21f1c27a8353071604b414384d515d623c42cf808f00be20f2082cb0d040a041c58d817f031e0ff4022821b16da041458b412d9636022c0fa87dd11e20bfc5bb410596262efc15d8105025a25044d0421b831e041c586820502fe2c6c15388a5078a2ecc58b8b13161e0b1c15d83351071063e5868b1b07fa01140098b1682ff2c5c0e84171963609b458b4125961a081458d85d900222c5c29084d0820f2c4c0a88b16809f0bfc55a4023963200840118b1f15de166c1878517026610dc20c81710c3a2c7402784a514762c0c2c28279127102e63ef81ca815f28a45058aa908dd02ae0eb8bcc814b38e443882471d4e1a0c1db8961006206dc39b403f963a1a1c01f8bbe81430fcc0eb80af01722c340528a5512c6226c58b80e70f860a5415d803506621a840bf87bb0b0e1ecc588816b0b422c740508579031e0a0408382f106a602ac29b87c7059623ac48c821308a6276a052ce4f01722c342eb80af1d3e3b242ed83f303ae11f46bd8b171b4e039c3e18295006a2c3c65480170d421eec52e81591a2a38e41f78e89014a064c10d8add1e5624ac47d8bcb024a1d2438f8b1d1e2e278c1db83410996024c0e540b983ae239c58640a586d6393c2eb8e9f07e6176c71c83ef014a075c586857d01720eac07340a59d122b7412b8d15048236940028d2b0149095e58682a70f7502966b282d1059e2d142eb8e9f1d9211f46bd8349014a2e2c08889e701aa1c4449582570e3d0906764847d1af6175c74f8d6505a20b3c5a28a11125629ec38f80d50126278c3a488fb09da1c42057cb0d03ae02bc26080e68383075c073cb170f860aec05a8884815f2c7c0928b1d087a2c5a032cb0d162e21ac350806501ce326415c81df16261f0c2e18ca9015d039e58b83fd06e1019658b800703be1a8464c82f70b862c4c44d82b9161a0a544b9851d163e32a4057808b0afa08340328bd1006609c441d812f04820b32057cda7162e001c6b282431a56003c39a8a1115762c4c44d8ec9000a3a7c5868f2d16363a242eb8161089238e44a2876d15ba02bc36585af03822e3438f80d501260c941d08d1501cd02be52c8a51063202bc20642f7962e077c586844b16250ae658b8b1f087e1a040f58b1284eb1a6c58d4269847a0ae2133c677161d09961d983d2840709941348266833b1a1c20b8202821302d400a863c8023004400b819c80270424586400d8026003458b420d852a001c5a941e187222c320e2c20d03c209d2012c32f004a071215bc00707c50a861508025056d08b61168b0c85d7109458641cf800e073a091c12316350b9e0038384813b2c5c012809c81e707740794043800e010a025c00700950b960fa85a881cf039c58b42e387c22c5a16bc16905ad0b760e887be82b707d40ad42db83a21c6a0e0c1c11625043e003810e85a7166c38e8b20859b0094538429d8b360a72163c57d0a7a2c820edc00703b50aa60128360834f001c0d3418583be061214dc00711290a4e0038896851b077c01283be850f001c418424b800e1e6a0b2c3c3049503c60b280f08503001c5d8427f800e29a2136c007149109660038874816720b405983628487001c6b282c5059d04466b2811084732aec3a6422d963e0ce450d422b925607de3548a7b03c21c7c19083b705a607da111c6a903c20a5c106c1f70641081e69583f31aca0c5a003c007161908160038b0c83ef15ac01288ca839b0734590415b82b62c820facacd164107c601283a482ef00940bb4059804a01620f7c0250655) (ReplayFast.packedGroup 6 0x39342bc8d651d9210844988449081613b42bf8735046a2844495802d110e02ec796822312c20edc38f8a7b01723a240458b7281772c644b18ad510ce26744e881810386240a05cc4ed072e15e46b28a7b17be3a2425d874906aa006c44582d4814f10f458b408981920e8a041c8a50a2a0f12040c749004901c658686bd1639017e2e182da80973a9c0db403797be0b7a016c25b04c6175c5f0401b9af62eda008c20707e6359402f8d15006e2c640168b1d0096004427687351a560d2474f8e391622061c7648e4d1e322c5c6d38005046a28441a2801a809700dc58c801100be2c4405c808101ae23cc5874011962e00b458e8b1b161a0964085867100220d5429087cc806f00b458e8b0d16360814045858d00960ff417d87c5006e00440418071162e077c14a803910ee0b9c1e2842a80e300dc5868b1b041a2c5a01bc205005a2c745868b1b006e27cc0e88b16806f00dc0e88b16806f2c5c587805f040a00b458e8b0d00962c6c17d83fd006e1f1c23f81af01123a7c3e28e390822176c68a82d11aca0b3c2c6808b1e323a2c14a829b10ee018c764813d06a62db43f0827507ce13bc0b38d7b168a11f40538aeb00e2369c4de80bd142232a472780bb193232ec49585d115ba052c53d81b912ae221c38f8871064a0edc0d480f280e3012c58d8b0d07fa1f8427c802d163a0bec3e280ef052a0e7c47485a3070e0504318403780be2c440168b1d161a012c74f8b1b07fa0bec3e28e390822176c68a858d01163a2c45280710196017c1028b0d005a2c740258ec90662229474f8b1b07fa0bec3e28e39082234541688d65059e16340458f191d1600dc5878967115a2c5c6d3829509da00cc15b873508fe0f9c5088167029e1db46bd8bb7076100de587805f16220814586802d163a012c7648089114a114474f8b1b07fa0bec3e28e39082234541688d65059e163478c8e8b022e259c41587d904f601bc58b8da7078a004c6bd8b45052a2844276804108fa22c4388876d08fe23ec1f380370761032e58f8f2b030e02ec6958b0f030e393c76482d1040a35941678b0d10721a8458b8da7000a0a54276834900661cd4088834508fe0ca2038cb0d00e20a6c58b4089961a2c5c0168437163a2c6c2c6804b11522c7c09080d701022c4c14082fb07fa06ec13887c70562229441c8b0e8097017c5888205161a2c6c045802d163a22445898089162e0a540e889f305760a0405c843711522c7c0dd8517026609c41ba802b009502e658b8b0d052a2eec1ba839e81132c4c58b802d163a2c3401a8088809701640704039852a076a016c02d0096034402f8b11161a2c5c14a8375073e2eea016c02d162d00de4eb817c805b02e458c85db161a393c1f78e3916360fcc0458d65040e34ac02580d100be34541688e8b000a0a545c58735005a369c5088ec9161e32a449586a1150229ec1a2874904c2278c0d283b70b4e00dc0ed8049035220e443881070c8900de0258b0d005a3b2474580b91632176c71c8e4f1b4e0fcc6b280051a56017c68a82d1171632a454083450e92278c1038735142224ac53d8b1b034a0edc1f782610b4e074405a829507fa2c4429083c500020bbc3e3803701a204140838684806f191401b887103520122016c05f162228ec06582ad009603443f38ec9162607344528b35145a2d840b18b0d052a2c6c1fe80b91632022c071800300721f1c020804d01ea0bbc41280dd056605ec13c802d062a04d4099814d163e270453b40e383a22c4c02581cd1142017c5888a3b055a03443f388a5166a2d8410383f31aca34ac68a82d1000a2e2c39a80b916322c3414a85db1636393c1f78e3901163a2c23e80f11d3e25ac6bd8711065a24ac53d8da704ba23ec0718749076e278c2d38ea7006e01243ef8eb308fe0ee404b40f183a22c3414a8b1b07fa03c2083c8a1020a056a01bc08b0b1a234c230803681eb2c6401c838081e32c3458d8b1307e6022c0258b2f05fe1904447859f03662c7c099866081972c3414a8b1303a20aec14440b980be2c440258a3b01a22c3458b82950b4626f41cf40a394aa1682039c1d70afa10dc4c28107075a018202cc967161d012e5868b1b162e07840ef8295011615f402c804b163e01cc58983fd00220f5407a8063014609bc13b8521087a01345cb40a39636078458b81df00e615f4586808b07fa0a541324073963615f4586808b162e0a541d583ad087a01cc78b82e716262c3401a8b1680e72c4c58b8b1b075a10f42ed80590a82152c1d5804b163e16e42df805f1a2a0b440f08d65059e2c3414a81df14ea09641068da70a2e2efc13d8073161e32a4240873f028e0c5409d83690e6a2aec50880a3195232640a540a38172016458b89bd014502e63458e4f017238e40b78991074d02e674f804b1e5a2c6c7648b0d162e0834745892b14f609743a482a113c60b7c3a28ea7175a0352025c05f1a2a0b440f08d65059e2c3458b8ec9000a369c5888a3b1d16132c4c2818d162634ac58c8e4f17161cd411c8a110096032c71c85db006a24ac0448f1705421d241a4834481132c6c0458b17052a076c1aa867080973cac05c805f162228ec58d8985031a132c02c81e10afa2c340458b1704b20454764820d052a077c6d38d1507fa02241ea80f50cca09c417e8b0f000619c4008804b12ce3cac42d86130962)))) (q (q (ReplayFast.packedGroup 6 0x3a2402d80630176032427880d51a2a0d3c03a406b9626015c58b81df0896170c009869d00021a642a78b1f0d7a1adc34240679626004c58f8ad50d79015e02b896d113624c202bcb17052a2c4c1cb857900022c6402b8429084e11340f28bbe80af2c640538b1700ae16e42df80011626004c58f8985052a077c1cb85790e0227dc140893300d600d405c8a3b039e259c49880e1114a028c3e3836f010e06bc03f88eb0156115410c8bbf05560c2c238811b0a1e03e202bc0a7162e0a540ef8b1300263cac58f8da70002015c1cb8579040e34ac6b28ec90f8610f405a80b71952163c04082af1d3e3a2439a8abb0bae259c52e81b5142224dc64c8e390eda25142ed809f01422b742ef806703aa393c03189150192036403a8749048a08bc0b9819f0345029e0538001087a2c5a053cb1302862c5a04ec76d0d3e02ea03ac0751635010e74f804281030e5c045899702b1018e58c8e4f006d017e76480bd110e2e34008822312c203241db404b928e250c09c404385be051438f4039848e012a01bce3914fd00366b283450e9205941a88036800300041cb8b1d161a064458b4001962600045868b1700bd0006006800115aa266c4ce88f3161d000600680011d3e3a245868f19163a0e5c6b28b191c9e176c01c8b19163a2c5c0a18b128073004c58b8da71e562c4c6958207000a029c01a8e3907de010c68a82d106922e2c126860d01fe0d14369874913c605da006cb1f16262c740098b0d162e170c0b4800d033900060868b0d072e042c58e85791e3235947648b171b4e00140ef8259041a1ccc68a82d1059e02740098b1f1e562c4c6958b8b0e6a2aec508810f0f860dac71c83fd05f61db400084370882152c56a8f3d15fe393c2bf8e9f0692018a000cb1d162e2c34087808b007200043e683548003000458e8b0d162e2c4c04580390af20a4c0ab8081163a02740098b1f11362b544ce899b0221020658c8bbf006a04241144063868a0202000cb1d013a004c58f810d162e0e5c58681df06d60bec1fe808b0072042c2bc800107562484089801500c5044e58c889b15aa2674088c379161d043e58e8b0d072e022c58b803903be043408585790a4202d4587842707560bcc0b6838316320ff44908063878a0bb43e38062813b2c74586808b162e00e42bc841f051a02741d58520821b2c340458b1d0022107c58b809d0b86077c01c80b702b1042e5868295162d041658e8f170996020207acd2b055e2c4468b80f481d3011407481bc81fb393c04640f5962634ac3a1837681e3137c5da40ef82522c7a071c0111d3e175c19b40e18022251c49b40dd9d92004474f85d715ba08c444381f681af259c58740cf8bae15ca040ca89010103262eb85b2817b2e342b940bb9d3e00b2046c74913c61b4c0f84089876e072a032c5450021016e1e2839b177d010e58e8007021a010a01ec5d70ae5004e00981df162d00a62cf8af280272c5c1cb8b0d052a1064009803d0af2166c0148b12807f00442eb8e9f1d922e3438f83b71052072c0e28093052e278c4b087491e5a206c7274013962e369c1cb8d6519522ee4167801119322c3401e84190af2022405c805b08363c642ed85d71d3e3b2400e80410a4e07a439a8a1100262294448889b0db638e4727823907fa24ac744802d14f6221c38f83b703ba024c4f187491626052c36e803e80272c3c00983ff0acd004e0088b0f161a106402d841b00ca1a8458b804112ce00f42bc80890172027c14a8013051611b408583c5149a1b6a032c011161e2c3420c8b170082259c01e8579011202e452e893707fe1b6c452893080b72c5c02d8891072e00f458684190af2022405c859b03be0a5445280650db601040148b128113077c2df859701f901961cb8579161a2c5c14a81df00b6229444880870426023442781e5161e226c450803d002210641ff80890a02292c48c827b1626145c01a80c900ca073c188804d0a460a1417489db0a82033a05cc09f0af2094412589ff0525028e0ef82950af22dcc10981cf03d9019628b81830191016e58b81df161a0a5405d803d072e15e420c80bd07fe035c589868700b600f45868011017a0ffc06b8b130d7a16b420c80b90cb601944b18b0d0d7a0b245878699126101960518b0f01ba167c0328a2881bb2c3c46688b3145102e674f803d0bb602ec71c8b0d0822369c1cb8d65002202f416282cf1a56003c39a8a110eda00141ff80d701ba34541a483450d3e00b458980350d0e1af42eb8ec90842393c05c80350d0e15e474484bb06aa222c0ea8b0e817302e43a4871f13c60edc049863f0696071414b87671e5a26145878b9913ae114202dc1eb0b3605e402d8bf90051037622d8579022613c40d3847481af0e5c5868295007a15e4178846703ca032458940cb92ce1c3449840c98d0e2efa05ec567161d01d67448074817700444a18567161d029e1b58010807b004458c816116320e0c58b8b0d014e0a5458c889b08920ffc05d8d15008a1b7408984f1021e0bac313803d033102ee58b8b0d072e029c0c88b19113600444b1893101763cb420c841b03be0a542bc840b0afe090c2eb8e9f1e32369c71c8e4d1aca3b2421080bd0f9a13b47448735046a2b745088887045502f658b81df04862c644b180110bae3a7c5868397014e064420c841b1e320a546d38e391136) (q (ReplayFast.packedGroup 6 0x5f203ac001079101ce00085c680d300042fc40678002154a030c00115c5017e000817480bb00043ab405b8002151202bc0010af50136000815e807f00040ae403980021ac201ac0010e3100a60008640804f00045a740238002034200ec0010189006600083bc802b17f4000400d8e9224ac74f800d0085004e324803880032c5c009843d0001004e64c8b13162e00745868013162232a40ca8d170b7216fc6d3839700322c7c28b8015058632f465d80ed0a4e03ac187831d16c604ca00ac0191e5a369c1cb8d65040e2c5c00e85c300521cd45088abb002632a407a868b161e176c00a8e8916363b241488a7b019e259c5268e39064a069404980d4803300042658da7072e35941038b17003a170c014873514222aec0098ca901ea1a2c58780230bb600547448b1b1d92175c4b38a4d1c720064000898516262c440a88b0d052a226c1c18449031a0ffc27c86428033393c3a489e30126009a009c029002a2c6c6d380130032095401f8b0f1952326412283971aca1c4411780351af500fe00a8b1b0bae2c5c00e85c300320dac000898515aa393c1f78e390996176c6d383971aca081c014873514223a24764874913c6024c013403580d21b0a014cb17000a34ac1628b8a804f38e40098f171d92018c05e81a5110e022200ccda7072e35941038d2b19520abc39a8a1115762c3c7968b1f0bb62c5c00e85c3161a0a542dc85bf002a3a2458d80131e2e2c4c0008ec90bae259c14c8a4d193238e43b6802710da1f240c2822f11f600640468e4f1136196c0484027872e35941038da71a5632a41578abb0e6a284458b801d0b86005458d8b0f12ce293471c876d1932175c7968b1f0046176c74480131e2e3b24013896705323cb42ed80131e2e000421b89931322153c525870d012209e433e893f128a2864030860301ba0b842fa88de804f009c6958ca9055e2c4c58f8517162e2c340028da7072e35941a283490b5e345465e8cbb057604cc2cd8b3b02a201142d5808f01d202fc5c980cc804f009c727808d1626145c000883f141e245c133838f009a2b044854019810a00644b38001179221e406f82a501b61a8449b820300f625141b940278002226c32d83e50d09008e58b801d114a008c0138b0f0b862c3414a800112ce24c414c869915da0e7a013c0151636175c6d383971aca081c6958b17000a2c4c01182c517161cd45088abb0bb600742e18b0d1d122c4468b8151008a0d2458783450d16020c2e486b3163e3cac00089850996004c78b8ec909f20d1c0c68e3901f9008e45286a11262259c587401d961a000458b81df16261f0c21e85db016e02d400a8b1b003a1b140508023162e077c5868b1311cd008e6d38b1703be2c4c3e18ca9161e1a8458d896714ba24dc71c802300263c5c7648b1b0bae3a2474f83971aca081c69582af15761cd4508876d15ba221c34080010996261456b8b99088e00fc4e688d1119e201407a402380022c5c0ef8b13087a1304073401d803a2c3458b8b13052a1eea00ec3971aca081c6d38d2b161a2c5c0ef8b130f8632a41578abb0e6a2844350801516362c3c52e8e390eda175c0008b1f09963cac744800500263c5c68a8349068a017c4734015961a00545898b1703be239a00ac05b0bb60e5c2be8b1703be00146d38013040e34ac5898d651d922c34008808b052a09641fe8293006a00a421b8077004e0a1416285bf0b72019c5c5805704a2393c11c8735114a22445088e3900ba29cc0148437162e2c3402d8011004e015c033825900ee15f40458b13006a0d54084843f002a224445283fd00e600745b682f5008a0f7448c8b1106fe008a039c3fd041a0a54045857d056d01765df86c501522c7c79589cb1a2a3a7c08283490689009e589803504b201dc1aa8437022a0ff41068295072e15f40ef801300021a8405a80270a4202a40568b0f15fe16b41a98873118e144449b402980222c3402d8b1703be2c4c03a800100ba264c4c88029114a032c587402980020174539808100b62c4c000805d130a2c7c28b8b170afa2c3404582930b7216fc1288a73002216744c8899300e609e433f8bbf025e2c3c52588d50ff600a448540818a9e0a6458740758f86062405086a10b3e2c3c0ea896711aa24da02ec57d161a022c58b82930b72016c2df825107fa000402b88a5112201ac02b8891114a2c5c02d8b13161a00d41cb857d01160a4c1fe820d052a077c02e816306aa0b3411481090fae0bbc0a98aff0f7901761cb857d161a2c5c02d8b13006a015c009801104b2045443981df161e01741e5827b06aa224445283fd041a0a5403a82ef02a61f1c45e4075962e016c589803504d62f02035c4f9160e0d7a02ec8a102aa292a02bcb1700b62c4c00082d700ae2c4c586803507fa0a5400883970afa077c00084f9147616b458884070d660bd417783c10d722efc02e810880cf2c341fe8b17052a022c000889b0706019c44d8001132626441bc8b0e80cf034c583805680b72c5c21e800080af2c5c5868259022a004400988730ace2c3a009cb171626015c00981430021015e000843d162d004e5868b0f072e15e41038d2b162600046b28ec900ae1a6434e8b171b4e00140ef8295001e112c39a85c30b7e2844009854f1e56019c58c8e4f0472176c05c816d1c7224ac03588a50796021c13d825903ca) (ReplayFast.packedGroup 6 0x3405e80ab00b6034c17f8b1b002208fc5c08015002d00365868009163a228c0018027079622840378891163e3cb400683fd07fe2c6c041801903f6048c5868f171d922c6472783ef1d3e0ff47448b1b0bae2b7444383f908062c5c0038d65052a369c5878ca912ce20d464c86a100da284401b80c9076e007c049874b00362c4c0f482e3014e27f200fcb0d1e2e258458b81d1052a012439b841300620ad415e8592801b002458e88a30006009c450806f16322c5c00f838f071213540698b19162e167c1c78b1f03a2003458b82bb1625003626c800d06a5007e5868009163a000c1e588a311222c644528b17000e074414a806b003e2c3458e806b004e028458c8b170106017400c81ff03f6167c1008611044e0bf43e3836506c6272c023860f04be0824006879500f2281c25c8457145a298c0f3401f9636004404580150fc217141af82fd0082011426a8b11009e085a00bcb0d07fa1f843fa4015961a2c5c14a84bf05ba2c4a006c1d100422c4c15d808c80132c344518003004e228403788911632229458b800703a20a5400a800d16363a2400b8b0f1952259c00f8b0d1c9e2c646d38b17000e35945dc82cf168a284401b80c907de3a7c2eb8add07fe20d476486a1076e18fc00480930e96006c5898147057634540a8863880132c3479681d1052a001c3b3800900fa137c00c80290b89007e068801f00fe2ed43468443088a084a014c4630161007e586800703a20a5436d80d10082087200ec4f30db5005e5868b17000e074405582ff0e02016c78c8b191c9e0fbc74f85d715ba001c6b28da7161e32a45dc82cf168a284401b80c90682005c5868967162e0a0414a804b126e1a841718b12802f34ac157801b0e963a9c54880f31d92024a006cb0d162e2c64013806f002a0a046bd8e4f07de38e42ed8e9f000e35940e88295000a369c1fe86b5129a163417d89b913e62c4468a80110f8e0d9404388b105920b442348445108a3c64167868d168a02ac6958a1111b632a453982af150224ac03d801b13ce1914006802d13ae1d240b2887106823cac19d80a28007000c34c8b0e80070554450800307fe292c5874003961a033c05b8b19162e001c0e8829500060e3c1c484d5002a2c7406c80cf1632000c1c7838909aa005c58b82bb1625005e0308b12802b2c341c58389071a0e3c00381d1052a0a043fb835305fe16242c1801500ea2bac2cf84d9163d000e58680cf016e224458c88a5162e001c0e88295000602f4033808503920bfc3fd81d9002e1c0409c8011161e23444b38936802f2c3445280bd00ce07243fd808505fe055444888a1162e074414a8007163a016c035801d007e2c6c0088115042a288c58789670b4a087c55c8051042217bc10781f90492292c4a7895312b210242b1853f1022125c0444003961a09e458c8b1703a20a5458f80d1163a005c0018019007e004403b84cf09a610b41274003961a2c5c58c827901a22c740358f2d163e0a740148069039200bc17e80a909c2045413f801f00820d7c06b8002803f2c7c00f80c702662c4a00fc4d504e22c34587896705fa2c7413c8b1703a2007c09584d904660afc04a818b013600ec18384f9160e20b4180403b961a2c7458b81d1052a001c06c8b0d162e074414a800700d2181c10584e1039206c4112811504e621344c4402f961a3c5c71c84111632176c7278b17000e35940e88da70f8e0d941b189cb097200ec68a8b0f195200440a3819312ce006c495809d0e922f7c0218341005e029c76483b6805f00bc14784d90dc20afc02888f901b60aca017cb0d04f22c5c0e8827104fe01dc13581190306047c02880550422014c15f808c802f2c5c58c827901a22c7458f8017061e286c08080f7009a02b45894017962e2c6413c80d1163a2c7c0178b0d163a2c7c13c8b19162e001c0e882950082011401d8b0709aa034c2cf8099116209c458782ff04fa09fc4b3867d022a184406a80170622060c08c809f150a014a06ac26b02620d6c410402f86c60d7c17e84f901aa035c0018019005e0042035c06b1619036e18a890a809b2c3417f804d00320f42001cb0d000613e417e8b17000e074414a80690c0e082c27081c90362045411282731312022c10983cd005e004206cc2ff009a085a06acb0d163a2c5c00381d1052a13540698099116209c417f8a3104fd0266586859f163e2c5c0e88295000e0a3c0958237091212041198b0f057e026418a843f12ce213448588f91635034e58681d1052a001c478805d163503465868b1f03a20a5400382810f961b6c37280410d1a1fdc18682ff0539033e58c84370172008c58e80cf144200440aa88a101a2251c5258b0e81a32c3458b82811632224445286db008208b418683150b3e169458740cf961a2c5c140838f045a0c3418a859f0b4a2c3a01ac0350021032e5868403019503363f18b0c8197162414f40c5961a0a8c0e380e504d1000600080e280cb000403240a580020292024c001009102fe000819a817b00041b640b9800222a205bc001020d02d600081cc815b00040d540ab80020b02004c0010011029e00083ea8147000418d40a1800207f204fc001037d01f6000807c812300040b3406f800201ba047c001024d00c60008030811b00040d9408980020682042c00116e9020e000846a810300040c3407b8002))) (q (q (ReplayFast.packedGroup 5 0x2d14508847d1aca35ec2e78343000a34ac4bc8d1505a22e2c00d868b002e393c54480bb1d3e2c4c00182bb0022005431c80b51e320d2432289e502ca010c1a08ec9149a02941db8e391e5a004c0794019961a2c5c14a808b002a000c02c8bd10065005e5868b17052a001c04581d1001a25e45888b13002a0aac15d800312c602045e88b1f0266005c28b8019005606b200ccb0d163e0a0400880070116074414a89690a460be4187868d015e03bc21b88b30b3e0b4c46d890c802f2c3458b800703a200344f982810afe369c0048207168a284423e8d651af6173c1a180051a560a5404589791a2a0b445c5801b0d16000c1a4864505222c440408b1f08423cb474f8b130576005431c80b51e3239344f28ec9004900560058967161d00365868011162e2c4c15d8003052a2c7401c80b5161e0cd441c400b80061a84498400980062c3c00486a1107100265868b17052a002458e803505c62c4a004cb0d162e0744003808b052a1784110800900062c3c008809111aa159a004cb0d162e0a5400181d10bee2c3c3508838800722946d3800300123a24005889b1122003400a889b1632000c28b8b12802b2c7c79580571626081c5a28a1100c6019478c8b0d16322c5c140851b0a0a005472783ef1d92000200acb0d1e7a3cfc23484ab00820e3c062801c801b226c0048b1b0006003458c85171625003658e805b163d002e0048b1b0006226c58c8507163e002c02d8b1c80172c3458b82810006226c58c850d09fe229400381d1052a137c2648891099a130c06582530506178406180c10272230c0818520801300245868b17000e022c001851d114a074414a8011113622844488b1907fa002c2c689b912f227cc2f082fb17022c4411e81af0f8e17144b484ef09f2114c0068b1f16ca02e403a8067161e072446d844680172c341fe8011162e001c045851d03a20a5458e8023003200545868011163a00e402e802307fa2c5c14a800703a2162c1e688610f8e2cd40ff8017001601141368b6d1296045458788731495005e58683fd00220f343e380070b160a540e88ba90fc2171409b838b15d6023458940158536025c1098b81022a005c05980451622002c4c6813f145500365be851303e5002e586811d163a008c28e8b1703a22c4427d898d06122c4c2e682bb0a3601cc2c34009961a2c5c14a800703a22ea40458003114a132444d8891099a12dc58c80090b0e14341fe83fb163a0ad435187b100160bf400b8b11042e1f0417f805e80132c3404580cd0011000e44d800280132c340e88295000e03c44b44003961a2c644528b17000e074414a88a31122000c0138009163a) (ReplayFast.packedGroup 3 0x3a2400180071aca00146d3800b1276293416280130c7232644a283ef17162c7478c807102d6054439a84510bc634545878ca91422294c54080630d9a0d1401e83a90e96221c43881a5087608ec0794015961a2c5c15d8e4f16323b24006800916363a2400180071aca369c58f8f2d002a259c58740158016293412180130c720fbc58e8f1902a2108468a800109da2e7c01b4013961a2c5c15d80b50c7100465868295073d00365868b17161e000c0e8896701f62c4a004cb0d00062c5c14a8b1300120b8c58786a1107100260048967161d00265868b17000e003414a81d101160064140846913e615fc6d38009040e)) (q (ReplayFast.packedGroup 2 0x340018b1700120d6400880bf163e10847968e390822090c7648e89000e35946d38b131a56004c0078f190e6a28443b68b8d000100165868003162e002c1ac80071aca00146d38b131a560aec0078639068a054468a834880172c4c5398b0d001a00541038d2b0172002458d808f162e0aec7278b191d92) (ReplayFast.packedGroup 0 0xc0058359000a002458d800b02c20002002cb1d00262c4a000c0050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800088400000400400010000000000000000440200000a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800088400000400400010000000000000000440200000a0000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800088400000400400010000000000000000440200000a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 77, 86, 90, 156, 174, 186, 210, 215, 219, 235, 250] 0x4000800088400000400400010000000000000000440200000a0000040000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
