import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1101e9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d42a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x106605262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23dc798d7)) (.fork (leaf 0xe21b43284d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb4561234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e635270)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1121ef)) (.fork (leaf 0xe21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023fc4087f)) (.fork (leaf 0x10817b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2102202402803004)) (.fork (leaf 0xf61dc39863) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc4d82302)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee19c23827) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10ce12266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xfe1bc3384f) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x125e44274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d61b435863) (leaf 0x14585a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x13224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xda1341680d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xca15426845) (leaf 0x130830)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x121812)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x150870))) (.fork (.fork (leaf 0xd613425843) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee39c6b877)) (.fork (leaf 0x10716d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12b8a6)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb8569236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12263d272)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21a432829) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe35bf37c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2022043c861) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfe5f525e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc8589310)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e8cc)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3945686d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x134838)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5702e)) (.fork (leaf 0x1021c437851) (leaf 0x14a864))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xc157b2f4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x129822)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc0f817)) (.fork (leaf 0xfa1d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x122894)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1bc34867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4246)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x108e0a264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da1b43284d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d5254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0xb6565234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x139842)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d21e434867) (leaf 0x146685508))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15687c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61dc39853) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc6d8623e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdcdb224a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b869) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x10de14266)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x159eac556))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf5de4258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbf57723a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13b8c6)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc72875)) (.fork (leaf 0xde1ac3182b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x19226444809) (leaf 0x63e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11862926c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0d40e815)) (.fork (leaf 0xf21d439855) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1025fd3f8)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xce595242)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xce18c23827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0xde1ac3384f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xba56d236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d21e434865) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe45c1380)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11562326a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xff5f73ec)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xca58d240)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x133e6027c)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xd219c32849) (leaf 0x144681286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x6b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12e82c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc357f23c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12be50278)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43584d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb255d2b8)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1318b2)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd1d9c336)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x140850)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x107607262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1b43284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xed5d3254)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb5563234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21a433849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12781e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1021f43685d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x111e1c436)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11f88e)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce19c23827) (leaf 0x14167b284))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdc5b124a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x20230440841)) (.fork (leaf 0x108177) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10d613266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf4de2258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11d80a)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x126e46274)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe6dc6250)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x101dfc260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xcd593242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f8ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 19 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee19c31847) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd85a9248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfe1dc39867) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10a60d418)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee35c5b877)) (.fork (leaf 0xe21bc3382f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12363f272)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21a432849) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x114e2226a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfedf63ea)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x120890)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13365f27c)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21a433865) (leaf 0x143856))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd219c32863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x1021c434831) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf8dea25a)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11e88c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13c848)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x14685c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe95cb252)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb155b2b4)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xea1cc32835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd159b244)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13866927e)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1a433827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd65a5348)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10960b414)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da1b42682d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11b806)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12163b272)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d21a433829) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394568a5)) (.fork (leaf 0x2022043f879) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1e61ec39863) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12f82e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc758730c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xce19431843) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xde19c27847)) (.fork (leaf 0x1021e434839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x4f01e)) (.fork (leaf 0x108a0f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc05792f0)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x10c159) (leaf 0x128e4a276)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d61ec3786b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac728e3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d439865) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcf597242)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce19c31827) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1338b6)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbc5712e0)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125643274)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d21a432829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13683c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1340e80d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c868))) (.fork (.fork (leaf 0xca13424845) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13466127c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d21a433865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023e440879)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x73066)) (.fork (leaf 0x1e61d439863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12ce52278)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xda1ac3284d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xeb5cf252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1388c0)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1422741081d)) (.fork (leaf 0xf21d432855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd2d9e33a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139e6c280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1111e9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xda19416825)) (.fork (leaf 0xfa1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b42682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xecdd2254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4d62234)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x1d21c434867) (leaf 0x145e84286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba372)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021f43d86d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x111e1c268)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x610a212422843084)) (.fork (leaf 0xf61dc39853) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11f80e)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1722dc1c837)) (.fork (leaf 0x104177) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ce12422)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e460881)) (.fork (leaf 0xde19c2782f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbdd742e6)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x104139) (leaf 0xe65c5388)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11762726c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1308b0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x121892)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd7da8248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0ec1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee39c5b877)) (.fork (leaf 0xe21bc3584f) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf05d9256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d21c434865) (leaf 0x148689510))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc024e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x20220430841) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfedf625e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x132e5e27c)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3983b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1348b8)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5b036)) (.fork (leaf 0x1021c434851) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf85e925a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11e80c)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a64d276)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1298a2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xb0d5a2b2)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x107147) (leaf 0x103e00260)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd0d9a244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x137e684ce)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1a433847) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd5da4346)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10960b264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb6d66234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1398c2)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21a433849) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe2dbe24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11361f26a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc31853) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc758723e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43b839) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10de14426)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x87)) (.fork (leaf 0x1de1bc2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12d82a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbfd782ee)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x128649276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d61bc35863) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x118e2a26c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0xf21d439835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x102dfe260)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xced96242)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xda19431825) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce19c31847) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x151872))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x133836)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e47a8d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbbd702de)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124e42274)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d21a432849) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x128820)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x115623444)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xffdf825e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcad8e240)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133e604be)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xd219c32829) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023c440871)) (.fork (leaf 0xf61cc3583b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x72064)) (.fork (leaf 0xea1cc31853) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0xc357f2fc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x138840)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd212423809) (leaf 0x105603262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd259d338)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1408d0)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd55a3246)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xda1942682d) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb5d64234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12789e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc658523e)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b1360)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba15426845)) (.fork (leaf 0x10a177) (leaf 0x152874))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x10d613424)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x85)) (.fork (leaf 0x1de1bc3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf55e3258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11d88a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13b846)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61bc35863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe6dc638a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x15226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xc214426849) (leaf 0x117e2826c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d439865) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1025fd260)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x112a23)) (.fork (leaf 0xe21bc2782f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a844)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21a432829) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114e22442)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xff5f725e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13365f4bc)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21a433865) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc2d7e23c)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11be3026e)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa212423809) (leaf 0x131832)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd1d9c244)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1386694d0)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x124818)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x109e0c264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb7d68236)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21a432849) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe35bf24e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2022043e879) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x113e2043e)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x160eba572))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f8ae)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc7d8830e)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e42c839) (leaf 0x153876))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x10e615428)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5602c)) (.fork (leaf 0x1021c43786d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf75e725a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1378be)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1541a815)) (.fork (leaf 0xfa1d439855) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1035ff260)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122814)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce1bc33847) (leaf 0x142854))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdb5af24a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee1dc33837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10c611266)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xde1ac2782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbcd722e2)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x125643484)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x18628c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1005f93f0)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f44087d)) (.fork (leaf 0x104a07) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x79072)) (.fork (leaf 0x1e61d439853) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc4581300)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d653278)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1141f5)) (.fork (leaf 0xda1ac2682d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11a804)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11de34270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x105e04406)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x123816)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d280)) (leaf 0x3d03e0780e91cc32054068))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135636f8816897b0b24298408f811e22cc2cd88b884f322d41508278897709e445a44b585920e9c2984093916622e42cd8092896722bc2bb882b0c5d12c6187830b05450c4e1fe8405018e10e415a431186260c42134c74704d21d32257c2bd0c9e17dc2f944a782a2109a24ec8b3028a08f224cc6390c7a11c2249c8b5050207dc13a4491857a17dc30e85f2891f07a413c448d91721b143a3448384f22484139447f8e9e257c3a6447b838222c223cc7ab0f5a0aca23ac7810f0a232a238c75708e111ce145873b08e31d6c15b431186220a8a237c8b30a3211b6046823288d703ec07e82b488d3220c45c44678dfe1c0c1594465811a22cc44388b8851722dc39b828b0e75118e1bc8377054511861ac835f056911366ac8d6886e70dcc5ca444b86e62e4a224c3731721110e1b98b8e88530dcc5c642e385c62aa220ec2e3154d10661718aa4882f0b8c551441585c62a820aac155153510460aa8a9887df055454b43eb82aa2a521f4c15515250bfe17f8a7c87cb0bfc53d43e385fe29e21edc2ff14ed0f1e17f8a748777002c53643b1862e28621d2c317142d0e7618b8a14872b0c5c509438b834a27da181c30313cd0e2618189e4860b0c144ec4329860a275a17cc9c906520be44dd4385865226da178c8a905e1024e4548092810b229404243838d8e1f821c0c0f111590df65d38ba906f71b2445c4373971200045c5436f837a22c21a2c8ad00860d5402b80f086830134458432d8f5e1ec41594325915e18d44a18632860f27bc4f880838b1a020c45b43018b3222e217fca71057a29ca0aaca8f1522054e458815302aa22cc30788bc85f729fc4828a8085ef2aac55682f5830222c2171ca9d05862a7a167c5bb018222d2075ca5d14b623f451840e3948a038c523400b8016295c5228a47035e002c17e831714ae03ac5048a191452002c18b81a514ae03ac52c8a3d147e28c45128a17065a281a0d7c8fb143903ae5238a4513fe23cc500400b868203ac18b8a1b05fa283418389fd060627b40d782e305ea0bdc17d82cf0016359c6b2897c8017002c4c542cf859e266217dc2ff13450bde17d89b085eb0bdc4e042e385c627420d7c30113bd03ae18b82fd034a0c0c1828a2d145e287450c8a09141627fc50089f913ce276407582f905ea26e44dd89b5135206bc4d340eb9392270c4e280eb06490d0618b82fd034a29045218a31065628a450c8a0b065b27dc4f788ed13e10cae51888f714390ca619489a50572269a194c2f513510c962ed88ac862f283c1608a1085fb069418389fa834b0c5c19282fd05f20bd44e589cd138a26e44dd89b5135206944d34325860a276a18bc30313d10c1e183830506022772183c30313d50c164e9800313a90c0e4f082bb13c50c0617182fd139d0b8e17b82e3137d0bde17d82f7135d0bee17f82fb13410bfe17f83011aca358c4bd43018016262217fc2cf132d0bf617182f913790b8e17b82e313590bde17d82f7133d0bee17d82fd1ac635844bc42fd8016261a17dc2cf13290be617182f513550b8e17b82e313390bde17b82f91ac2357c4bb42f98016261217bc2cf13250bd6171899b05ea0bdc6ae8d5b12e50bde005898085eb0b3c4c742e385c60bd46af8d5d12e90bd6005898285c72644167c8a91319002e452897e801300244a0800a8597002449f800a8593002449e800a858f002449d800a858b0024499800a800f0024492800a800b001446d80068587001446c80068583001446b80068007001446a8006800300044698002857b00044688002857700044678002857300044668002856f22ac45388c6856b22a445288c48567229c45588c28547229445488c0853b002c4518008852b211c00542938f1e002a148c6d5000d0a2e368800684d31b3400342638d46000a130c6a1000508d634f800a844b186400342178c2a001a102c613000d08062f5800283ff169400341e78b42001a0f2c59f000d070e2ce8006837315ec00341b38ae2000a0d7c56f000506962b680028347001c2b480048337001c2b38004831f001c2b28004831b001c2b080048307000c2af800082e7000c2ae800082e3000c2ad800082d7000c2ac800082d3000c2ab800082cf00242a9800a82cb151400441638a5e00220b0c52d0011057e295800882bb14a4004415b896a00220acc3070009055e181800482870bec002413f85f2001209ec2f7000904ee1658000826f0b240004123858e0002090c2c30001047e15e8008823b0aec004411b8572002208cc2b70011045e15a8008822b0acc00440e182d2001206fc167000903660b28004818f058c00240c582c20012061c15f000902ae0ae80048153056c00240a782b20012052c1570009028e09180008143047c000409f823a000204ec0ab0009026e05480048133029c002407b814a0012035c0a3000901a6050800480cf027c0024063813a0012030c09b0009017e04c800480bb01ac000405b80d2000202cc0670001015e030800480ab017c002405380b60012028c059000900fe02b8004806f0154002402f80a60012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2340364545857a1512098c43b026115f645981450af90b3600082d7079a0b32092c2bd02f205340924643916a0a04247463d92961db213ac8b504e2244c13a463989c6248426e40f181e203d2134c269117102b616080ac884f109c45e438f871e22da31ac0010d4918ce3f188bc8c631fac45e462f8fca22f2316c7e11179151e3f488bc85970b2c2a345a78582169a315c73d116d18a63a788b88c4f1d2445c46258ea222e2310c739116d024604788a90121186600082cc8c2f1cec45b4615857a04921c6c38d116d0e461c888b687270e4c45b4397872e22da309c2bb00d912de15c8026861300141844431886222f2217c42f117910b621688bc858f0b1c25b41bf837e22c20d4c1a9115d01960018064833f067c45741a7834e22ba2f9c2bd0be508de11b88b2847308e445942bf800e0afa11dc23b1165184631688ae8c1f18d445745ff8c5e22ba2a5c2cb113d120e3a688b888ff1d1c45c44458d1622d2077c0ef115903b607688ac887f09d445a427784ee22d21f1c48311690e7623f88b8801300242a54305887e111446440b587c602d453280eb14b6297453385dd115a291c5258a35060a0b3c50e41af8b8e287205ac5ff073a291c52281af073a29142ff80b5060a28dc50f83950bb60c1c1c48329009e0e144d988df136906be5188a35035e0c1205ac0b51439157e625855f189906860d088ae8c0f19042384085916205140eb81be8107020c04243d587aa0a8a079c0f31159181602b82b4809f013c4e3439d873a293a27bc4f71a59180e27b8d2a8bff0e745284307860e27ca2edc5db140517be419881a894b341c68485ef094a22f22f8c21d120e08822f7cd0710763422193c1330bdd0c8e1938461064604cc1fd85ef81c2087a1b0cbf906c22fea2eccb310cf22cca215cc4b0eba31321ddcb310cf62cca1d2c00505690e2e5b7829f16d90cae59f8b4116622ccc59289231639028619f88dd0675027e050809f06dd07160e288b0862f0b8428483fc85ff1d643aa88ca85fb0b7421c8400855f0b8427983fc854f187431182b2853f0a7c15382af11610a9e34d88ac853f22d414f82a711661a7445642fb841a082c15142e387461d7445b41a58c4a189c159415587a211f41fe40e3885622f206ec7090e0a0aca005c2fb0bde0b8c0aa8303151a0bfc1d2838b0016069417e831714da296c5378a1d0656037452e85cd13e103764fb8a0b01c6287452e8a5b13fe280406e85d91159038e50c8a07142e28ac51e80e314a50e2e1c58a25077603ac51c43a5877603ac1d28a3d14aa002c53745ef85ee2ada17dcacb159217bc55c82fb157517be1818a89082210741f2c2f715690c0e1f285ef073a295418183a5147d17be535839d149e29145238a6914ba23fc52d439d860628ec51c832b060b0be4510430385f20e2c51342f9873a17bc2f88303060a013c17c45f1860e27d22f7c5db1409013e45889c5009e270a2f6cb7b000e2df22f5cbb5000a2eda2f4cbc30dde2f122b1cc870ac632122f3ccfd091233fa27bcd2909ee349a2f2cd490596352a1d8cd510012354a1d2c38b14560ec42ed82fd14110e2e1d285e5060e0e2a2f2c5db140d0bde55582f7116a18a4556437d97522e9c1be82ef117908ce11988b28bc722c40e7804108f5097e598825f1665176e4ff808f1401070652d8a5d037b17842ef82b6814f22c40de80a70381174e16082b48b8b20a440a45bb906a208440c45b59036258c40a45a999ba114c66f45a582a6023c334823286eb1cd445b436b86ea0dac15a423d847a22ca2d1c05f00c6086a275c461056a010c27545a18f361e74159459f8c6222ba17ac2f50c4222d22cec6c70ea1166e23582b50062036a0f6c1ed00d9166621c843b0569163e05b80b9054516361a9835711ca148c4564587800a058c0b083088b0322dc39d89590e7915fe39b88b6852322e43a882910e8d15f6121823a8af708cc11c80a90ae3091415a456f99ba1fcc66f429388c20d5211ac2350526232a2b6c8250dba205227fc21b11d2087a098c13109fd15ae21d8131080515a645a82a102de120a2b3c431121610aa2b2c5e30bca232a2b1c7891171158638888b88abf1d943b082b68abb14241c7455b8e9622e22acc7a70f4a0aca2abcae715f915565988249166503d607a88ac8aa70efc46445518e7e22da2a7c751128e1d3a138c2711169153622c88c88a9322c40e3890b08f503de45682a101ed15162fc85f28a8722f444184790fc9150668882c71a2514fe456829b01ed0a460f282908a7b22d414c85048a73337466f87f50fee0ada280c68d116a0a642804535915a14c615480f68a5f03dc456430191721e1c23f40f1915a23c4078408f811e0c04456452d983a30c2162cc93058a3252294cd330a5112b645682a101e10bce25682f28a57127c1a845138a2634f2294c5131a75148e3c688b889fb0f2c27e42638fce22f2100c263040109ce45a8273123609ba10bc8af0c62085c31744fd8a3213f228eccdd087a337a289cd37059234e2285c65b0cb20aca283c8bd0f461f8444188b88a0b22d4101826e838f071c45842f185e20dee1bd88bc8a0322d434c848e8403080415944ff880224ac20144fd83de13f2148c291056d11ce23988b689fb13d4270426f84de22d227dc7110f061db2278c6d9102d13ae1aa892d06a1) (ReplayFast.packedGroup 6 0x15fa2a8c9450aa100f6014803d096d126e24d847682cb0ffc1fe81650e951f4e45a817f0f970a8413947c985b21f123e3c8b1009622c4251815102fa0dba3e2c2eb0c311f0e15088ac86c70d8c15a47c18a3213923b4c8b505321da23dfcce719d214746638cd08f7b01fc33f47b795c207845714503966219f45994307959e179a17cc4850a060b2a075c2f901d60c1a3dacc030f672f645f647ad95c218ec571442f95c2074c57140e3917a038c496842e8bfb22bc2fe863b0c1d1eae65d8cd08f530f9420e479f960e2c3a33fc135043117d615385f483ff2cc433f8b3283cf07fc0f386168f1f07cc0fa82a28f1b3084614478b9106147c45e474b886e1d2a0f2c62503ca11fa2fac5f50be51e263c488ac83bf077c1634789854203b23bdcc4318b11de662c8c6c8edf2e5c1728b988ed305fc13742ed85da1862282c29b0a091af645c89470b261af20dcc5ff0372183a3aac8211052232a3a9c2a710291d4666a8ce68e9f0b8c15a474d8e421a7c28986a307ca14a420e47498e9222d23a5c43511911d2614285688ceb19d415b4747853622b23a1cb0f1649146e0f285930a3622ca35ec8b908e20adc35e86248e7f22d41378911087d1abe23882b70d5e18aa39ec1f70e7713e426d4739916e1acc43d857e8e6f08dc48482388e6b0a6413d43cd879e0f3415143e187c21ea445e47338252053430a4655867224a419e461b8c3615121eac7950d5a19521e9c3d307a91cc609a848705c20c5c49a83fa8e5f0b5430c472d916e13e403b838e8e4f0b6430c472582961852391c3df07ba0a8a0cfc8af090e04d40cf890f03411ad60e581cf05691a6e03f838e8acf159c45e468b996e333220ccca718f61062344cc5118c91a1e6128c408d0b309461d468397fe30521bec37d17d119ee5ea8be88bd32f545f74429885217a233ccb37169919be59b8b528cdb0fa4590466b96162c8232fcb0b164d0f161e28afc85630ac456c45ed957e2b622f5c2b115a5179e55f8ad28bcb176c670869b1995176e2b1869b199d158e2b185db0d1632a22b1c5631971176e2ed84190d1231f22edc59d0d0e319a2cec59d0d0a314a2cec3db0d0630f21edc3db0cf6309a1edc38b0cf2305a1c5c3850bda30021c2c37d0bd62faa1bec37d070a0f6c1c58b9e86fb0df45eb43858b3a0e143378b648b3b15043368b4e8a8310543358b38882b0fa432f8b2287d30fa42f38b0c87d30f142f28afe878b0bdc20a8ae885ef0ac41f48ad485630f1c17b8ac0804f003c00682b9009212c401340978562025a04ac3c50129021e1e2808685f30be435a430785f2292c18385db14c50f1e17c83c70b3a293227bc54109ed1a8635084f68d4b150435247218d421a9238fccdb19d91c6e66c8cec8e33336c675471799b233aa384ccaf19891c0e6578cc28deb31c422446e19892317a36ccc4718bd1b5e6248c5c8dab311c62e46d3983a30ca368cbf518151b3e5fb8c0a8d9b2fdc60646cb882e2f821b9cb5906e51b265ad83728d872cbc5a146c1965a2d0a35dcb2f16891ae65828b168017002c57a46b780162bca35aca4b078d0be635a82f914451ad650f8a36876335041d8441d9a7e0ec2208cd411a890f9669f8d44816b02d456e4329816a2b6a005c0b500162b7a181c329158502d635a83e5083a104405a830315151ad61948ac68d4f0ca456243b19a860ec2289cd350a2513de69284f68d4b348c27b46039a42180a351cd1f0c05150667d85408d4333e42a0452399ee148a34fccf50a45112e679844a8d3b33c4225469b996a158e3458ca48893320c22444439902110a162cc7f058a158c64642c5858a326a345c6890d1631e42b18c888d170b1464b468998c61a1e627868598721a0e611867b982619e65fe85ed97ce17ae1be8bd2882f2e9420b43ef97460fba1f5cba107d517a65ce83da86fb0e2c2f485eb17360df45d545eb8bd62ee22f4c5e9178d0dce5b58372872b2da41ca438996ce0e22214cb6307090e2e33784290bda2d841c58b708bdb17b45bf466f969619b659a866b963e197e58485e795f61796572841595a20fa617b8abc878f298418342f78bb60bdc20a83e91506297c1e342f785ee2aba2edca490b3b287c519404f936a013a226c9b3009d0ec622683b10bca353a1d8c3b11aad1136226859d0bca35322cec3b11aa915062a08d0f0bce34122a0c5411a31148e2918d0d0bce340a291c5411a2d112e2258d0b0bce3402225c5411a2911262248563192111261628c9e8887110c2b18c8e88870b1464e44198832158c6454419858a326220bc41708320df45d944198bd62f0220bc5e9179d0fbe1f7841706fa2ec220bc5eb177d0fbe2f48bcc87d70fac1f7837d175d0fbe2f58bbc87d717a45e543db87b60fac1be8bac87d717ac5dd43db8bd22f221b9c37307b60e2c5bc43db8bda2e1a1cac44b072a0e2c5bb43958bda2e121c4c44907120e2c5ba43898bda2e0a1c2c443070a0e2c5b943858bda2e02194c329083202d454383ee86530bdc5594307860e105c1f583db15090c1e17b8ab0809f0e542ed830707120ca41c2804e877331dc63a852318ea0ee463b45238eee22da1e1c523078622b228dc5190a36167445e457b8af622ca0f6c2bb011a07b232ec27f026a087a32ac0010dca1b0c352406d857601cc03644f1905613c2326c2bb015e))) (q (ReplayFast.packedGroup 6 0xca61948aee816b02d4578470990621c2220bc83119810fbe1f7876f082e2f8a44ac3ef17bd1a661f78bdc888731bc22144ab895622c22d7c2cf0b5e22b228fc8b9112a147c45945c7859e171c456428f851e1a6445747c5802a1f12455c1731155206638088ea87070e0c45e469b916e142434d478b910e22cc441878b10311cce0b687328fb7060c3ed487187ba21c221ec45d08790be61da82f887ab1c141ea463f8c7e2b8a2f6c6a70bd923de24488f6867f1b7c47e833e808f22e402380670f0e026c1e188a31161240637686eb056503d645680f511f203ba451c8ad0542228a47fc5b3065923f62428481119123ee05e861291eb14ec26d454f8a9e22e229fcc6d08850dfe1f087a309b5011e04d8067008e22cc2d6837e8097012c25b4387850609f4464437f915a0b3c29f4047870e0ea403d806701360dfc45c81f7008e165c45688f5009a22c247ac1f71172011c2cb88ad059e03dc458404791721bf447a839d090622f444a863911f6184c39185ad008e22c247dc2cf0b8e22b23e2c7230f8923de21a84048e4f1c9c15148f591721c04443848291e31c044784573915e15cc42048f391660a640a5823c8fdf22f43f786bf0c5d152e43c854a91b7223c46d88bc91e30cb447548ed87fe101409c84890bfd23a60fb88e891d721ac47148e985020872471c64b10c123863ed82b291bf0f5c1ec82a291b7225444386390795011e456804701ed23660f181dd11911f6e0b881690c8e1f6a46bc0bd017e0a8a46ac6f50e05234e1d788c8918315bc45e489f918222e421588b68a7f227c472853e81e722b407988e50a5d234602f8063043920ee62a82c5907631a4162473780420064459857101161cda467cae103c62b8a084c1090bba22b2256c8ad009a12b2466c7371165231e03d809d0439231603480990439230e010801911660a6c2bd433f8dde0d6c19f460795c22b8c3d68606844b089415b48c198960ea462648bf94ba296c084880111591f2e03487ca90eb21d42a5477998861de422148bb8dce2202455c5a10d5a18d2454c1530c35229e5fc893117f51a263448418914b1c5445c48a3809a03ba3e5c099043506a645781a911c2069a060c8b5104603043e548a1917a10ec0a480e2913f22b414d80f2870720e41c1489d82ea05dc151489b915e15dc34c85fe82af055c15a4899843201ac10f489791662c6c2ec8b2516751ffe45785770ffd2236673869e9113252427d41ab839e06aa440c9490ed91f5643587d490ff1f5445b487d865a1bac31a4571848615c243bc70f0e260aca340cb3116660eec34088ca90e30ddc16a830b0f89215e07f8101060a11aa195cb4106562c6c5924855817e12da2a6c50303fe0ada1bdccdd19be16a42a642ef85de0dea19cc33b124e0ce225ec857097902c605780b1054510f621e845b117a0ad43fa885487670ecc464486f906232fa1c9c927072516262c482b690db023c23f48698f0611fa430c88710b116162c286ad0565217e0a582328a570134295485d808603c242dc4610675215e3ae88b890ab000c15b48538d8a18d211bc8b3047623c411b4851809a22b2427c28d0431212609683fc908f0aa41b747938f26220c42c40618702018407640c58432031410e484581fe0404464484382b20ad2420c8af0c02209c2ff47c185ba0fea310c8af026a17ee0168177034105562fc85fb09ea055208dc4f50f81045608d811508f5154645b85510c411d36252874c8d43129435045db87721f94027876f089a176a37ac3b90de910663f283b908311a76252869c8ac711343f283b9009e1dbc2b18cd2858b0ee416246a7889a1a9a214c76f08510fae3b783ea8a831134027854116a50fbe3b783ee8d971dbc3654329889a0ca2181c44d06050ac6027844d056102d622680b487b7013c3b7844d07b630ea1c2c44d0ede013c1c2437d809e11343b7837c8cdb1134027866c882b113402784148717013c226876f071630522f5c04f089a17aa41fc04f089a15045a643c5889a013c1e242f7889a013c17b43c7889a013c1e340eb889a013c07543e9889a013c1f48b268d73002c35c4721894a1c8227bc4a509ed1a9625286a48a471294291469f894a1a7a384c7e50e111c0e3f2870288870ee42214449877231cc224483b8fca32aa418c7e51959053e0a7861480a7068402981a6904705e40be82a2903f0ad42cc82dd07fd206645e818782a208ea0c2c185030e0a8a386c555167d1c2e385870d0565067e4578035051a067a3eac7750fa920460158654901f2cc412e8b32901b0bbc312433d86be00c419e480b916e01fc284838c900f164c2ad4803916a0a0413a480194ba177452d47ff8d2617fa3fec04f089a2b3c1e2435b86b60d7446447fb88c20ba41ab408180fe02042bf47bd8a121ef23fcc361180d18fe570842f0c7e22ba3f6c36118051f8e28986a30a521f8a3f5c4f503ee13fa3f4c82b0ea51f8624f84ab0dbe1ade412881c8017113435b87e9159a1f9c3f0800a8fd30ca400547e7885e2ae23f2cca107c2328a226ca7f02722a02027c7e5009e15e422647e5915e113401c804e8fc7351c1d847e1860602d2357c6af116d1f7e0bf818110291d2645a80b30e91170644287a310b116fe2df85c105651f6e15985590c1a12423ecc79910b11f5e45782b3054e17dc0dc47d58b16) (q (ReplayFast.packedGroup 6 0xdf61be83610d051ea633d86828d531aa442946498c8e1924159476f81160ad230ac12d0c291d3609c85fe842f22bc2bb882b042d1c5645c875b100d1a8e5f28bd106c21ed233ac58b0ce9113627b8603089917965f28bdb17da1fb22bfc3f108e50a2e356857e84b32cc412c8b3283cf0b0415b403b8516079c15b4029805200ea25bc8bd096e0aca2cecc2b187d1616356887e889b144c29487a8883322f46638cd10e290cae3518528835f139c27688c8809f0cac0d78585125610643b7804f089a167463245db8b0a06bc3fe44a5929a1d32225c585035e0cac49585da87730cac2c281af1256129422687e507721dbc02785e50895158e1958585035e24ac2b1468386561a0a2a0c1af0b0a1502369c32b0da514b6195852c856306bc15843db865606bc2c2892b07b50df60d7858506f919b60d785850cd910560d78585082917ae0d785ea907f06bc2c2883e878b06bc2c283c485ef06bc17b40eb835e03aa2abc5850aad0fa62c281af07d11ae62c286b8801716140058b051631144e4a685128a532534294496b865630624b4c5851605247e2c28b008e730cac60d46758efa1ce225bc5590c1a18b201dc03b096d138e271891f09b519ce3398674804f00b40134967811603ba1c5c13509ea0ff21c2c585065606bc1c2868312a20e2a3f1c94d0d4a1f8a4b1c5551635258600388c892bf2cf4583866a92bb209c30f881484ab0954464466f8cde0e224abc8af006a255a4acc92f0669255e457812b0343121c0d0484d825a21324aac8271035254e4128799102900be01780550a91055e04d805702ad25464538be4929b22e44a688bd1a5e2244698494d9a5e147c698432b981e2294608425d96560caa12cc25d04b20ad2386c12b0e49195e45b86fd0eea185a2c2caf703e22be20fcc8b3163a2ca438641f183f222d432b81f1116513662c284d8920f101448384009297015415a494980660d7c19c46e990de3352372c6e50dd20aca4a3c679085115e61708946807315e401c88ae928f13cc2024945853222d2313c8b90ab625a43134943856621dc31a49418ae208f21e3c3c7035f28740d782cf11591d4e5888b250ea503763b880dd0c7924fe34c8bf086eb22dc3be858b06e91b8e36e86e30565161649b84de84a71184129835a878f0f1c0758801148d154645b85510b0a160247fc26312be151a17ec2dd05fa241c20247c18b6e23fa1b5cbf906d62fea3a0c38916762d42247c8b504fe123a0d3c7750e81014e457827f026a197402981a7113203642cc87c105691f563ea88b6927b04ac1fe407b871e01ec1cb47418b161d021c4c92b071110a64958428872b24ac1ca46c992561b221b9c92b06e50e16495838486fb24ac1be438b92560e2a49dc4f30796101249ac839103924c645a829904dd021e2d9808689df13bc16548618e222182115c22f04560dba496c577115d249e456804d0f11247609a827f0f1e01dc10c48e5826610ec20148c3885630da3cfcb3f065617643cf484d8a120862425c8b9111e165448e47a195c2190457147538aaa2cea112c1b9044a183a0e1c8b90eb6070c241471599c633942b78cb30d151ac666e8cdf0fee249a357c18f03461aba127c24f047511ce23988b68b13001415b450591660a6c11c80a9046513ee45c847111de164c1ce44d78486087a25fc0c7080911ce2c4847287e322dc3ab86b08527026411c41bb8f4215120d2c08b1185062e12382411191020e45c80830dce22220c4c8b5030214f209bc08b01e5020e2d688ad0b72133c26b84c9026e048c04188b511660a6c45887370afa062423083c1077e055416784970a0a10fc0dd8387048e08da0c4c04d0e6e15f414941499166090c0a4823682ab0d5c47283528277193c32882b28243128c026834c810716dc00088b90e2a221c041850b10b216cc19640878b6e0cb2041c5ad115a16e426784d70106171c40188b0810722d42e384bf06ee22dc432884b10d6000445c84cf09ae21340d28931115e13240908123026e04ec3ba85b30b5a16dc27d83f105661c0c09c815507fa1224242845f010609f445882a1009a0d341a983c106b6058422b821b08c201a44964083802e004400a875304ea086444c81890106021c0c5492d80be03ca1f8c40507fe04e41f843b3877a0eca381c92d0be50fc624483f108fa117c3818431056624ce30685f29263048409d8135090e0ff20d2c5c70b660a9c0d288af116a22c413f82748e8f1d1c39f45c18c961702253c4a7117913ee37384fa88bf12ac22f881a925b054c30688b1117a128c21344a78946129a495cb5f051e2d7205ac0b5159e2b5a493ccdd087a337a08cc2190232086a492c2df07f5129e45e8519094d1cee231873a924707440e688c8923b22e423f89650c4d246e15a857100fa246646288c711a202b248ac81d12a2204a489c02f00aa06fa488c2fb11be1852282c50511691cd60f48734921722d4140858f04e1242606c8460920b0d041b748f980fe0862358c6b10aa123be45c8471056e1afc312470b8e1622aa110c21f11de0882475cb3104b22cca418c6eb0dda142a3a9c8b504e223e413b46c3904e1d4a35dc6c30d762cc45998b29163a248c58d470991be13cc31c47038dda205213dc28103ee09ea092c12d02491bd637a87088893112438443eb88921c0a1c4c38907d5) (ReplayFast.packedGroup 6 0x26f23dbcae115c622c43db89da879b22f41e68566852f22b42cc874b00820a5c08583808aaf14ec39e4473960e22cc58e855507b50e261e386a715ae25b42f3855708e62c1c20a838912c619ba4f7c6e30f2e0aca1b1c36305d20d3a4f6c51909b927ae2cc89e985d210c24f3c77d0aee175a4d2c13308760ffa48cc7a1040d213e4e4891886cb04d4427436386ca0d8a233c467134912fe456846b056a022407943fd897e0ff2058c0b1054511e623c89328a87054c2a140b1930a02c403741418f12050209ec351027a0d32219c2e90865279604786268df30bbc37c834c930f04cc4c3482d8a5a1b523bfc82d0efd278e2be846093c3331c2118cc8847322cc0f78511048e08e2128c35906be09424efc9230389095e0d682be84a3095c128458d85de163220ec7950839277645c888f0e29271e17482b4923315c448c82b492cf22b44b389c693b7076415a446d855211b24ecc08d0a6923be3d687a111dd1cce0228350853f07544644141853e03b2067c0cf0189049e0938141002d092e125835a88a30174076425784b6095c15a42c788a20b1a0fdc1fb0e65275e0eb82c693ab0c1c4e9c7e712d907260a381c893a307f4036491980f224624e7c2ef0d8e0d4a0c3c8b30a32061a183c5ed060e214213dc53b016609ea0bdc17b03f6053430a49cd85de11fa09bc8ad01f604da4e5c8bd028e10ec07149c9848604cc27f427b82fe0a8413d494f96760e52087ca5d14b6043c4a749b787c2204a4a7c8bf136e0442131c631129e098a4e3c10f0569259646382b486eb25941ba49c5980e1b4a4e1c9470bb20d9a4e0c3670cda17644a346f18d661bc24dfc8b5041a02f439f49bd8b2e120a4c9cbe506c2264a4ddc78f1215104620883b092b7120c4ad855a8223044452e444398aa110a281c5030381193644a8bf084130824326456594ba159452d441d8d5a214a1f2c3e50839225e44b8848927324e426d49b9804e21c417d498f81d6179a4b4cc0710fd247e61a8684923b16b4523421d89f201fc10e49119312251c2f4427782de09da47fccbd19a233a434f84f708220ec44bb869d19c61472014c0290545020604082188a53010c0324473960e2c3c32f898e88df311462c436d99c614a21b3cb07082a251c4b1883e84bf082412f425383160db41b3425184a609441ad425f91660aa4237425583360634239417596622ccc12f8254825305d40944819910e1f623e0c7c1103123b6418886090fb235c2d688ac8e1730a44dc8cba802f005c00989108d930054006891c879f05ac0c1870a82e705ac0b9887c824b0f3c0f9812487df1b241f7437386e60fba365c6c90d951ce61b986ca8823144c20843e58a260f92369c7390da522ae39c8c2e90ff1ce46164329865225a205ac0b512d10e565ab839490a32bb448f41eb822623b2094c1eb02511f163c183c30f0e21441a8479782d622aa3a9c0110f8905b61ec816c8ceb19d445b465391fe22f222fc48908bd186e32987970c1a186a0bbc75310fd009e0bb80268cf313e42318638885319e4214445788aa115c23549b9858a1a1c62a49a58ab226924d7c8df135d217645680fd10b9269e0fe86af80e608620dec5d70d5e06f230cc2e70c3121d62dc89a683db01dc0f6406f811201ba3bfc77f10e920fe41f8428936f115c22a82b49303260466e4967915a04244b347e399ce34743f149b58dce204a031c23300c608ea4cbcb3b0cdd1d4e4cb875286cf0d9c2b849b3986a30fa2a0c08f07390e262a083889363018423049af89e6118c27149ad89ea237c26d49ab8b6616dc15949a988c20ad4173835491771e0c45d49a7916222d42d688ad115e09fc2e3856884ef22d413f81f704ed16764ca859c8cff13d433f49a58dc61aa4159438b91be0e2a4d1c5570cbd069e43d81a6934316cc48046798cda155433c499f8ee21b7c3b6444d8d3e1a74226496b8d3e14a24abc07311bd1116602896a853f0a7c2224285915e0a140ba8956933b17244804997932e2cea301ca5d021e296a294c4f70d3a144c30184110a520ec2481c4610141044e202890307fd009e05f80268223296c0888112932f176458e45d38f22206a29cc9970851081e66e8cdf0a72117422d85d2825702f405f88d7025624420b6c16d040d266e15480ec9333105c66a499792f619e2200c5b30b6e15621fdc401126e0fea4cacbd117ca0d843d4443d8fee10f24c9cbed1311264614d848e820f041c464498f90fe155459d41a1915e00d40d0498d8912241a4c5cb55072925b6575891e829f205c4b68812825304a40a74989980625aa4c3c07908c10d9e1b3818a930b07ec0fe82a293070d6418449818e1a337a4bfc1430d6925f62ab8b1092f7155c33549798d3a25de301852892eb2f6c5f64973858a2f6462a8bed187e25be601896b185117962f2896a835322bc13f816f0351257e12c80050a99253631088de90ff2c4443f4621915e09fc310492b800a0702403c86f1a3a201a2fdc5fb115d21fe58d8897164a257a43ccc3f107521ce432885890932d441c4406f80de184a403ccd519ce1f8e34f87e28227044c46446b78f221ada351c6a312d51ff627a8135090e237c1fe47ed87c21e443a8c4870715129638b886f0ea212923f2c5470e1b116c22e82b4840f081c38645c190d617023dac4f510911a0e43c88731195)))) (q (q (ReplayFast.packedGroup 6 0x21a2216c8bd05d210e42164287850e14cc24584ee87bf22dc1bc872c83f70f7c0fd46cd8d9a1b3c4a88bf08bcf0f1c2f34847916205444234a3b95ae25b23bec0eb0b5a291a011c02100460074279877c90b3220c38088588c6722f431789710c6528e648082bd10e20a8a51bc745034d28965948b3e939b180c4af4941939a05523fcc5a113e118ee412863a83cf1e840f346b78dbe1ada370ca371179072e0a281cb038918ee4a084890c751a765f2889517e21b343fc852d10fe310c37088d50e2e316429f886f19aa339c34f84f707ca25dc34e8ce319a232ec1628c55144a30fa4b0c07d04451d7e6258c4d073e25843af41a5834a22ca090c2eb024125664ac88b0946f182c51ac8bd0fe21e443174a2b9162053602688b1029a2566251836e8c7725645154611915e15dc30842d185a218620e9c1d30c7622ba3fdcc4b073e3132399c46109461ccc3fd48a388c20ba41a941a991a22314451412f8046007c457812f0d6a06a2519c1a9039e22ba371c6e3102928be28b8a1389520022463c8b7118e01f403580ac83c7284c49188c903c60c92516c4ab139d28ae2448941066d0b5645b807f09f20b52512cbd9144918de3008636945321dc45d466f8cda15543374a278956285a482c4ab120928964c98c28893b090c24e494d8ebe313249bc35906be246a26bc13309ad20be4578487126e1b244a641a1915e04d40d047ff905e18043ff494b9056252a511c8bf0f5a24ac3db4933914a22ec45c485783b623223f9c47d093e11da06fc0c3014a0712055c0df01560712223c55912650b4e1698618835700cc0d5440789e60abc17087f3080d110642b8441088e2112510c17f0b7222d24a9c6df12a51c7e38f877e937b331c2128cc889b3147c44184d88d531e94354494b8dbe287a473c0df1295071e45882ad1379012e05c802b0095071645881c511ce071a50fc61f13bd0da645c8597111e0da250bc9fd054e27d437689de93fb1e94375881c93eb0a9c2ac881a83cf1eb40f387b6937b22c4254804d07820d4423080df136b02ac0df494585f6139222bc2f50c3e22c44a284ba84c7098c45e42cb88ae2112144c2890595256e4ad88b88ed3157c001874e8c271bf44cf408980fe232a038c0710112184a098c1310ed111e652e847914b50b8e16f82e30719269627983cb13d9228645e8519079622823fdc7fb0569259e45a88230a7924e624489df08f9247e45c878b08fd245e41c881291ff0a3c2ff4893858a224648f8c5690e7221c43944df9272137a439c7010f3221ca3dec2ff0ebe0e4a3bec3cb0ed30ad42cc8a168de31df42bb882f0de1042608480ac851b0a343de403d807a0a8a32ec8e51252269228fc51f117a224445c41ff8aaa07fc45945f589ea07dc32e45dd8ed226d2194c32915c202d41818abb1572245c57143ab916e22e43ae83aa8a4322f445988930a4111e62ee8966823707bc08d43c582e217d20bbc3c502ed012e008804a82d305a423c4819878a27f23cac711103118260c1860883fb07f44de46ab8f2a1aaa093c83913e9003e007812682f70f7c0bd477f91fe106212ac1a304a91aa637f86a8802f003c00b407586f201d21a6c6ef06990b3618582cc8df30f0c37c471d8d2e1dfa0b9c71d02e51d3e3a78c4a943b007400c87b69437008c00f87b6936b06244da4317826a121c18b42d585aa22da50cc2c30abd217e255881a8d1b12ac1a8464191660a6442f435786aa239c1ab446988d21892218c28f0d1a10fa216c8bd086224342164609915e0a9c41586088b3f19042cf4a1785be044a492c70d124a0ad23a7cc4d113e1d3a3a6c74d04351a6e45b82e10d35166e463859a85ab0b541c745e391620a842f14a15915e1a4c42046098bee1ffa2fac6090be9284e0e681dd064928462d588b4941f1e8c5034037838a00dc1b74a0d88d6093442249df93be205a505c90f037d25064138035115d24be251804d125e0482104c941116501d603a8208869b0bbc379834c859b0bac1664a098e2622ea503c8390dce2452502c1e902f204b4392456187861584440452f8a5e0e0445c808f0786221c388847e91f30a0427c81f711f1232e0fb84f901891636241858d0ab51d7e3af876311951aae35588528a072704281894694071b1c45c4a01885622e24f4c46b10ae27a2027c3db0d12013c4ffc42b184127ae45e89eb05690c4e15a82dd062527f60bb884893f722e43c1854e93f314ec2dc88b490db21b4297404998ae0b12021c15506a2010c02482b505ce0a8a246c461139e18ba1b4c7870919094e121824504a60da41b882b48293052411fc2b508c20ba40aa409d82a20aa411f406b80d602723eac8b70e0e1f524fbc4650c2525ae2af86888f27219c38887928833331c65e8cd1083233a44b549f589560d041a6892f925e0d3a26ac4d513bf25c440a439980fa231c1cc49d5854612c4025c82300951e7e458816f13bd0e4e45b83930721027645b809d072627ca07ac6a711622b3c56b89d480d32c3c0fc8b2b0f3d017e02f80f5013601a41c8405f80be019c1c849f3813a01ac1c8495585ea25520ecc1d911610fa6170839882ef0f1c3538ad712da2c441f48177071127c6413881489b713d41e584da93b7023c241483f963a20fa4cdc8ad011a266a1b2c07306c926f6006846300ee184a4b1c8b90f0e) (q (ReplayFast.packedGroup 6 0x5a22f6c3c70bd9088e0998222883322f425189ca870b07dc26d438398420e144488685058a1064344804f0ed20e0c5f242b1856225b2220c8bd0882128c4a6814701c5129e29686d687bb22f41ee84a6855b1454156800884bf22cc0a8825e8e4722f439184a705451ace4598b1b0bb21aca541c517107d274e3378ad713a617ac5428a828497092c23045898f5a1e842c4456d8f3615b248fc895123e22aa2f0ca5d0bc2296a472c4f511ca0c4a020c0410a912a3e27a865c91cb13d44724249966609245984a8d8032006c1b549d393a60f1a2c4c5890f6d129629f8d1d09492a2e4388a5495132a1459245958a221392245c88f0b2a122a543c2ef125d295e4578ab90f5a295a4c9c9e91325272656b89c893472c744d188b2870722f436388390c6208141c14a858bda1f9c4be4a83964a299a540cc2112d127ae4c488aa826320942d0881480f701ec09849cb939627aa53fc67b11b1219e433879494fb18cc0a9890e94f70b84279807a94f3064c50c47618ec20e4a53bc64d14d529d662583a7189929a63d681c09233287448c487f97b221fa511c97d144617b242bcc4b189a1b3c1d3839f10ad268e4be8a688ec31d8431347cf92fa268a1d1c3a30f6d0a463e7829090ff24c443f4a73814e118241ac8351042205a4a8c53f1262254249ec3d912790e5e45b82e109e60e5a505c8b705c213cc1c7441f883e10945054a7184061412537c8df080917c628483e881af034c06b85f0807f018401f453991662c742aa853894db113c4834a6b86c225a2534cb2514cf15543a04293915a22cc045829294cb145428788c888db11b44594a63917e1eda530c1cf008a019246cc6c1160e01a2118cbd911b108b6116823101d90a4e14980f2849f22cc288824e94bf03a42bd449b82fe126a52ccbdb0bd11c7e20b8cd50e3d251627989448edf128c4f441f5817a07d4037420991661dbc1044a57931e25ea4a8cc59188621fe4b4887f123f25445f647458cd6251a298c5710412023c48f43cf8e8a0f3a057c8ad011a013423580af0a61295602582a28b570d642d54a5386b20b7419d44778a760f4423b44478dda111c48043c7878e214456785e68ad715ac1894a0b941622c2528c51f0a3218c2524c61f033e22c2522c5110a2e0d6a509c0310ca928464d18741109227b62aa840293d322c402682a1014d200645a85e7157209fc37f88ad148a20042f549c992da1f9c07549c392f61f9c335499f8956127c40d494388521ea2389c8b908e2189a0fcc6a703f1122e45c87130915100e58d897a87ff100c49483fe908715e41fe88428d672c944a746758e0e267a075c0eb10a22b3c4c74375916e1acc43d83750ce91ae635c894286e7197c35386bb0d820dca4adc65f0d4e1aec0fc8372929b27a445e42b18c860ac243fcc0910fd22ae60488aa8da730243694895980e22aa366c8950d9924c644a8bf28d331a6436648d98d322fca1cacb3d0729212659e884886530ca4589400b8652002a05ac0b516251a9e05a8b148cbf02d400545db8bb6197a335c5db0cd517b62ed8b10878f0f1c2f6466f878e1a9a075c0eb0bd905de0bb866e90d324c445a47f3861a1fca171c2e3116d16364ad858c8b2f165c45c45c18e0e170237fc94d1169174e41c85d28dbb007c434449d893a22ca025c30f00950f160c183c482370f2c08d41698cb205a2008c01114910a1e1da82868d531b74354460982e2182220ec6ff0839003e0bc800e8db72b8446c8ae28d571b6c38786aa92871aec4a1437393160dca4a1c94306e526d641586df1029190e07586a6860f022c04e40f5860e2d1c39c89b50c86284452380eb01e926d656783288efb22cc58e855514491b064598b1b0bb22892183c5b9060d16ae16e80a0860f16ac18180b516921ce4321877d060d190e0058b150d7516ae2dc85ab0d4e02d40058b490e721aec07a8b148b5726d40758a45148e2b3c19485ab16921ce405986c10536190a4dacab902de22c2360cb1b1166002c36086bb0bb22c1c58947018e0222e201fc03f056917be20a85ee83fb004c0fe499380e20ad2496c113125a07aa487c341095622c40df890f1209070e0e1862a930b07bc4e4486d87020f0c436483f855a0f0450947b587b21ed22f7c9c3107d033e23580cb019d158e456804d133513fe0cd818d09f50d9600a800d130a0d92073c8210bdd039607380e5136a11aa1d2c8bf0c060e940e040e181c213fa225c56308963392453c02100320a042b8807903d217c209bc8ad01660a6c09b473d88c61cf22cbc5970f0e11fa448cc210d0e224202bc993114e262201fc03f00ae03c233dc4f5079607bc4f644a18b8e16e41374445931211144a8867a80130f042508008949f251c50e87a112bd055e0ab88108d3722dc1db869a949b208c0a98958949722c402684a3108d129e45e82eb094d00b6151802d13a9292600a82d70ff9053645888b505420534139455d916e01dc2ae492387420e6c4914a43861a05fc3f9467d8b7222d20f6c0bd03d9092633e82491165290645788270649282e505836e947f2f941b086d0947b0b7415a4a19895611ea49ac6e7126901b63c7806c929b05bc13c494380d2262a0e5c8b102de072a498c823126121a600c802112350536458814d11ad1cb636289428d9f28643a744ef929a312a245c8b90d8e) (ReplayFast.packedGroup 6 0x11246148c3f12d901d62dc88b5115a0a84059807505020f8a066c3f5014101d62dc88ad0e9222bc1118427116a14ec0c0833702fa05e454988b90dfa0a8405983351166039437786e70dd61bb41e6813700ea22e4445851f115e22b4300887b104e1e440ad80e704ae11040684075819a12b407983c3011e01d41ce41379526088c45c84270b7222d407286eb0dda0f3437386ef066a22b43a488af0a76060419b81790dfa02cc11b86ef0b7222d44598137152622e421386fd0a6614ec11188ad009a1d2445780b30c02209c3c8881b01ce267c41b815b04ae1894166834d139e03fc07481ae846f033403a82cc81a3162c32b40cd8b7222b445a88b3026e14cc29b892101fe0344066865506b20d742308a45141a051411b4075952622e42158c3506c22f4407a85b91692291c4568749157203ac32181f913161a645f2893f138a1b5445a8c61196623544598137044622bc3ad86070d6201d44d18acf131d01d66598bd118c214ec6778bd90d46247c3bd853f09ee1aec65d83b11076104461f82c518521a7c60f8ce700ea2a2c54c41af88c229143b7415b8ee61a542a540e58b7222b43a488af0446109c45a853b03020cd4459817d02f22a4c45c86fd0a6614dc05989df104e12240d7851f1106110407288b90dfa22ea072c3430b161dd444085b70b66195c31583c30ab214341728927095a158c4098a6f0956049c0a182cb02b603920d7c5b9115a1d2445788b5084e14ec0c0822313be209c2448335116604dc0be8179152622e437e8537152e0134059842d0686189416680fd01fe12fc1e185630962295446f86f905ae26a424b81af07f912fe54988b90dfa2202220c46300ea1c221a1c5b9115a1d2445788b5084e14ec0c0822313be209c54988b9066e0cd44108829091222cc09b817d02f21bf42998537009a02cc3ac8881078611d42b1885d000e0d0a216c8bb11710d0e2588a5511be0b5c4d480a107fa139c1ad433790561b7c26a4335844616e44568749115e1f6c19a85b312010cd62dc88ad0e9222bc21684891056088c3ed88b503022a4c45c84270dfa14ec05985b311022a742db83c30f4a10ec256881305ca03440668127066e0d0c19a442d8b7222b43a488b5084e088c45787db030214ec4ef85b31201109e2dc88b5115a0a840598492879b21ac3d1813b10b10b3645682a1095a03cc1e189da84af183c457422386c22a4c2dc88ad116a02cc45e88b90dfa10ac61a82a105020f8c0be8179092614cc29b827b19de318452386430e922ae407586a716920f2c21684f511661b041b9898b059a16e445a88ad054202cc45e828107c605f40bc842d116613d41e58a9311721bf40c084930a6614dc0fb827b09462a5c026874910ce1a3c25f86fb0dde1104079822309ba017452a82eb079a0d4c213874b04a2095a166ccb3059a1bf445d42cd97ca28fc25f83c30df6110430986ef0dda03cc1118bd1127e271436a88d5059a0aec02e88f10c710b365458a55183e0b344b484cf0ef1088e27a817d02f214cc29b81f70502128c456804d054202cc28f84c310da0b3417780b110460d4c039825104461182220c8bd079614cc29b80b301d2110426182cd13a2208a37dc3c3110112fe45e83cb09462a5c456804d054202cc256892f00c20a5c07e80ff08820bac1748a65104612fc1ae848113ad1a3e45788270c0222e437e87830dce1db40a788350ee620f437d89fb0c1f0bfc34784990c1d10b645e83cb094610b44508a90953b16cc2db88e0953730ac5384a99998e1ba24b6c83b133214744b64a97915a02cc1df810109592a5648086c28d4b0f0c25643a193060e6e1cd83a111911896312862707861a92549c8b70b7222b445a82a101661a6c1bb837910460a041f1496d8e2e25b24e5ccb3139513de65984f68fc726043f14a91815e1c8a3bcc77912ef32cc45e8cc90a3a25da1f4c4f307d115ae243856a8f931a8c3e44a85985229ee5388cdd19be1174390c52311aa30fc32f853f0dd21c6c53883b119be10443fb82c50ed21c820e4c6b503920ad2352c08f124d13de35287bf0d3e0b1427b84108fcf1f9c51d486f996630fc32f853f10de1ba465d871b10760ec462683e50eca223616286b11119215e16284108f9330a4538429f90ae000c14f4315862a1f22538c523187e235432f8806856303ac3f382b0945f1dec403c7170a7e201a511c7650b11272e65d886e894b1b543bd88d5094925b61d88ce712da0f924c9c151037d25de35d880692db1a7c162486f99661a943df869f058a0f9427bc4f710a31c6c35d851d198d1c8641d869f19761efa38cccbb0d490a7e6258c4d0e9e0e9c1cf829e8d171a2c6724417882e1c6236cc41719ad1aee43787188d4b21bc66b465f988a316a291cc430db1144e6218c5a8773197c35d43b19a3a1c82195cd1d0d490b1668e832a80170ee4194830315ae179c4288b0f04ba262c49f89691886316429f886f19aa2c943a08bd917da26246148c3f18aa0b1465d8cd119d2148c4bb800b0d761b2c34c852d0daa235438d84f70762144c6a3472d817a264a03dc07b116d10ee39682b281c710ec1ff80a501c50a463e88290918f234446288c6929b29ec45b489181d6288a155c2ab145d219e32588668edf29c445945ed8b7222d22edc76f116105c62f685da80970034025416982e2))) (q (ReplayFast.packedGroup 6 0x22d4150804d0b8e03b404784ad00c205043888c610a6614dc5a488af09ea133426884cf13f20d8445e87a3098a2c1c5238ab901d62c3c4428cc717ca32cc5188279001622b4150804d01da023c030871109ea133445e87a3110a1bbc37585b30ed62404153847f02d218341778139068a049c3f283fe801724542558127120a029c23d822b159e1f9c177815300aa2c6c2ad8633186a0ad43a78b250e1a0b7409f83ff080a0844107831f09020c641c98b31097a2f441f486070e8204442768c1f00150c9e0478711117a2214377835505de1dac23f41418b7205020b1c133064e0ffa0a0c8b1115a22bc33e86c919de0a8463088bd0f460d8427a8a310cde2c1c05a8a47157203ac0348b0f110a01346638be519662d242de86b913162f44368893f138a05042b08915024e20dc4198acf05de058c26983d707b2235c13980ed05ea208c047808d0b8a01643138b1b117230d43de8b25053a18fc1dd804882c722c445681410ac219f4026816306b622e438888af116222b445e87a3028219f40b187df091205e455c8a310d92245456785e70ac2049c17784ab06c22f943378b07016a291c0758b490d721b44034898b0b7a2f4449f89c519de0a840fb8c6109ea2c3c442804d198e32cc2728c3507b610ac38a85c7045a018458d86b10b12063c2768a1117b617a42f28c2b1156071a1edc4f5186a28c42f382ef06c22f943378b07016a291c07586b90da201a44c58bd1127e271445886c919de2c3c456804d198e22f465988b718420b842bc896907fa017c0a1852308c21edc15a88d506a22844001830b09621a8c46b899b03fa01dc1ed808f0ec101263a0856509da1a8c0278c2b112a30fc291865f0092235429f871e86b705e445682a10106235c2288822838f11bc2134163916222b433e82a103ee1282005c00b0d461c2a0a0c8b9116220c437788bd115e22b433e85bd17a228c43378b07016a291c55c80eb00d22d244c586b90d9233bc15081f718c21e8c27a8b0f110a01346638cb30e2221840a084d3098e0f5c1ec883f11ae10fc139828304fa0bd441182bb1202111c30683c50272071c1e183bf06f630d40b1842b09f617843d082f714221a7460f872b0a8207f20e3c8ad009a03b402c821b04a20d5c1a882ef0956141a0a0c711116220c445e88af115a19f42de8bd1146219bc58380b5148e2ae407580691692262c35c86c919de0a840fb8c610f4613d45878885009a331c65981c70106132441f882f02fa05e417a882308c6235c15d805d186a22dc60f8431087e2404223814101ee10ac141827d078a04e41e183bf0f9613ec27f837b0b1217841ad482f915a22c40e380830cfa0a8413988d7057a16cc4804163850607dc45b81fd00ee023c10d839308fe09440b189cf092e0e1a1adc2f714221a720e3c8b1115e22b433e882f05ea071c0fb84f509ca22f441886ef0542221402683c1077e16cc2e38901088e10fc3068139050609f41ff815d06b6232424b8453139e18ca0e3c8af105e0bd445888ad0cfa07dc27a84e50e2220c437782a1117a221402685b30b8e1dac22380ed00c210fc09c808f050609f41ff847f02ba071c177835b06ad20be45888ad0cfa07dc15084a08fcf029c23083508d930f4452145bd916222b4150882b0b7a1e8c36f87df04e50e2e364838a8fc7180c3f14389948e22b451889970bde0e223e8c5b706591f2605a83b88f7f331c45e8cb314ee2a122a6c40f199113b652387d1115911365a4894687b72c6c459818f19662c1c3e48c2b187e197c29f86e90e362c6c4598cb3146215340248cbb0f7e33442268ce30d1613b41034049946220ec024868f07b5046666e837b07ce04623bfccc71966247c29184a511aa1dfa3e8c18f0f911f3650886a28f930d843d4478d8c06070400282088e1330d435187088eff331c45e8c4b113e10ac3c6886e8ee70a0c1ad456b879607dc27a813504fe15aa3b7c10d11911d2665985230d0a2354024871b197614343df8cd10d1211346258c4d113e338c3b286b0834b22cc14d81e9003e00840d2890d04110c5e45783168e6314243984709996622dc60f8a771852148c61f88d50cbe14fc4e586e910761c6c6258c4d113e0ec43b3888d07c91bee1b089c4831f2c1c51885e712f6063a2b5c8990ad51be637e88ba8db3253c4f683948bf7264445a40538bf61e3c02945ef8bc22732281cc611075139e30185ee831f140c0c784e6830b0ddc1bc81848d2b32f436c468f8c0617843674657838219aa31ac51d118118ae344868a862f20bc18b460f8e2222ea2a5c60304b1143638d877e89db180c02744e7960e251c4e685ee839f073c020c2a1008113563cc89f087370ad4240839a897f0a84515444b88e22032220cae115c6233c3db81dd0735109e61f8426851313b414440cd87f20332216c46f084f110c1b6c6e919ce1a7c36b883b11aa32ec20b8cd106d90da61b4861d066d0df646f8a0483af12041ae81d686d30cdc31180dc869b1e44300887b104e1b0c35687cd122a1c143e886348017112c0054343816609e219ac7e7078d0b1e677869e849b1b9c48b424b849a092a0ebc1d7058d0b2e5e8887f0f91095e45c870f06d108de0bf818113bd088e38888a5134901d62d68074835f25ec53189c2826f2b3c1be40e5878a0ada068ccc9117a30d453b877b0a7e) (q (ReplayFast.packedGroup 6 0x33bc45682a9009a331c65981c706a204f41af835d040a15c400f81330afa135c4c088b9186a0d6c13282aa83af0c2c10f403f801622cc456803f0b5e17ea01fc361146219bc58380b500161df43e48b4913160fbc51f8be5059a22b401f85610dbe2f4449f89c5186a22e41df83c118c222cc45a81e919de155458e8a47198e22c46598ab901d62c3c59287410d462f6448f835515720b34456803f0ac21b7c61a88b907823184518866f160e02d4005877d0f922d244c583ef116622d40f48cef11620aa458e8cc719660eec00d801f0266090c2be898106b6125c0eb43bb996631841b08a310cde2c1c05a800b0efa1f245a4898b07de28fc5f282cd115a00fc2b086df17a224fc4e28c351166155458e8a47157203ac5878b250e822f64351891f11720efc1e088b503d233bc45882a9198e0eec36f8b49148e2ae40758b0f164a1d043518c61196628c400e8021000a1d3c4c0877b0a7e0db461f8c2b132a251c335834503810eee193842b059e12843bd82790a7e0a0c13e837b06da30fc6158995128e19ac2628a5b0c06297a1aac8b7183e10ac1678c290ef609e461f853f06a90c9e63083610cde2c1c05a877d0f922d244c583ef147e2f945e8893f138a22cc2aa8b1d148e2ae40758b0f164a1d045ec86a3123e22d46778cc7184230a461f865f0a7e0e0c1b08ab919de22b43018acf064d0e0e28481e919661d3c48d835586da0a0c13e837a868b2b3c52b403f801622cc456803f0b5e17ea01fc2cd116a22f43d188b1115a002c45982a9009a22bc01f86ef06162454482814b043d00fe00588b3116222b4154804d038e0d4409e80a7007d087e10f84b0807f22cc45888ad055201342e3803e840b22cc45888ad055201342d7803e838f28c43378b07016a002c3be87c91692262c1f788b30aaa2c745238ab901d62c3c5928741115e0b3463088b503d222f43d18cef116222b41548cc7196612ac2548497122a1b7c5e881c70036007c09982430afa260445c8c3506b622dc60f842b0d3a13120e3c34517ca28c43378b07016a002c3be8b49131622cc2aa8b1d148e2ae40758b0f164a1d0432682cd117a1e8c45784ab122a1b7c5e88bd90d46247c45887c907de28fc37d8c6119de0d8445682a9009a331c65988b9186a10ac291877b11aa14fc3748383117a22c400588b51172220c5f28a310cde2c1c05a877d1692262c4598555163a291c0758b0f164a1d043268bd117b21a8c48f87c907de28fc37d82cd18c207a43d18cef115a0aa40268cc706b2071c1aa8c2b05de26543168631128e054c102878d0cd50e0e23c866b128e26546158c3f10760db42868cdd19be1fd40f38acf009d0d6e51f8be50aaa2c1c52380eb161e2c943a0864d0df62f445ec86a3123e07a4456822105060d6c610842b0ef614fc1b68c3f185626544a3866b0a2204421adc4c50a221a743fd8386868b2d2400588b30aaa2c745838a47157203ac5878b250e820b3445e87a3115e12ac48a86df0d4630846148be5146219bc05a877d131619345e88bd9123e22c43e483ef147e1bec6308cef06c222b4154804d198e071c23c88b9186a2b3c193ccb318c219bc58380b50efa1f245a4898b07de28fc5f288b30aaa2c7452380eb161e2c943a0864d0df62f445ec86a3123e148c46a88bd1106308461488b503d21e8c4568cc70bce06bc4a389950d0e197c29f86e90e92131438d87370f6e0e0a0e3ccb3003a008445c8981186a1d3c0e342cd916228842dc88b1093e11f418688b508ed087e46b899a801716e400540ef8b461f2c077400b916222b400588b504fe16bc2b4421184fe04d427a81f711be1ff444c816182c628f2051c12d01460ffa0a0c4ab0fcd047e0bf83d30fe501263e2813d0c09002e2dc88b9028222d445888ad09ea134402685c70092099407388af00920bd445a814104ca22f445688b1099a13444fc87a30e22002c2b088310b8e0d845f28a310cde2c1c05a8a47157203ac5a486b90da201a44c586df17a224fc4e28c35077e0f0c63085330a6e33bc5878885198e32cc05588b7183e10ac2d984ff11de25a43bd89010d6214fc1e2836d09f630fc2f08c2905ee1f32073c8d1118a03da055c4f502c6118441886ef115a0a843d1804d0b66111c09c83ff043e0abc0b0848108be23244e7811f0a5d012645e88ad116201340a084d113f21e8c45784f5116a0a84388800b0ac220c42e3836117ca28c43378b07016a291c55c80eb16921ae4368806913161b7c5e8893f138a30d447686eb077e0f0c63085330a6e33bc4428cc7196609e413e837b0092227c45f880f02e21d0435188950ef614fc1b68c3f1852307c610872b0b660b34153844702721f2a024c6eb10621bbc38888bd0f46133427a8885009216cc27f8901054e111c306813907fe10f4329862f095629cc4e7404984fa1bac377853709ea22f445b85b312020a9c223860d02720ffc15788fd08be02ac22c848c8017050445a8711116222bc27a84cd09a2133c4fc836117ca28c43378b07016a291c55c80eb16921ae43688c6100d2262c45682a1117a1e8c6778b0f110a01346638cb30b8e03b4030808f001609940bc82f502c60cdc073846117a224fc4e28327122a22042e284ab024e20dc3c08351159e0bbc34084b10ab630d44cd805916361ef4592829d0c7e0122005c8b1115a) (ReplayFast.packedGroup 6 0x29ec3bd8c2b0a7e265437489470e361f8c335403f86c22f945e88a310cde2c1c3e480b5148e03ac03486cb0da214b44c0800b198e262c49f81b112d2071c01f401b8a761b22007c8ad116222d40078135090e009c13f816f0ad206ac05e8210801f0d8400588b503ee22c445682a11692318427a804d148e331c45e8be5146219bc58380b5115e2ae407580690d72262c368800f117e203c03080ef035205c405e80bf025a099c3a088df023e057439d864d0df633bc384400f86c22f94518866f160e02d45a48a47157203ac35c86d100d2262c58788af116222b445a82a118c2002c0268cc7117a32cc0078a1d0c060bdc508864d0df6006c1868cef186a028c45a813702b9028e5e886a317b2247c53d8c2b132a2b3c1b3401b86c22f94518866f160e02d45a48a47157203ac35c86d100d2262c0078a1d161e22b430182f71422193437d835f115e22c445a82a10016013445e81230a5604dc6778be5169228c43378b07016a291c55c80eb00d2262c58782f7142219345e88bd90d46247c630800b198e22f46598c3514f630ac4ca8acf06cd003e1b08be5146219bc58380b51692291c55c80eb0d721b44034898b115e002c45a81f7116222b41508c6109ea013466388bd19662604060853b19de04dc5e8893f138a006c377830b0b5e03b461a80a30266003c0e384b105960aec02c8c1f1196086c2db8265015215644828914814722b4150804d01da2f94518866f016a291c07586b90da201a44c58bd1127e27146778c61198e22f415a874f000a1b5446a871707621044162869f19ce1ba429f877b112a1a8c2db85b3027a156458e8b1b122a158c11788231209006e1b08be5146219bc58380b51692291c55c80eb0d721b44034898b116222f4456804d001622d415088af018204dc5e8893f138a14ec677898118c2331c659801b038e1a8c5ec891f186a1efc2918c2111aa10ac517401b916222b445a82a1009a002c06080a301da023c1b08be5146219bc58380b51692291c55c80eb0d721b44034898b117a22bc09b8bd1127e271429d8cef0a6e14cc4c08c6109ea331c6598461056a1d3c00d835106ae001424b82ef186a1b5446a871707621044162869f19ce1ba429f877b12d2225461086a30dfa04f458e8b1b111e155411682290ab61d0425e811102e1028e0fb84f5009a02f405f826711be058c4d4801b014504de29d86df105616bc19b8237036618742d9855908ce0acc21d8a1700020b940a0831f06420c6c3da83df13a903064c0836117ca28c43378b07016a2d245238ab901d61ae43688069131622bc45888ad116a0a84630800b117a1b246778c3502ba06c40e382b5026e0014187830b027a2c6c0c785630181071e58380eb161e28c450d8a11159e179a0aec8b50dbe20ac2d7823704e5048e1af801d117a30d445a86c919de07dc45682a118c201341a88357095612a40e381f709ea02f405f89ad11be048c270818f05e2028c179815d0a4a14820e3c381087e09cc085810d050606041bd81b11056100440d41b197a22f9432686fb0d462f643bf418f817a0df446b413d81d62c3c5188b250e8221241248656826f0ad445888bd001622bc61a88b50d9233bc1b08be5146219bc58380b51692291c55c80eb0d721b44034898b161e22b41508c61009a331c4d4801b027a04dc051882b04e62f4441181b1127e266c5708acf138a22cc58d85e7031e00fc50885e5112904de23088b50d9207dc45682a109ea01344d4801b06a212ac05180ed04e60604411881b00ba0dfa051c1f709ea02f405f88d71046237c0518614807f32cc4c0874f0949007e45a853b0fa5002e2dc800a8037118415a814306ad002e518866f160e02d4005877d0f922d244c583ef147e22d445e82cd0f4633bc1b088b30aaa2c745238cc717ca22c46598c61007e05bc0c088af157226d40758bd1161e24fc59289c50e821a8c5ec891f003622dc60f8c29117230d42158523187e1dec46a844310761ba41b6850d19ba337c34487f70fea1a140e087451329006e45888b5007e05bc45788bd059a1e8c0c089b515723184518866f160e02d4005877d0f922d244c583ef116607a467788ad05522c740268cc71966071c1e183c10ac222e461a86ef11061c4409b801b003e04cc121857d093a26041ad808f092e0d740eb4137996631841b08a310cde2c1c05a800b0efa1f245a4898b07de28fc5f288b1116a00fc0b788af117a0b343d18181136a2f4449f89c51166155458e8a47157203ac5878b250e822f64351891f115a071c61a852311aa22e41df83c119de331c102842b0ef614fc37481370ef614fc55c80eb161e2c943a086a3196628c400e8021000a26041b68c3f185626544a3866b068a070209bc137143a180c17b8539132a30ac61f883b0a1a2b3c0274137916a05bc55c88b303d22d2445682a90aaa2c745238be5160e0e0c10482b5187e06b445f8c2b15c204da102cbe50cde2c1c05a877d1692262c5e8893f1166155458e8a47157203ac5878b250e822f64351891f06c21f241f78a3f138a31846778cc7196630841938c29003a008461f874f130210b20ebc9cf08fd071e45888b5007e05e400588b3115a01340eb8509146219bc58380b500161df45a4898b116222d401f816f115e22f416687a3030226d44598b1d15721f241f78c6103d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1140e38a310cde2c1c05a88b70e622ae41e38069161e0b845468c2117ca04940bf817d104630d4677873d0cf20f7c299853704da14641d7817516922c6c35c898b164a1b443a0852d0796147465981d705c2147465989e108160b2c198893a83af0d4c18d8319059615342bc41c98b7222d20d9c4350902077a01fc5ed0b7222c400581b10946007c022835f038e06cc09283cb06be22dc17084a3007e0a8446b85330a6e0f8c014827d001a0f7c33c83af0a1e29943a588fd03bd06ce2d688ac807b12c401e41b1836216e445a41b18b5a007c00581b31162128c022835f038e208c45c8711024a22b446b82bb02fa22dc1708509079607f41bc83df011e11941d783b50b6e0cb40d886ef0ed625020d8c5610fbe12b447b810b14ca06c429b8944836716e400f800b116206ca0e3c2eb06160d4a0d9c1b3116a07dc45b8871024a0d7c25182a111ae22e413984bb0e22133c299853704fa00a403b89f7036106ce2d688ac805312c401441b183ee22dc170850900ee23ec2ae8393011e0ebc3a5893b11fa0c641d3858c82bb22b415086df010e158425686df10561f7c017414982ba22d200fc5ad003d02ae45182b480471c444438962803f16e4055801f19de22dc00583cb116222b40268a470a1230842518be5196628c43378b07016a22d45a4812503ee0a8401188b9186a22bc55c8c61078e01a435c898b147e14b41b088710cba235c3a7817b0daa0f0c46a8149196631846108a310cde2c1c05a83c70d7201a44c58a3f0a5a1b5446a8cef116e002c5f286df024622044bb82230a7e2c6c3bd80a314ed05265e8893f12d21dec29f84f7197620ec61f8c290d46028c0b88b1b117e14640a8859908660ad205fc061017d02ae00588b10b7202aa011c2a1004502ae1e588ad009a22dc28484a3116a04940fb82a1004622bc438865d1172235c0d884c5099e14cc29b817b078615841df86ef01561bac3768711116e0b840fb83cb0a1209f43a585b3065a0a9c159893b07fe23f409c820f096a061c3c58831101a1c0a055c279118e060420c80ab029106c645a8125116e21c446b83cb0a12197415081f7055a063c13a827304fa05f4411846300ee07d41c9839b11c905ee456804d125e01844e3402383ee142409a802304fe05bc44c81c8817f0d8c15a401f916e002c45688b10b7205ec1e588b5003e02fc0d888d6807f22d409282a1007e1cf20d8c463062906a60d181e6801716b40054171960e2ae41e38b0f115e05c417b8140831f0a0c17c40c1986a22e4659874f0181058e45b8ae115c6233c22081dd11a60e5a037c8b509ea138c0f683d700de259a0a0c741101e2c1c5088741027b07fc2c4400b801622e2019c0e713020d7c0198a60826f19bc58380b500d228942a582b0823f25ec1c4411982de09fc09a848703560842075cb07148e03ac5878b1b164a22cc518866f016a01a4456894f072a17bc33540e799ba337c2d4898108b2042c3b740a3960e291c0758b0f164a22b4518813d0e82212400282590c0619aa037c0bf031d00fe05f817d04e5003e0ec81be801716e400783c3116a002c37788810dfa22dc08f8316801722d445688b102c622d40fb88ad11620b3c0ae88ad116a0b3c0fb84f51162013409b80e71162002c45a811f0dfa003c1e185b31102240415e803f0a6622f400d81231572046460f88ad059e07dc09b827902fa118c1b08be5146219bc58387c916922f4439c86d1016a291c0758069131624fc4e2842b19de0a8461a83bf0782318405188950d46071c0378a5b0c0603a415a81fd1046237c16840a399661b5446a8cc7160e1dec29f86e90e360ec420882c50d3e339c2d4898106f605d408581db057e05040514163915e09fc167856882bb09fc37f414184822c6a09bccb318c2047c21588ad001e30d41b08be5146219bc58387c9169222f400583c3116222d400d803f02462f4439c86d1016a291c55c80eb00d2262c49f89c50daa2354587853319de0efc1e08cc704fa0dec38b83b108220b1434f8ce70dd214fc3bd88950d4601bc52e8a5b117e177c2c48a11159e179a08fc8bd001e0f0c45888b5003600fc0918533115a22dc610811f15720462091c6df066e22042d9870f054d047e17084f5090e009c1c5411986c22f94518866f160e1f245a48bd10e721b4429688b1001622d400d8cef115a003c61a83bf078231845238cc7117a32cc05a80eb00d2262c49f89690a4629ec46a8c290d4601bc45f868f0c0603063bd8981100d01be58380eb161e0bdc0b88a110e82233c0ba403f9162002c45a801b19de07dc45682a116920d840078c35077e0f041e18c61148e331c45e8be5196628c43378b070f9202d40ae80ef17a22ae439c80eb0da201a44c5893f138a00fc37e842b059e128421f817902fa0a0c13e837b018206c201fc8b1116a07dc45682a1094222dc1708c211162002c45688b5054203bc55c81f7001e0efc1e084f502f205f4231873d135a02f403780770aba07b41da8b1b023200fa077c277116903062528969183e118c06084d9135a023c0f68269163604f2060c46303fa26b201fcb07148e03ac5878b2506c22f94518866f016a2d2435c86d100d2262c458800b116a006c67788ad186a318401f86030cd621240d8400f8b72003a051ccb30dae23540758b0f164a1d043518cc7117a) (q (ReplayFast.packedGroup 6 0x8162d785b90ad1047e43f805b1852047a100ca7d04c505de55c88af1462337466f845b0fee1fd40e081e702ed03b645882a9045603b20ffc823149507f652388ad143a139a09ac13504fe25820f4c9a30f65077e3db842883b322d42d785ad0e8d075e2d687c3094104f60c0816f0279073e21788ae839320ec4ff809c835322dc17f81a8835f06bc45a41b182de073a0d7c8d705421cfa0d5c60908cd06a6341861682eb13a42ca4169943224520b0c8af0c1220ac371413d8ffe22ba08fc77b187e14fc075c449014503060a58904814720ec4cc871b07621044162869f19ce18d204ec687112501be4d9865e80b730d42914057916a22c4411814c80a7203c09e4051960e2ae458d866b116622bc5278366803f17e40b4400b9162002c00f85b9115e0044243813509ea22d40fb8621025e09fc0b78a330422226433f8053007e016c15a88bd07c212ec16e883905320fec50188b308b6098a01fc13509ea22640b08750803f007c0fb85b91169007e45c85ad003e16e45a4401f801605d402b88b1115a1b9c04e86f9116e13d41e5867d1176229431c8a090e1e0a9c0608cc900a22c6c00f8a310cde2c1c3e48731157203ac1f7853b19de308461a8a4718c2197428e8cb301461b34296811f001622c40ba805700de027437c8c2100a222dc3988ab901d62c6c00f8a310cde2c1c3e483ef01461b3429686e709ea0f2c33e88bb114a18e4504870f054e030429d88350a1e33bc29b8533186a291c630803f196613c441585b7107a2b3c10084b311361a5c34885d1118e13bc52e81630daa270446a8bdb12a225da08fcbd117b221fc2918a7111aa30a44bb853f0ef6227c347876906d619ac124891081830f2c20789390af10276005817500ae136c45288ba80df22cc45c80518cf6229445d403f8b5a22e400586f9001622c40ba80570dce318461a83cb09ea32cc518866f160e1f2405a88b718420b843988ab9078e01a403789331176282433e867b0c721c3c29d85330a6e2c6c075850f054e1fa467785bb102a24541f7824d17a2122441488f7107a2b3c34c893b0ebe14b421c86d511aa25dc29f877b10fe00fc0d4805080df24cc26d4005928e0274002811e80af002c02b86f91171015e2dc85ad146219bc58380b503561df43e48b4913160fbc45a88bd001620e437388b705c2308458e88b318c2331c0ba84f5116232cc456893303da01bc29d8cef122a0f843d387ed157222e461a80a30f0628240918a290d9a285c5e882b90a5a122443f8a6f07fa148c39088d5185222cc2aa8b1d160e0f1c5878b250e822f644568a4700ae17a44a3866b117e180c06041ab917a002c41c88b909161b1c44788bb0e1e16dc25b418b89320bfa083c70d08b2114c08341758016183c45c41698c3a05a204ecb0711662c742aa809c821b28c408641718cb20f12086c171117e2c1c5188ab9078e2c3c4578a11021a068c2c44137922621b208fcab91462295c32b410d960e28c455c83c7161e22bc0b88a69142102760d7894680a32ae451885e7160e0f1c5878b25115e291c01f8a1d0f4216244af8021035e265a01fca310bce2c1c1e38b0f164a047a01ec82b142d007e52388ad146219bc58380b500d2289409b82b1049224aa005c5ad001616e445a400b801622c400f8135090e09fc0b781ab0ad5007e00588b1115a22e401f84f50796197400f86fd00a20f0c1df83c111020b3c377810d03ee049402684a309fa1464299803d08c2094c183403d82aa071c17481750366062c04e808d007905d602684a3015615c4183410d91662c6c6598c61003e002c45888b9085630d41b08be5146219bc58387c9007e13d41e5865d00a216e45a483c30c262f4439c86d1016a2ae41e38069131624fc4e286d511aa1bf4457801b19de028c3518bd9123e1dec29f897709ee223c27f8cbb11de20ec61f8c2b159e13b2028c8ad054204941e584f5094624bc175887d124e12b40bd8051021a042c1af81b313aa01741c286390a66299201fc03f0b7222d201fc8b1001600fc09a816f090e09fc0d5856a82bb14c445940639166054414c851900c500fe0ae88b9007d05762dc88b4828f09f43b9403f807e16e45a4403f9162002c00f88af0b5a13d41e5865d007e2f4400d8125115a01345238a310cde2c1c05a8ab9078e01a4251851d17ca32cc4c5893f028e180c1af8171038e2f6435188d7123e00f41af8003115e16b401f88ad009a10ac3838c61094628c415d825f0fa2221c0ae83c30ac21bbc480883106a60f14225414786c22f94518866f160e02d455c83c70d721b44034898b1162002c00f88af0b5a13d41e5865d007e2f4449f89c5003633bc0fb88ad0542049461a804d148e10ac63084a30a3a32cc2db85c70b660cb40bd83bf0782158437786eb120208fc15388bf034a05c42858bd90d46247c3bd853f028e04e40b485f31992054c1b68959187e30a460f817d08c601c451c403d904600f20aec8ad186a1dec29f860300060d845f2866f016a2ae41e386b90da201a44c58bd1127e271467782a1009a291c251892f095a249c4cd82ef00aa023c58d87130cd609244a38995185630fc1b689bd037d051e0fb83cb09ea0ffc44c8435086e0e1a01fc8ad0542171c33a815d078605ea007c147001d007e0e4803f18c222c400584a3003e0d7c0d981b10796) (ReplayFast.packedGroup 6 0x18243518895014501066108041027a08a4308404183c60d7c45e88b1186a0134251803b00d62484299853701ca22e4630853b19de00a46648bd10d46047c3fd8a750366232414f810b008201940c08039142906e6351811f11621d3c36785db030206e210bc26d0c8a25744ac88a91201078e03580d10a761b9c45c8a0911761c3c15385b70ff1050644a8a9a81d7240437e88810b6e0acc3568a370f2d028e6308a31085616b43bd8a470a7e2704224859d0145039643888b1036200b4150816f094601341bc80bd00e2176c396847b08c20b6c1748923039a0c2449783bf060901ee1708113086e121c45881b1054201ec1d7879e81a322bc45885b900d624842e38148817f2354215877880d716e445a4029842e00ec45e88710cfa07f445880e5115e19f4150803b117203ac02688bd10e2002c413806b160e22c4518866f159e0cd45878b1b164a0394457867d0a7633bc15088bd007622e40758c35009a21c41b08be518c22ae42f380b500d2002c66482f50c3e188c30e84bf0bb62d2443b88d70d72262c0a086d10c9a2714014836117ca22c4518866f159e0cd458380b5115e187c5a486b90da201a44c58b0f16362c9455c85e7028219344e2867d117a188c30e8877186a002c664842b017e1b5444a80d10c2616cc1e18a8713dd00a6610802f11021b7c4808bd10d460aec08f80290e9d01ae0358379114a208c25f85db11ae00bc4ea888100721bac2dc89ab07c617e447f406b960e22c4518866f159e0cd45878b1b164a0394457867d054214dc299853b124222f401d88b901d6128c438836117ca2ae42f3800b104e02d403484f90b722d2435c898b02821b4432689c500d60d845f288b1146219bc5678335160e02d435c86d100d2262c5878b1b164a2ae42f388af028219344e28cef0cfa22f461a800b199210ac05f86d5112a03442d986df0b6e04c2035c1e30576208c25f85db11ae12c401489d507c608fc01c828f00fa01ac3a641e3984233bc45882a1117a30d402684a318c222bc413803b09f2332412a86ef0dbe24045e886a30bf2047c520889f0ff629d400781e308c206fc1e58155084218e212ac5b70ff1085e02285b9116907f60ff81fb86f207b2017c8b107861e1c017817a81a33184005842b0ef614fc22480a3187e30ac2d68a4716362f9455c88af14622f444ca80d1041e0142075c00b115e282445d86e70e1e0a9c33e853b0b6e1fe2072c0e5007622f443888b103f62484150827f02de235c2dc84ba81cb16e445a40d198c2002c21585ad0ef613b429f8c2b187e03aa01dc8b904b222dc06887c11162085c4578273117230d401d80d104b22ae463085ad148e16e45a480e519660b3c45e83cb148633bc56788bd0a3a28c433783c70d4e0ee445b842b17ca307c664820904ba262c1f78a3f0a5a129453b84fd112d03962d988b70dfa1dd445786930b1621ec108882703fa0fc42d082550c920acc3eb80e4842f22c401d85b9116a0a8407741fd916e21ec14540d1946219bc58380b5001600ec45b88b9085630d4139836117ca096460f88bd11622b3c19a80690cfa07dc17588af1572179c63085ad05e2291c2dc8b490d72262c08686d114ee02fc296852301a233bc0bf81d6807722dc12c81fd059a22e437e85b3057e162c2d68a470eea318429d8cef085630d4139836117ca307c45e8a310cde22c456784a3009a0cd435383b9007632cc10b82d10599085e4578ab90d26082412e85b91692262c1f78a3f0a5a1b5446a89770a7e1dec53b8969112e24fc1ee884717a207fc13581810aee085c0de89d8807722dc12c81fd059a22e437e85b30b161dd443d829b05a222bc1088693104e180432485a105661f5c33083c500750bc645b86fd0eea1e6443285b30f2a23b432c88810b6e0acc1e7855085d709fc10241fd946219bc58380b5001622e445b82cd0b5a291c630853b19de10ac61a827306c22f9412c8c1f199222f44588acf066a01a416888af1572179c2dc8b490d72262c08686d114ee14b436b877b0a7e112405f8c29187e028c43281f10f2902fe005882711620a8402684a3159e2c1c2d68a310d46179436f85af0c2607f42d986f10b6e0f0c05f85a10fbe176a168c8b104fe0812167c5b911690b362dc88b4857f21ac3e888e285631b9c413853b0b660ac415387050f3622043cb86f710390ac637385b30b6e1fe2104ca3104110a6e45b887b0e0a1612139c27311710a0e24a81b386e206ca13cc47d0622126a13bcbd112e509ce37c88b684c70f2c20c42598b7222d4022c8b3053622f44588a4b0f8e097c0bc8722806f22c4251835f008a00dc0e38822800b28c455c85e7163a2c1c002425398420272124c8af0aea167a0d2c0190349090e16d83a0845f22bc4138a150d2617f42ba857e845b22cc14d88b114961f1c251804d02a205e40e3846d054508464578693042108ae4588a4b02f20a6c3e38711110215843c3892f05d6235c2b182a283e322c432c865b045607c44438711116a1e6441888810ac21e1c49782eb0446209c457802d017a0522111c8b1125e0bac177804d05421f7c25f88d7044600be017838084571b9444441ff83fe22c2114c8b103c20102111c8b1054224042cb87df0bb605ea10fc2b1116100b6458816f097e235c01642118c4615ca107ca1b0f5a0e92104c5e71121))) (q (ReplayFast.packedGroup 6 0x13cc45882ad10e207dc09288d70b72015c13a83df042609f403d402f8052002c3cc803b0046019c45e88711162013425182a11172183c03588af104e16e402b814d03e20aec17a87df120217e4520837903ea003c01740678b7222d202dc1b11161008e05180450052008c3d787b11355008e05188b1054201340118029117216cc38882bf0076019c45782e1117a21c426884cf0972016c2d6805f0ac21bac48085c7054e12bc0388a4c80b7028c45882a1117a016c251804d004622e42d98029110e1c4425c84c5099a026c0718067115e00ec4388461083202ac37786eb12020d4c15382bd095e0bbc46b81530b2e04da055ca310cde019c55c83c70d4e2b3c2f38a1d12fa097445e805b1162128c04d81b30c06008c014864b1172028c4308863186a27e42d98711057e308444385d90a3a12e426284cd01c632cc1dc88af18c214dc2998be519de00ec66485610456220458d86b30f0e1e1459283ef147e291c296866d132e193453580ab14ea1da43af83c51042088a055c77b0a7e0db461f8c290bca16e4226409b8046028c01488b910ce0112033c029117a00ec051809b099e133443880671165013e51886850d121a3c3a78a1d009d019e0f68066813722f401d80291172008c433873080cf009c09482a28047002c05185370a6600ec45e805b10e200a44fc84d1099e12e445888b9008a039415088af0b7207c443980bf005e01f4463839304ce0ea404d8067004603ca017c71111620a8402680ab05ea187451588d7005e220437589aa8157118444387111162128c026879913e21bbc37580ab06a6171c2d689ab05de21b40dd8153122502fe45885db04ca208c03b80c4814716e445a407b875e059202dc0290c1e22e2014c05b03ee22f401d802910e213e426f83790b72015a035c9b9050e22c415680e480cb22c41508871104609bc25f88d6805b21c4016405b8b7222d2020c2e109e6121c49e802708c500a601d806b117a010445c83cb09e600a406886930a6e14cc49088b1054201940728871008a01342d9805b09860de445280e3104612fc4ac846311ae12c40a982b910aa00bc01c88810dd6240415386490bee124440285fe80b72b3c51888bd007601ac49085330a6e01940728ab90bce19bc45883350d4e034401489a514fe016c4c586b31692044c448405b917a00a403580d1008200ec27983cb1172019402d806b124222f401d8041134a2c6c27983cb09ba28c433788b1159e0cd43538a7f0a6614dc03280e51572179c01480450bb20d845f283b9186a22e428e8cb318c214ec6778cc9143a180c4be86b3164a0fbc51f807b117a22c4251803b124214cc29b80e505421b7c30485ad0b5e16dc43b8881078624bc2568421122501ee5e8893f138a16e42d68b49148e1d044e086a300f5016e1b08be5146219bc4588acf066a1a9c53f83b90d26248426e805b117a00ec49085330a6e039445882a107960b8427986df0c1216b42d785b710ee22041e1892f02f6102c2ed81811259016e5e886cb0da22694299853701ca2ae461a8c610a7633bc49f89c500b62b3c2dc85ad1692291c104889680b72f945e8893f117a14746598cc90d460b2c44a8c2100b602fa03dc99502810196518866f11622b3c19a86a7077200ec03588bd008230d445c83cb05c213cc65980d118c214ec67785370a66248401489330df2282445d89a514fe1374610870f054e01ec55c80a30d660fbc0dc8bd10d3214b409e88b1005201ac01d88bd008222e4299853709e60f2c49986f91242137403d81b917a201342518c21146219bc56783350d4e29fc1dc89a501a22ae405186b307de1a642968b1b164a22cc2ec8a0911761c3c15382a1186a0b84659869318c214ec6778a1d0c060d7c0d9811f11620f2c27987fb053e29940df810b081a0784032411f8daa23544bb853f0ef6047c43f413d83c61b5446a89770a7e1dec09e887e83c71a4c44f86cf0b3215d40f541e1807207aa0dcc6090b6e28a209ec5b91692225a08fc897132e2d2433681138b86291a051cacf1462179c44885ad148d01ee1708113081a102403d4041807622f40f1887101a201ac29b8533124228c456780e51572179c051837903fe010444885ad148d028e01488bd007601ac49085330a6e078c07282110b6616845678a311572179c458804d09460a8443880d10c02209c0518ab9146222442d68a4681470104525815103fe060413587df037e01c419286ef03c2003c11f4041917a00a4035853b01a2078c02288b1054201342d9803b124214cc29b80e50422168410b8b49112e078c1b08be5117a00a4035853b01a2011445882a1009a22e42d9803b124214cc29b80e50422168410b8b49146219bc567833506e61b4402082110b66168430088270d2614ec38e858b10f61bf407581830c8e187424887d70cc20c9440d86650cee19c43318673052a11d41344041984214b435388d91316010445e803b124214cc29b80e5042222c402682a1027a1b7c30485af0bb600bc43b888080832f4461a8601104e1a4c6308cef199206e40f1836117ca22f4014806b0a76034402288b10542013445c85b300762484299853701ca08442d08217169228c43378acf066a0dcc36886a711b2262c32689c5163630d430088270d26287430180410b662ae41b0853b19de332421580eb0daa) (q (ReplayFast.packedGroup 6 0x30845f284f305c22f440118a310af20ff40d48003143a180c2148995013a1a140f187ab19be07c43fb896b0d1506a66108a31056a260422a844f03c604440b1894283131eac342862b03e1061e518866f043e07e44c5823112b61a646108b1d1166008c3d9896f03b2052c0d9806f11aa063429f8207045628744a1809c8297308461a814a830716b4456414b92d2034446a896f036601bc61f814b0d6105d609d84c10ea1052e29f889f00c504ee459808b13e6233208ec8710355026645988b5116216bc04c853d02f200a40be8463135e07b42d688ac81df2f440118a31104e2b3c49a8be50f6625bc0378c3f0a7e112402281830375030637784b1122a08dc060409981de22e401188b3116a22c414c80290f461c4417084f3030e01342d7853d031205e40be814b116622e40118029116a22c42d7853d02fa05e4231818701de0b8438888830f461bbc37686eb02761e4c2d6876b135612440a981ed116a22cc29e817d02f2118c101827515060134279829910d2237c176872f05ce05d4436847f023a023c3c4823d077e0d2404c88fd037e239c537414b922a22042b0823713e212ac3c3856301e2018424488df09620ff40244017853205e40a5809f002d061e2d688ac81df22c445988af116a0a640774183907626546258c4d113e288c214417780ae30fa033cb1d116628c44b7806f187e14fc2248045037620ec4ca8c4b189a227c347806682a327ac06881b311aa308438b842b036104a6037853f01a230fc46a81c9025102ae051882d10fe312c626889f0746268a033c3a30851018e41d8045837207fa01dc429107626540338c3e8067265402b40299692008c518866f116e307c2c588b1159e050435383b90eea09b401488b9186a10ac37e85ad0b6616dc5238559006617642e087db04ca2404233829b17a232cc39c803b163623644c58699105a0d8463088d50df2097448a8be50f0a1e04419893f035225a414e877b0aca14fc2f581f504b100ee45c8023116e09b42d9803304ca00042db85590fb624042d685af0dfa22c445a8273009a097448a83c30956158c4118044806716dc01185b30ab216b42d788b9116e10ac61a88b1116a09cc150826d14622b3c0a08c1f169219bc4598b1d03f2256c101898b009a00ec29b85330df231845f28a3f105a00cc458804d004622cc10188b70dfa0a843ea83cd11061314130818300021bac436829304ba158448a85630956208c4f4836f0092052c25840338066331c251851902a2018c0c3822d121206fa019c8b70856307c1b080230b6616dc2ac822f17a224fc4b4877b0a7e11242d68a470156173c01988b70dfa00a434987750b16008c413829b0b0227d41538759106620dc11a8636806732cc1b08023146224fc4b4877b0a7e08ac374883b0e3630fc072896f08221ecc16289d3023e22fc0198176815722dc21586930b16307c5188a5d13ce274c5e8887f0f661dec4b7853f187e112441d80ab03fd08be36f86a90fd107fe659822a835722cc458825f03fd00ee45b88b9085630d460f8b4914622b3c0a0866f03f2262c01185b30b6e22d44598203007606ac5e888b104da09cc2d68a471572179c107887f0ef6256c34c882d0b5e06241b08559049a09dc1178be50b9e1ecc50a896f196630fc1f584430a060952117c8b7116209cc45c85af0b5a16dc4598277085630d460f8361004616cc45a8203007606ac5e88b4914622b3c0a0866f03f2262c2ac8189049a2f9449f89690ef6256c34c882d1572013458e8a470dfa0a84136877514ba274c3d9896f187e110c2248c611076099c12a8cc710f608bc2518992841f2c744598a310282268c10789d284cf22dc2158c1f1462274c133427780460f3400086eb12ce15842b142678156099a139c5ad115909b645888b50b5a22b417588ae815722dc2158c1f06ea09dc0dc407b80f6230c0554267804628c465982550dd220ec4288c3f01ca25bc1f28a59058a10a448c811e84cb008c3ed89aa84bb2684440425984561d044b9422b8e322144072822b08210596358816484ab32cc12a41eb998e07aa12ac71910a203941f2822b858a047c09b851d198e1eaa094c6bb0e3204a2114c0390675078e29f809d0dd21eac67181f08227044c0f141f18e3604dc0f841b393d625bc0ec806f0365085e610896e842727ac02b806f0a7e1ba408f80ab187e235438b80e307ca03b467181c90f55082617485868047008c2d688ac83eb087c54441f181da038c20841eb822604dc07183e501da338c31a41e399c603b20f0c18113e222ba0eccc35015506ce46a853f036506ee29f809d0373266438d80e508220b1408f863483631dec072853f036210420d9c6e90d7604a6094811f10ad06c63748165823e0b12024c3c30f0601220adc6df06d105364588179097d05063378335116104f64588643139104de67482c68253339c195411f99ce0b1a089ccbd19a1042e5ed893081db33bc4bc40e599de0ec2071ccef0d4103464e2852281571b4c29140a38a5a148a04dc9c50da901ee36986d680d725f412e4067888a30aa02bc9891855011607688ac801f003c458403b8b720762014c82902b5008e01180450b7222d2011c02300ce00a4458817f03ee075a017c027090e24f41514029917a00ec011802f005222e443383cb05c2019c38885b3057e) (ReplayFast.packedGroup 6 0x22e445888b300522d2445a8023146219bc5e8820306c202646308875030603b4567811d0282331c0fc895b13161a640178377098624cc61a8be5127e00ec01c8cb300822ae42f38047159e28c40178029116a060c45c80230072010455c85e7196622c44598203013222941bb84c300762d24337814103f2262c5e8893317ca24fc61a895b0d32047466380ed10ea3184299853706c20a642d68a470b5e083c3d9815101ce1a940b54047984202ac4b488d500c6083c2d68a46807322d445888b91166080c04c802909e6060c0178377098600ec4998be506f2208c2658a31159e050402688750d260b84299853717a20a645a4808d090e0fd455c87250bce118c46b84b110aa0f8c01c832f1082187402380670f66268c22082150719019e5a48a310cde2b3c0a081f913162f4445c8029013200bc4998be5127e0d8445a88750d260ddc45883791046060c02688b30406132c261803b011a0fd439284b108c6215401c8487108218740238c2112d230d44ad86991572179c055811d198e03b463080670b5a291a023c5b301d500ee45982990116190446b85ad052500be011802f0f4e1e944d5402f804621d4503802f0b5a291a017c023169200a44588bd1116a0d8404c8c6110ea03b45188acf0282060c08e8cc70cde256c0fc898b0d3202b46598047005e2ae42f38be5127e00ec077819b034607046108969041e061a031cc210f6603bc4b7819b031a01bc61f855f0a7e018a077c58903d2052a01dcb49146219bc567814103f2262c5e88be5127e00a445888b9013221d40c180ad008e00bc55c85e71966256c34c88b5023a331c0768c610a6614dc1b08b1d116610ac2d68a47041e30d43d9809b13d6054446a877b19ba16a44c0853f021e287401d8044805f013427982e1116622d414c816f090e05b40b983e107ae130446b8569005e064c3778168808f02b45188acf0282060c43a88b9005213cc17088b5013214cc29b88b3040622c45a48047004622ec503870f0f4e26aa023cbe5008e03bc09d894d02ea14441d78ab90bce1b6c4d140ef969228c43378acf028207e44c58bd104620b040568cb312b61a6445a80290046060c08e8cc701da31841b080470f66052a056cb49146219bc567814112b62f440fc898b0d3222d401488b90046060c08e8cc701da22c443a84f301323184299853706c222cc1018b1d0f22281c5f2893f015a03bc0568b49146219bc567814103f2262c5e88023013221d43c88a0717ca24fc4ad8699116a00a445c8183023a331c07684f305c23184299853706c222cc10188b1163a10ac37e85ad148e30d404d8109090e12041f683f3157213742f38511041e04443d989eb0ef614fc2248045107630fc02b87a908522b845718a1b0c0e1edc22081dd08c2069c4c188fd0f720bbc0fd8a05077e2944258810482132d24518866f159e05040fc898b17a2008c43a8791140e2f9449f88b908560d844ad8699116a22c40c185ad186a026c5238693104e00a408e8cc701da318458e88b30212013414c802302de16cc1028a79142d042655c85e7041e1ecc4f5877b0a7e1124022883b187e015c3d485b301d60d3430e86ef108200e42e78a5314ba077a077cc2112d20234243848107da2ae426e85e7186a144406881630222268c07785ad148d023645888b3116a0a6445c80230406026429b853310ea060c0268791011a042443a882700461e444588183009a00a445a88b304060a640b7816d039604d4377830b13e2245446b8a7908ad04d64a482b50046294c0ca85b3144e11ea084c211026a1bbc18589f1122a18742558877002e220425888d7021104d61088875104e1a4c01488b9004622c419c8039108216cc30e8a17120221dc25587c5110104261e187870ac502364598461011a051452281d5038a06fc2558954820b12ac02140ad969228c43378acf028207e44c58bd1004621d43c88a0717ca24fc4ad8699116a00a445c8183023a331c07684f305c231841b088b3040622c414c8021113e022c0238c21027627cc4b4851f047a129c61a81530ef61fbc29f81e70892011441d8c3f12de1ecc4d185e7026a2ae2023c8b30306022c0108019116a00a443a869305c202642998537040622c414c858b0eea011c0fd824500fa15ec11c85f111e602b408483af096204142eb8a4511fa08a2046c8b308c20514125823a805f22d44598203005e15a4046819d0a0a216a0b9c4f305c222d4101848702da0ff41578461032e066437f833b0616235a0b5c6b101ce1d6c2a080f281db22c40c1804d10ea22e4011802909e60b8445a809918c214cc29b83611166080c5e88299163a2d24518866f099e1334262860f0b5a2f945238acf023a050466381f912b6262c368893f01da1e8c3c988270c9e194450b8901152a12ac11b816b0d8a05cc1b787b90a8503b607684cd090e0abc0cb820481db2ae42f380ed005222d445888b9004616b438888830f46060c026886b10b2193c32885af0b6e26ac12e890108761b141e1872913ca1e22076c13b186a03b410787b281db30846598be517a2008c51889eb12de076403788d50a7e1ba461f81a9090203b466e8cdf0d62260408787f7031a28742af8429107626540c440ed8a7e1ba438d8a3103c6047c3d480e3082203b467187ab1076312c3478441085106a6659853f0dd2)))) (q (q (ReplayFast.packedGroup 6 0x154c1a84017800222cc2aa8b07163a28c4005802300722b3c0a0874316921d0433780b50efa253c5078be50c9a22e444187110f920fbc3668027005e22d4630811d116201341b084f903de00ec55c85e7104e0aa402485110a2e13242628c3500c62f443d989eb03b200b429f86f5008e12ac419883700aa0d444e787c50ac211a40f28809002e079427c88b303de0064010807d048a1b741d4815d04360a3c1c9815302721d5c1128632802f162429c899500ae30fc0e48017009e008c01c8a0f17ca318401d8ab90002002c56788b9146210ac38e85ad0eb21a24523856508e5013e610804f0b5a291a02ac147126d012645a80470046000400588b1005e22e445981ef110600e4507873708c21c44013811d03f6013401d8827055212ac1a889cf02aa1f142b0847f1012023c2d286410c6628d41488003056a0b9c46b88230a02092423d4047804600040058039104e16cc50b4041804600040058039104e16cc50b403d90761ea43a78a1d0a7100ee2dc802f116622c40f785af029100e62dc802f116222bc45981ef0b5e0522017c5ad115900b63bd806f0856085a013c5b9004e22c4459800103de00b400588b700461e442d985af029222bc11788b8805b16b445640278b72009a014c53f00b5009e00088b1116a002c0118027115e00a445b802d005e331c60f836117a222cc2aa8b49160e2c745188ab9078e1d0c3a08be50f6625bc33780b50efa262c43f87c90d961a64118807b159e15bc63088b9186a16b42158c3f0a26291c221883b000a11244cc8995082e047c34280e30d12044c208402f91660a640f78519034a278c116402d8002002c45988b1116a07bc011879110720ac42d785dc805316b44564027916622c445a829903de09fc0b785af0975005e2b784170d2a046c0f5400782ee20ea000c5b9004622d40148017005e22e444788b1054200ec279802709560d0401c80010e1e1bac362800706f2095c4118905014e11ec0a98881005a0f0c2658127084a18cc2d783c3116201841c0804900aa12c4386809f07fd00b601788b511620a840118027068212ac01c8001005222e400383791046029c00b82570dd61c3c44083c30b5e075c03080410701001e014802f1172005c011888f0076009c01c80010e1e1bac0168ab9115e25c442986c5116a20e4630836117ca0d0441b883309e60b846598a310cde2b3c0a086a711620a842d98b49007a14dc299888107861e1c5238047030208dc135882302c220a40308381124e158c02c8bd1186a039c0478b1b0d820dcc2ad898b0da21ca43de893f1842282c1c8829d000e18fc4b483af074e159406888c91032270446a87b30f5225bc037812903c6133447b8cc6808f008c38786eb116a22041e181270f0e14cc29b897110a61b141a084ab09e60b8445882a1120a029c23d8153084a18cc2d783e300c20e04493811500aa01240478107056a0c3c2ad813f0e520e5c1c9831900b229ba01ec029005e22e400b8023111e00ec013803900021c3c375802d115e2ae44b888530d8a22d441c8c6106c22f9441b883309e60b846598a310cde2b3c0a086a7116216cc5a4888107861e1c523803d030205e40be82371046058446b82fb091220a4038856317a202344938c3516361b041b9808f00b2262c368855b14160e4449f87650ec60e7c1da85890d62159440c89c10f6626541098cc7055a0a5c49d403d80461c3c375888107861e1c3628341095622d445882a1014e00f42d781d710da0184020c20b008d00b645a834109560b8445882a102de00b42f180a708f622040458023116a0a84487815305c213cc243893d00820d041e18787024e017c17786b50c660b9c49288d7032215a201cc023002e00e43ed89aa807322e445a8029005e009c4588017115e00e449085af029100e645888af004600b425588b502de0a841a0847b12e2223c4df80388117121c01183410eea1bf42d6876d0b5e08141e18191024e01844bf83fa804f008c01387a50dd6022c48a88ae811b22d42d687290c49022e45a802f1162008c45c8027000205bc00b888f0f4a022c362862d02a604ac13f8568804f008c00b8027115e1f6c4d5403d916a083405e826e804f00a401d88b9011600bc00b85b3011a22c445a82e109e6121c49e802705de00f410680bd02910236011888f0b6e12da045c02f0046005c2d98029005a22bc3ed890101161e9448a408b802e16cc0118029005e00b445785b711c100ee01788b51162008c45c80170b66223c3c8803b115e08443ed88e1120221dc36288530116023445a8023107222bc10888e1104e1f6c3c8825700cd023601188270f220a8411b890502a618bc3dc408b802e16cc011803b115e0844470882713f9019e48088810786088a01cc02711be121c0b782a10046075c102820b032200f4203803880b71124022403d91be12c42318726807722c401788b504fe0812016c8b1009a22d4013816f050e0a8401189b910e2053401685db00b6107c4ac8549035e235c2318071056a104c0e681d10a6e090a01cc2ef040100be2d688ac802f22d401188b311620a6445c802f0dbe00e401d882b0b6616b409185af007a08dc1e184ab0682029c03080f11336005a031c6df004608dc0eb4017802e011e2588048807722cc45788b5116205bc14c85af091d00e62d688ac805f) (q (ReplayFast.packedGroup 6 0x7dc29d81d6805f01d4458402d81060b5c3a940238b661f4200fc3bd090a14cc144400f81fa003a00bcc3f183e22dc63080a30cbe235429f80290dd220ec38d8c4b189a227c072876702ca1042007c03106be14a2003c53b0502155c0fb8006801724744c74007830a09c2002c16f03c1000600085b91169000600780010016008c00b88b1000e1bbc41382a1000a22e44478791122a27c411b89050c4618740a9887711020f0c09382ef084a18bc2d9843b0f71005e457800f04fe0814458400f8b5a22b2003c5b9001e001c00b88b111722d24518866f00022c1c05a800b004622d40978acf028201a44c586b9104e0a840fb84f911d6286c3c88a0717ca28fc1b0804d005a31845e8893f006600dc110821b04fe01dc55c801f116a07dc27c8871017e019200fc5e7198e009c3d989eb03b2007c017800103ee008c0058791054204bc4138a07009a00cc01b801f146219bc58380b5159e0504034898b0d7228fc5f2802d17a2286c110827f1572179c01387b3127e0d844f581d9198e3184002888f058616b42158a47186a1dec014883b187e015c4ca84ed06ce2c6c2f081c10d7e1fbc3348712805f30844b7806f005202744ca8947186a30fc41d868f082a16b4523401f80460004097800b104e001400f85b3005d00de06f80c3014a060442f81be8067036405481bf038a060442f402f942e2404017402d8f221b7c3f0823713d1003e2dc802d000e22c445c8c1f169228c43378001160e02d40058023116a04bc567814100d2262c35c88b7006628fc2158c35105a0014413803706c22f9437e877514360b0c63085ad148e00e455c85e7004e29dc3bd803b009a0004005812f0046209c15084a30bb6003c0c08237148217e42d989008077331c014883b187e25bc4ba87b306ce2f4452e8a5b0aee17342e881bc807309fc10240378f22221438388650fb220c440e802f846e12ac4f4402d8b5a22b2003c5b9000d00664d88350800f28c43378001160e02d4005802300722b3c0a080691692262c01d8ab90bce001c50e8027003200bc45c803d17ca1934002888f0d721b341af80030cfa3184458804d06c2011c02083c3009230d45e887b313d60764016853f089200dc6638045009e1da441d8c3f00a225ba020c039007a0102028cc210dfa13ea027c88f0f22182c3f886e1145a151a01bc35f11620a8401184a3029a055420d8425084600dc0068678808f00e4000800b004600f4002801f0082158437589aa807b008c000800b0f22281a003ca310cde000458380b50016008c01c8acf028201a45a4898b0d7200f451f8be511721d3c00c867d005e00ec55c85e718c20d84413856f000e308402083c3186a20b402385ad0b66291c50b810d09561934535877b0a7e11240248bd10f6625bc61f883b082e01140728cc7082221c4162811f0d2a1a2434287a903fa08fc45f80508093048c01140478002002c0118005003e158437589aa80830064000800b004600e4458804d0cfa0a8441385af0b5a011a003ca310cde000458380b50016008c01c8acf028201a44c586b9147e2f943a78005111e00ec55c85e718c20d8441387910dfa1c742d68a47021a193461a809b008201241e1861309fe220447785b317a21bac4808a170f660a9c30685f90a8a20cc41b89eb14821dec29f844903160e742a786670fba2c6c66384ed000e0112024c019007219f4000800b004616b4458804d0542209c2d780478b66018450b84610d19010600280230002002c3c88865003e23b420e89aa807b008c000800b00721e44503403b803222c433e827f040900e62dc8019115e22d413f8205116100be00280230002002c01788270072186c50f85b1120100e600c88b7005e22e40198361146219bc0008b07016a002c0118acf028201a45a4898b0d7228fc5f286fd08560014447867d03ee22c438e8827183e1e4461a882d18c216b41788a470b5e16cc0a48801142e08bc0868833106e2f4443f87b30ef625bc29f8c3f089220ec0228cc70072019c3ee83c30c3a17e42a7818b148100e6458804d05421ccc090814d10fa0182019c0010016209c002802307aa1e0c36385d310960a9a013c7cf004d00be2dc8019115e22d413f82051161009e5338403109100662d688ac802f16b445640058b72006400b8b49005e009c45a811d198e0d8400088b30aaa28c43378b07016a1df458e800b004600e456781410e86253c3a0803b1572179c50d8539021622c461a81450f920fbc3668c61104e22e401782a90f22281c5f2897513d60764016853f0dea011400286df0d6e08dc4824005916615545838b1d146205043a1874117ca25d46308995000a015c1294019802e00040058023007200bc01388b5023a331c5a4836111721e4461a80190dbe1aac2d986c2803300044598555160e2c74518800b004600e456781410e861d0433780b50efa253c3c88a0717ca19343e483ef0d9a318401d8ab90bce22e44588bd10f6627ac0ec802d0a7e1bd40228005184225bc04e8c3f007900165f288b30aaa2c1c58e8a3102821d0c3a08bd10f66318421585ad1076291c61f80050065005e4598001005e009c45a81fb001600e441388b10552008c3c880c1000222cc0118039141e00bc01388b51162013427c81ef0552005c2be85110a2e131426b818f04fa051c02084ab010a) (ReplayFast.packedGroup 6 0xa1401c8071006a12c4128833a81331e6c3ce89aa8087307c021408d810620943b888b90dfa18f4456808d116a07dc03388150ada1e744d5408d800217242e58a490261022e041894b00aa22d2044c2e1076e01fc27c87b508c602c442183e8810f01fc1db80da80071ecc0014085813603442158a80810716e445888b50002012c041403d850200f2041c8b700fe22d4140803d08c61a6a040c817029e26dc4c6400592ba0012036c125079209e2009c0b7002a01b2006c013001a22d202dc281005e022202cc05b00b1000e0018150800b001445a4019803200ca003c8b50006001a03ec02f023101ee001873c80f3000c33c403d805e00f203bc02f11d101d60fb800311e9011e01787ea8077011c01d4071805e17d2032c02f11f1018638b8059023e016e02d841080bf2b3c0238b07065100be017803280b7000c16240178006005a014c0030051016600180e480af000c39d4053800618e2028c00309c1013e00184dc808725bc01bc03711710016000800500a100de61a842b10f100b60628964804b03142cd402380fe13e414088cb0166166a001c08700c6000c2dc8065000222d414088b7011201fc01e802303ee0a3445789b51162014c2d688ac8047019400088b5050207dc45b807f0d360edc1708059099e118c405858f121600ac012815701b5000e00185b91169000e00188b0803303ec07e83128007000c032800100c622e40218011003220ac24485ad115a07dc033801f016613d40258023005a0b741ac85ab0f6a12c403988e9006e013c0328001068e0f04074858713a221142698a6c809f013c26685b91005013e010801d00ca239448388bd02861e8c0938812806f1584256402d915a02cc23585610959000e032800100c622e40218011003220ac24485ad115a02cc14081f70e0213d437788050b5622c4025804d004611ac25680f711a20f0c15a8461000600c4050865506720b9416b8777005a023c4568001057602bc2328901116609a40b88056805b295441182bd133a0142011c28103ee13d4027401980ca018c2d688ad03ee0004059828109ea006446288d101e60a8445840198b72019403185ad115a07dc0338023102a1bbc42f85b5000222e40218011136a02cc140870109ea00642dc80650002018c2d688ad03ee019c45c8043004616d440a86ef10be02cc140870109ea2374191806102aa00b427a8065000200dc266805a805b00b40328001115a02cc1a0888311620d4402582a104ea014443684cf099a05e4065846b01d20b4c47d82a2805b22f401682e909d6033c1a588b100ca000445680b3024a0a844ea852f04bd006602488bd0682220c45882a104ea014426784cd02f200dc230801900c2195443680c908d603a416e861911f6295202dc8031161013e01b89570189012627a83cb0cba1184509823e808701942d688ad03ee019c432800100860f64142804911662814458404380ca1e6403185ad115a07dc0338001003e0a0427a8071009e1224494848108be0fd42da88150fd6269c44c805f11662614120824708c2010c1e083bf07660cfa027c06500c616b445681f700ce01c44a9886500020a0438084f5009e1ddc1db806f0b5602841af884f05e222ca027c06500c616b445681f700ce254c000828109ea013c377805f0b5622cc427805b06be2042027c7990002135440a8621009e18ea038c06500c6000437784b109aa00e4457406f85ca0fe40404067800222c4029819e802300444574065916227e42dc88b503ee05fc0eb4063805e00ca030c6ef05de1bcc0aa405f906221ca02dc4f5005e013c45389851205016604182d480af22e423881c3056d013e14083f707f20b5c3c786af0545010602788b0802300e445780110081013e02b8059116e0b7c023804f00020a0403f803d0a12000445b83b7000222dc03f838f0096118a02cc059115a013c00080b300be287402b8021085e22bc3d088b915c62b840e984710dfa233c0ee858900c2016c1e184ad020604043c08785009a07dc02982a10c7e286c230801f02f622f403184a90a6e0d3c15582ef13ba22ca031c8c905921d544ef86ef06ae1f1417784ab036e277450b824f0b06169a030c001115a02cc150808f0b2608e4079892702020f0400f88c880bf07dc45c86fd085e22bc3d08ae315c2074c238804f0002016445680b30542015c01085890502233c50e8783003e016c04786bd0a3608e411988b3036a06b429a87350a6e211202dc39d0c52120c45e82ef0a3e166402d4059885e22bc02b80210b12013c0008ae115c61e840e98a1d00b1016e1e5856680b322e42c8802100b222e42c8878708e21bf41808483117a147c20c83ca80b30164452869a80b322dc284807f11721e1c01083b705c60c0424188bd0a3e098a02bc04f00022b8c57081dd119e1edc02b804709ea01e4474825b050207dc46288d101660a8402680f9077e0f0400f88c880af16b4456405580020a0441586df1296277c11b86230c3a037405d88ad05420f8a029c61f05ea01461408342809f07dc29d817f03ad00360068015137500ee583803a806f00dc09983fe80931e6447684d4808f00bc019404597a20d8407a86d0807700ec0e786d880830a04457889d034100f60f9884c80772c1c4a780530db100e627a8364806f031c0704033800216e445a88b102fe))) (q (q (ReplayFast.packedGroup 5 0xcc45a81f7051a2ae418180b5169201040038009117a2b3c51d86b900d2262c45880230056200c02a8bd10d320b841db853700fe00f402d84f500ee0084659805307d20e640af836b001e001c00488bd116a018c01981f700560b841db807f004213d43738839140e1e9c3d28024801f2f9452a804b0026089c290852700160254013800f0121000e0138002802b001c00488bd1162008c45a8063006607dc02a82e1076e01fc01e802109ea0ddc1f48015005100962df88ad00ce00940ac80808057001c00488bd0066018c03f88b5007a07dc011802109ea02cc2c780b7115a0f5c1bb82d902b60edc1f4802989620b4c19e802c800f00cc03f88b5007a13d41e88075000e0ddc2c74023806601fc04183d10b7222d4003853b03ee00f405c8056804300cc14085b91169007e3bd802880071934001401d917230d4042400f97a2003a00cc02f007201f2007c001016600246638083117210ac61a8c61005e07dc140893f010a23543d989eb0ef614fc37480610e36337466f805908ba116c09b846b0f5600dc4b78c1f00fe01941db884d0046021c1f383e9005601e4261807a801300240fb867c80130f2c0048a8f09ea0004028801f006a011c038800f01f603f400c8929011a00fa007c8b10b5a018c1e58009151e007427a88b900a201c40268021056a000400781db050602cc01a8047003e020c37e84ad01ee0efc532804f00ba22ec0374021800202cc14088d10b5a03da00ec01d004200c401fc0630796002454784f5103e04b4000805100ee01cc2588281007e04e40388067006a011c06b80d50caa1754259403185ba10e417483cb001213d417e84810002014403880b3006a011c00f85870b5a012445c80830002014403880b3079613d401086fd0b5a0ba416e8035008e161c21c89830eba00c40b3811704820eac07988b3075a023c04b809300ba236c37c8483078624bc458404991920efc25688b0806301440318071000202cc1e584f5006a011c004801f05022a3c45c808300fe0edc1708871007a08740468087006200ac231808907320ccc18e86f90092128c458408d803203fc080846b0902082446440718b5a22b2028c5b9116900d60fb85370a2a0142004c08d0b7222d40fb8001050200d436f86ef00c613d40048047019a01c410c408d8b5a22b2038c0d501a61952023c01f09ea0944023898700ed002615285370a2a0022037c4a3038e01ba01ac0350b7222d201ac5b901061dd401a406f824a295201ac1f700020a04046808311721bf403184f5013201c429b863d115a019c40a89f109121eec037803480e300040fb85c7100622c201ac01f115e) (ReplayFast.packedGroup 3 0xcc2dc80111169000e45c800700061be445b4007800e000c61a8c1f006632cc0318b0717ca0d8400585b9116a006c458400b8b72002445a8b49198e22c4567805f0082022c0258bd1008a006455c8303001628ec03587cf0076009c53b87b312de005a003c8bd116216e40048033116a14ec0bf800d00d9000e2dc80230066018c01084f519662c1c63088b5169201040fb806500b60a3455c8303016a001c00488bd198e22c45678a3b00d21ae44c5802b100601545e883b705c21a6400783e107ce132c5038cdd07322f941b588b9186a002c001400f916222d4019807f007a0054007837914a9003e00a8063160e)) (q (ReplayFast.packedGroup 2 0x16e445a400380c62c1c02f8acf0b5a291c09e8069115a22c40018c61008207dc140827b01660a842dc80090ad2124c5a488bd198e22bc55c85370d72262c3c88055140e00144c78bd117ca1bbc0138361008e24fc06687b30016280461a806513d6001c00f400b8d3208c400e4007808622da001c00300c6) (ReplayFast.packedGroup 0 0x1010622c400d85ec800322c40018001003616e445a40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400028000000000800200440a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400028000000000800200440a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400028000000000800200440a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 86, 90, 101, 115, 155, 157, 174, 219, 235, 250] 0x4000800080000000000400028000000000800200440a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
